-- Prove2me | solution 1 for AnholcerEtAl2026.fair_after_every_pick
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T13:56:18.641618+00:00
-- url     : https://prove2.me/submissions/6cabbbaa-cb64-43cd-86b7-10fbe2f7ac67

import Mathlib
import Definitions.hex_77.hex_8f.Def_AnholcerEtAl2026_Defs

/-!
# Universal EFX drafts under Borda scores

Formalization of results from M. Anholcer, M. Bartkowiak, B. Bosek, J. Grytczuk,
"How long can a draft be fair? Picking orders that guarantee EFX for every Borda profile",
arXiv:2611.41596.

Model: `n` agents `Fin n`; a picking order is a word `w : List (Fin n)`; there are
`w.length` goods `Fin w.length`. A positive-Borda profile is a family of permutations
`σ a : Equiv.Perm (Fin m)`; agent `a` values good `g` at `σ a g + 1`, so the values are
exactly `1, …, m`. At turn `t` agent `w[t]` takes her most valuable remaining good.
-/

namespace AnholcerEtAl2026.Lib

open Finset

variable {n m : ℕ}

/-- A set of indices whose `u`-values (injective, all `≥ 1`) lie below `u x` has at most `u x` elements. -/
theorem card_le_of_vals_le {m : ℕ} (u : Fin m → ℕ) (hu : Function.Injective u) (hpos : ∀ t, 1 ≤ u t)
    (T : Finset (Fin m)) (V : ℕ) (hT : ∀ s ∈ T, u s ≤ V) : T.card ≤ V := by
  have hsub : T.image u ⊆ Finset.Icc 1 V := by
    intro y hy
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_Icc.mpr ⟨hpos s, hT s hs⟩
  have := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injective _ hu, Nat.card_Icc, Nat.add_sub_cancel] at this

/-- Any injective map `Fin m → ℕ` with values in `[1, m]` has the same sum as `t ↦ m - t`. -/
theorem sum_eq_of_bij {m : ℕ} (u : Fin m → ℕ) (hu : Function.Injective u)
    (hr : ∀ t, 1 ≤ u t ∧ u t ≤ m) : ∑ t, u t = ∑ t : Fin m, (m - (t : ℕ)) := by
  have key : ∀ f : Fin m → ℕ, Function.Injective f → (∀ t, 1 ≤ f t ∧ f t ≤ m) →
      ∑ t, f t = ∑ k ∈ Finset.Icc 1 m, k := by
    intro f hf hfr
    have himg : Finset.univ.image f = Finset.Icc 1 m := by
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hy
        exact Finset.mem_Icc.mpr (hfr s)
      · rw [Finset.card_image_of_injective _ hf]; simp
    rw [← himg, Finset.sum_image (fun x _ y _ h => hf h)]
  have hc : Function.Injective (fun t : Fin m => m - (t : ℕ)) := by
    intro x y h; simp only at h; exact Fin.ext (by omega)
  rw [key u hu hr, key _ hc (fun t => ⟨by omega, by omega⟩)]

/-- **Two-agent bound** (the upper half of Theorem 3.1, proved directly).
Goods are named by the turns at which they are taken; `u t` is the Borda value that the
observer gives to good `t`, `P` her turns, `Q` the target's turns, and every turn belongs to
exactly one of them. Admissibility: the observer values each of her goods above every later good.
Then for every target good `g`, her value of the target bundle without `g`, minus her own bundle,
is at most the same quantity under the common chronological ranking `c t = m - t` with the last
target good removed. -/
theorem two_agent_bound {m : ℕ} (u : Fin m → ℕ) (hu : Function.Injective u)
    (hr : ∀ t, 1 ≤ u t ∧ u t ≤ m) (P Q : Finset (Fin m)) (hdisj : Disjoint P Q)
    (hcov : P ∪ Q = Finset.univ) (hadm : ∀ p ∈ P, ∀ t, p < t → u t < u p)
    (g : Fin m) (hg : g ∈ Q) :
    ((∑ t ∈ Q.erase g, u t : ℕ) : ℤ) - ∑ t ∈ P, u t ≤
      ((∑ t ∈ Q, (m - (t : ℕ)) : ℕ) : ℤ) - (m - (Q.max' ⟨g, hg⟩ : ℕ) : ℕ) -
        ∑ t ∈ P, (m - (t : ℕ)) := by
  classical
  set qm := Q.max' ⟨g, hg⟩ with hqm
  set c : Fin m → ℕ := fun t => m - (t : ℕ) with hcdef
  have hpos : ∀ t, 1 ≤ u t := fun t => (hr t).1
  -- the target good of least value
  obtain ⟨g0, hg0Q, hg0min⟩ := Q.exists_min_image u ⟨g, hg⟩
  -- turns after the last target turn are own turns
  have hA_P : ∀ t, qm < t → t ∈ P := by
    intro t ht
    have : t ∉ Q := fun htQ => absurd (Q.le_max' t htQ) (not_le.mpr ht)
    have hmem : t ∈ P ∪ Q := by rw [hcov]; exact Finset.mem_univ t
    rcases Finset.mem_union.mp hmem with h | h
    · exact h
    · exact absurd h this
  set A := Finset.Ioi qm with hAdef
  set Ahi := A.filter (fun t => u g0 < u t) with hAhi
  set Alo := A.filter (fun t => ¬ u g0 < u t) with hAlo
  -- floor for own goods: u p ≥ c p
  have hfloor : ∀ p ∈ P, c p ≤ u p := by
    intro p hp
    have := card_le_of_vals_le u hu hpos (Finset.Ici p) (u p) (by
      intro s hs
      rcases lt_or_eq_of_le (Finset.mem_Ici.mp hs) with h | h
      · exact (hadm p hp s h).le
      · rw [h])
    simpa [c, Fin.card_Ici] using this
  -- improved floor on `Ahi`
  have hfloor2 : ∀ p ∈ Ahi, c p + 1 ≤ u p := by
    intro p hp
    obtain ⟨hpA, hpu⟩ := Finset.mem_filter.mp hp
    have hpqm : qm < p := Finset.mem_Ioi.mp hpA
    have hpP := hA_P p hpqm
    have hg0lt : g0 < p := lt_of_le_of_lt (Q.le_max' g0 hg0Q) hpqm
    have hnot : g0 ∉ Finset.Ici p := by simp [not_le.mpr hg0lt]
    have := card_le_of_vals_le u hu hpos (insert g0 (Finset.Ici p)) (u p) (by
      intro s hs
      rcases Finset.mem_insert.mp hs with h | h
      · rw [h]; exact hpu.le
      · rcases lt_or_eq_of_le (Finset.mem_Ici.mp h) with h' | h'
        · exact (hadm p hpP s h').le
        · rw [h'])
    rw [Finset.card_insert_of_notMem hnot, Fin.card_Ici] at this
    simpa [c] using this
  -- the least target good is worth at least `1 + |Alo|`
  have hg0 : Alo.card + 1 ≤ u g0 := by
    have hnot : g0 ∉ Alo := by
      intro h
      have := Finset.mem_Ioi.mp (Finset.mem_filter.mp h).1
      exact absurd (Q.le_max' g0 hg0Q) (not_le.mpr this)
    have := card_le_of_vals_le u hu hpos (insert g0 Alo) (u g0) (by
      intro s hs
      rcases Finset.mem_insert.mp hs with h | h
      · rw [h]
      · exact not_lt.mp (Finset.mem_filter.mp h).2)
    rwa [Finset.card_insert_of_notMem hnot] at this
  have hAcard : A.card = m - 1 - qm := by simp [A, Fin.card_Ioi]
  have hsplit : Ahi.card + Alo.card = A.card := Finset.card_filter_add_card_filter_not _
  -- excess of own goods over the chronological values
  have hAhiP : Ahi ⊆ P := fun p hp => hA_P p (Finset.mem_Ioi.mp (Finset.mem_filter.mp hp).1)
  have hexcess : (Ahi.card : ℤ) ≤ ∑ t ∈ P, ((u t : ℤ) - c t) := by
    have h1 : (Ahi.card : ℤ) = ∑ t ∈ P, (if t ∈ Ahi then (1 : ℤ) else 0) := by
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hAhiP]; simp
    rw [h1]
    apply Finset.sum_le_sum
    intro t ht
    split_ifs with h
    · have := hfloor2 t h; omega
    · have := hfloor t ht; omega
  -- totals
  have htot : ∑ t, u t = ∑ t, c t := sum_eq_of_bij u hu hr
  have hsplitu : ∑ t ∈ P, u t + ∑ t ∈ Q, u t = ∑ t, u t := by
    rw [← Finset.sum_union hdisj, hcov]
  have hsplitc : ∑ t ∈ P, c t + ∑ t ∈ Q, c t = ∑ t, c t := by
    rw [← Finset.sum_union hdisj, hcov]
  have herase : ∑ t ∈ Q.erase g, u t + u g = ∑ t ∈ Q, u t := Finset.sum_erase_add _ _ hg
  have hgg0 : u g0 ≤ u g := hg0min g hg
  have hqmlt : (qm : ℕ) < m := qm.isLt
  have hcq : c qm = m - qm := rfl
  have hsumP : ∑ t ∈ P, ((u t : ℤ) - c t) = (∑ t ∈ P, u t : ℕ) - (∑ t ∈ P, c t : ℕ) := by
    push_cast; rw [Finset.sum_sub_distrib]
  rw [hsumP] at hexcess
  have e1 : ((∑ t ∈ P, u t + ∑ t ∈ Q, u t : ℕ) : ℤ) = ((∑ t ∈ P, c t + ∑ t ∈ Q, c t : ℕ) : ℤ) := by
    rw [hsplitu, hsplitc, htot]
  have e2 : ((∑ t ∈ Q.erase g, u t + u g : ℕ) : ℤ) = ((∑ t ∈ Q, u t : ℕ) : ℤ) := by rw [herase]
  push_cast at e1 e2 hexcess ⊢
  have : (Ahi.card : ℤ) + Alo.card = ((m - 1 - qm : ℕ) : ℤ) := by
    rw [← hAcard]; exact_mod_cast hsplit
  have hqm' : ((m - (qm : ℕ) : ℕ) : ℤ) = (m : ℤ) - qm := by omega
  simp only [c] at *
  rw [hqm'] at *
  omega


section Run

variable (σ : Fin n → Equiv.Perm (Fin m)) (w : Fin m → Fin n)

theorem best_mem {a : Fin n} {S : Finset (Fin m)} (hS : S.Nonempty) (f : Fin m) :
    best σ a S f ∈ S := by
  unfold best
  rw [dif_pos hS]
  have h := (S.map (σ a).toEmbedding).max'_mem (by simpa using hS)
  rw [Finset.mem_map] at h
  obtain ⟨x, hx, hxe⟩ := h
  rw [← hxe]
  simpa using hx

theorem le_val_best {a : Fin n} {S : Finset (Fin m)} (hS : S.Nonempty) (f : Fin m) {g : Fin m}
    (hg : g ∈ S) : val σ a g ≤ val σ a (best σ a S f) := by
  unfold best val
  rw [dif_pos hS]
  simp only [Equiv.apply_symm_apply, add_le_add_iff_right, Fin.val_fin_le]
  exact (S.map (σ a).toEmbedding).le_max' _ (Finset.mem_map_of_mem _ hg)

theorem rem_succ_of_lt {k : ℕ} (hk : k < m) :
    rem σ w (k + 1) = rem σ w k \ {taken σ w ⟨k, hk⟩} := by
  simp [rem, hk, taken]

theorem rem_card : ∀ k, k ≤ m → (rem σ w k).card = m - k
  | 0, _ => by simp [rem]
  | k + 1, hk => by
    have hk' : k < m := hk
    have ih := rem_card k hk'.le
    have hne : (rem σ w k).Nonempty := by
      rw [← Finset.card_pos, ih]; omega
    rw [rem_succ_of_lt σ w hk', Finset.card_sdiff_of_subset, ih]
    · simp; omega
    · simpa [taken] using best_mem σ hne (⟨k, hk'⟩ : Fin m)

theorem rem_nonempty (t : Fin m) : (rem σ w t).Nonempty := by
  rw [← Finset.card_pos, rem_card σ w t t.isLt.le]; omega

theorem taken_mem_rem (t : Fin m) : taken σ w t ∈ rem σ w t :=
  best_mem σ (rem_nonempty σ w t) t

theorem rem_antitone {k l : ℕ} (hkl : k ≤ l) : rem σ w l ⊆ rem σ w k := by
  induction hkl with
  | refl => exact le_rfl
  | step h ih =>
    rename_i l'
    refine subset_trans ?_ ih
    by_cases hl : l' < m
    · rw [rem_succ_of_lt σ w hl]; exact Finset.sdiff_subset
    · simp [rem, hl]

theorem taken_not_mem_rem {s t : Fin m} (hst : s < t) : taken σ w s ∉ rem σ w t := by
  intro h
  have h1 : rem σ w t ⊆ rem σ w (s + 1) := rem_antitone σ w (by omega)
  have h2 := h1 h
  rw [rem_succ_of_lt σ w s.isLt] at h2
  simp at h2

theorem taken_injective : Function.Injective (taken σ w) := by
  intro s t hst
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact taken_not_mem_rem σ w h (hst ▸ taken_mem_rem σ w t)
  · exact taken_not_mem_rem σ w h (hst.symm ▸ taken_mem_rem σ w s)

theorem taken_bijective : Function.Bijective (taken σ w) :=
  (taken_injective σ w).bijective_of_finite

/-- Lemma 2.1 (necessity): the picker at turn `p` values her good above every later good. -/
theorem val_taken_lt {p t : Fin m} (hpt : p < t) :
    val σ (w p) (taken σ w t) < val σ (w p) (taken σ w p) := by
  have hmem : taken σ w t ∈ rem σ w p := rem_antitone σ w hpt.le (taken_mem_rem σ w t)
  have hle : val σ (w p) (taken σ w t) ≤ val σ (w p) (taken σ w p) :=
    le_val_best σ (a := w p) (rem_nonempty σ w p) p hmem
  rcases lt_or_eq_of_le hle with h | h
  · exact h
  · exfalso
    have hσ : σ (w p) (taken σ w t) = σ (w p) (taken σ w p) := by
      unfold val at h; exact Fin.ext (by omega)
    have := taken_injective σ w ((σ (w p)).injective hσ)
    exact absurd this (ne_of_gt hpt)

theorem val_injective (a : Fin n) : Function.Injective (val σ a) := by
  intro x y h
  unfold val at h
  exact (σ a).injective (Fin.ext (by omega))

/-- Lemma 2.3 (chronological floor): the good taken at turn `p` is worth at least
`m - p` (that is, `m + 1 - t` for the 1-indexed turn `t = p + 1`) to the agent who takes it. -/
theorem chrono_floor (p : Fin m) : m - p ≤ val σ (w p) (taken σ w p) := by
  set V := val σ (w p) (taken σ w p)
  have hsub : (rem σ w p).image (val σ (w p)) ⊆ Finset.Icc 1 V := by
    intro x hx
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hx
    simp only [Finset.mem_Icc]
    exact ⟨by simp [val], le_val_best σ (a := w p) (rem_nonempty σ w p) p hg⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (val_injective σ (w p)), rem_card σ w p p.isLt.le] at this
  simpa using this

/-- The turns of agent `a`. -/
def turns (w : Fin m → Fin n) (a : Fin n) : Finset (Fin m) := univ.filter fun t => w t = a

/-- `F_a`: the value of `a`'s bundle when every agent ranks the goods in the order taken
(the good taken at the 0-indexed turn `t` is worth `m - t`). -/
def chrono (w : Fin m → Fin n) (a : Fin n) : ℕ := ∑ t ∈ turns w a, (m - (t : ℕ))

theorem bundle_eq_image (σ : Fin n → Equiv.Perm (Fin m)) (w : Fin m → Fin n) (a : Fin n) :
    bundle σ w a = (turns w a).image (taken σ w) := rfl

/-- The common chronological profile: every agent values good `g` at `m - g`. -/
def chronoProfile (n m : ℕ) : Fin n → Equiv.Perm (Fin m) := fun _ => Fin.revPerm

theorem val_chrono (a : Fin n) (g : Fin m) : val (chronoProfile n m) a g = m - (g : ℕ) := by
  simp [val, chronoProfile, Fin.val_rev]; omega

theorem best_eq_of_max (σ : Fin n → Equiv.Perm (Fin m)) {a : Fin n} {S : Finset (Fin m)}
    (f : Fin m) {x : Fin m} (hx : x ∈ S) (hmax : ∀ y ∈ S, val σ a y ≤ val σ a x) :
    best σ a S f = x := by
  have hS : S.Nonempty := ⟨x, hx⟩
  have h1 := le_val_best σ (a := a) hS f hx
  have h2 := hmax _ (best_mem σ (a := a) hS f)
  exact (val_injective σ a) (le_antisymm h2 h1)

/-- Under the common chronological profile the remaining goods after `k` turns are those
with index `≥ k`, and good `t` is taken at turn `t`. -/
theorem rem_chrono (w : Fin m → Fin n) :
    ∀ k, k ≤ m → rem (chronoProfile n m) w k = univ.filter fun g : Fin m => k ≤ (g : ℕ)
  | 0, _ => by simp [rem]
  | k + 1, hk => by
    have hk' : k < m := hk
    rw [rem_succ_of_lt _ w hk', rem_chrono w k hk'.le]
    have ht : taken (chronoProfile n m) w ⟨k, hk'⟩ = ⟨k, hk'⟩ := by
      unfold taken
      rw [rem_chrono w k hk'.le]
      apply best_eq_of_max
      · simp
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        rw [val_chrono, val_chrono]; simp only; omega
    rw [ht]
    ext g
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      have : (g : ℕ) ≠ k := fun h => h2 (Fin.ext h)
      omega
    · intro h
      exact ⟨by omega, fun h' => by rw [h'] at h; simp at h⟩

theorem taken_chrono (w : Fin m → Fin n) (t : Fin m) : taken (chronoProfile n m) w t = t := by
  unfold taken
  rw [rem_chrono w t t.isLt.le]
  apply best_eq_of_max
  · simp
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rw [val_chrono, val_chrono]; omega

theorem bundle_chrono (w : Fin m → Fin n) (a : Fin n) :
    bundle (chronoProfile n m) w a = turns w a := by
  rw [bundle_eq_image]
  conv_rhs => rw [← Finset.image_id (s := turns w a)]
  exact Finset.image_congr (fun t _ => taken_chrono w t)

theorem worth_image_erase (σ : Fin n → Equiv.Perm (Fin m)) (w : Fin m → Fin n) (i : Fin n)
    (Q : Finset (Fin m)) (tg : Fin m) :
    worth σ i (Q.image (taken σ w) \ {taken σ w tg}) = ∑ t ∈ Q.erase tg, val σ i (taken σ w t) := by
  have hinj := taken_injective σ w
  have : Q.image (taken σ w) \ {taken σ w tg} = (Q.erase tg).image (taken σ w) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_singleton, Finset.mem_erase]
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, hne⟩
      exact ⟨t, ⟨fun h => hne (h ▸ rfl), ht⟩, rfl⟩
    · rintro ⟨t, ⟨hne, ht⟩, rfl⟩
      exact ⟨⟨t, ht, rfl⟩, fun h => hne (hinj h)⟩
  rw [this, worth, Finset.sum_image (fun x _ y _ h => hinj h)]

/-- **Theorem 3.1 (two agents, EFX).** For two agents and an arc `i → j` whose target picks at
least once, the word is EFX along `i → j` for every positive-Borda profile if and only if it is so
under identical (chronological) rankings, that is, iff `F_j - c(d_j) ≤ F_i`, where `d_j` is the last
turn of `j` and `c(t) = m - t`. -/
theorem two_agent_arc_iff (w : Fin m → Fin 2) {i j : Fin 2} (hij : i ≠ j)
    (hQ : (turns w j).Nonempty) :
    (∀ σ : Fin 2 → Equiv.Perm (Fin m), ∀ g ∈ bundle σ w j,
        worth σ i (bundle σ w j \ {g}) ≤ worth σ i (bundle σ w i)) ↔
      chrono w j ≤ chrono w i + (m - ((turns w j).max' hQ : ℕ)) := by
  set Q := turns w j
  set P := turns w i
  set d := Q.max' hQ
  have hdQ : d ∈ Q := Q.max'_mem hQ
  have hsplitQ : chrono w j = ∑ t ∈ Q.erase d, (m - (t : ℕ)) + (m - (d : ℕ)) :=
    (Finset.sum_erase_add _ _ hdQ).symm
  constructor
  · intro h
    have := h (chronoProfile 2 m) d (by rw [bundle_chrono]; exact hdQ)
    rw [bundle_chrono, bundle_chrono] at this
    have e1 : worth (chronoProfile 2 m) i (Q \ {d}) = ∑ t ∈ Q.erase d, (m - (t : ℕ)) := by
      rw [worth, Finset.sdiff_singleton_eq_erase]
      exact Finset.sum_congr rfl (fun t _ => val_chrono i t)
    have e2 : worth (chronoProfile 2 m) i P = chrono w i := by
      rw [worth, chrono]
      exact Finset.sum_congr rfl (fun t _ => val_chrono i t)
    rw [e1, e2] at this
    omega
  · intro h σ g hg
    rw [bundle_eq_image] at hg
    obtain ⟨tg, htg, rfl⟩ := Finset.mem_image.mp hg
    rw [bundle_eq_image, worth_image_erase, bundle_eq_image, worth,
      Finset.sum_image (fun x _ y _ hxy => taken_injective σ w hxy)]
    set u : Fin m → ℕ := fun t => val σ i (taken σ w t)
    have hu : Function.Injective u := (val_injective σ i).comp (taken_injective σ w)
    have hr : ∀ t, 1 ≤ u t ∧ u t ≤ m := by
      intro t; simp only [u, val]; constructor
      · omega
      · have := (σ i (taken σ w t)).isLt; omega
    have hdisj : Disjoint P Q := by
      rw [Finset.disjoint_left]
      intro t htP htQ
      simp only [P, Q, turns, Finset.mem_filter] at htP htQ
      exact hij (htP.2.symm.trans htQ.2)
    have hcov : P ∪ Q = Finset.univ := by
      ext t
      simp only [P, Q, turns, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      have : ∀ a b c : Fin 2, a ≠ b → c = a ∨ c = b := by decide
      exact this i j (w t) hij
    have hadm : ∀ p ∈ P, ∀ t, p < t → u t < u p := by
      intro p hp t hpt
      simp only [P, turns, Finset.mem_filter] at hp
      have := val_taken_lt σ w hpt
      simp only [u]; rw [← hp.2]; exact this
    have key := two_agent_bound u hu hr P Q hdisj hcov hadm tg htg
    have hd : Q.max' ⟨tg, htg⟩ = d := rfl
    rw [hd] at key
    have hdm : (d : ℕ) < m := d.isLt
    have e3 : ((∑ t ∈ Q, (m - (t : ℕ)) : ℕ) : ℤ) = (chrono w j : ℤ) := rfl
    have e4 : ((∑ t ∈ P, (m - (t : ℕ)) : ℕ) : ℤ) = (chrono w i : ℤ) := rfl
    rw [e3, e4] at key
    have : ((∑ t ∈ Q.erase tg, u t : ℕ) : ℤ) ≤ ((∑ t ∈ P, u t : ℕ) : ℤ) := by
      push_cast at key h ⊢; omega
    exact_mod_cast this


/-- The two-agent defect bound, for every profile and every removed target good. -/
theorem two_agent_defect_le (w : Fin m → Fin 2) {i j : Fin 2} (hij : i ≠ j)
    (hQ : (turns w j).Nonempty) (σ : Fin 2 → Equiv.Perm (Fin m)) (g : Fin m)
    (hg : g ∈ bundle σ w j) :
    (worth σ i (bundle σ w j \ {g}) : ℤ) - worth σ i (bundle σ w i) ≤
      (chrono w j : ℤ) - chrono w i - (m - ((turns w j).max' hQ : ℕ) : ℕ) := by
  set Q := turns w j
  set P := turns w i
  set d := Q.max' hQ
  rw [bundle_eq_image] at hg
  obtain ⟨tg, htg, rfl⟩ := Finset.mem_image.mp hg
  rw [bundle_eq_image, worth_image_erase, bundle_eq_image, worth,
    Finset.sum_image (fun x _ y _ hxy => taken_injective σ w hxy)]
  set u : Fin m → ℕ := fun t => val σ i (taken σ w t)
  have hu : Function.Injective u := (val_injective σ i).comp (taken_injective σ w)
  have hr : ∀ t, 1 ≤ u t ∧ u t ≤ m := by
    intro t; simp only [u, val]; constructor
    · omega
    · have := (σ i (taken σ w t)).isLt; omega
  have hdisj : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro t htP htQ
    simp only [P, Q, turns, Finset.mem_filter] at htP htQ
    exact hij (htP.2.symm.trans htQ.2)
  have hcov : P ∪ Q = Finset.univ := by
    ext t
    simp only [P, Q, turns, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    have : ∀ a b c : Fin 2, a ≠ b → c = a ∨ c = b := by decide
    exact this i j (w t) hij
  have hadm : ∀ p ∈ P, ∀ t, p < t → u t < u p := by
    intro p hp t hpt
    simp only [P, turns, Finset.mem_filter] at hp
    have := val_taken_lt σ w hpt
    simp only [u]; rw [← hp.2]; exact this
  have key := two_agent_bound u hu hr P Q hdisj hcov hadm tg htg
  have hd : Q.max' ⟨tg, htg⟩ = d := rfl
  rw [hd] at key
  have hdm : (d : ℕ) < m := d.isLt
  have e3 : ((∑ t ∈ Q, (m - (t : ℕ)) : ℕ) : ℤ) = (chrono w j : ℤ) := rfl
  have e4 : ((∑ t ∈ P, (m - (t : ℕ)) : ℕ) : ℤ) = (chrono w i : ℤ) := rfl
  rw [e3, e4] at key
  push_cast at key ⊢
  have hcd : ((m - (d : ℕ) : ℕ) : ℤ) = (m : ℤ) - (d : ℕ) := by omega
  rw [hcd]
  linarith

end Run

/-- `F_a` computed on a list: the first letter of a word of length `m` is worth `m`. -/
def Fw : List (Fin n) → Fin n → ℕ
  | [], _ => 0
  | x :: w, a => Fw w a + if x = a then w.length + 1 else 0

theorem chrono_eq_Fw (w : List (Fin n)) (a : Fin n) : chrono (turnFn w) a = Fw w a := by
  induction w with
  | nil => simp [chrono, turns, Fw]
  | cons x w ih =>
    rw [Fw, ← ih]
    simp only [chrono, turns, Finset.sum_filter]
    refine (Fin.sum_univ_succ (n := w.length) (fun t : Fin (w.length + 1) =>
      if turnFn (x :: w) t = a then (w.length + 1) - (t : ℕ) else 0)).trans ?_
    simp only [turnFn, List.length_cons, List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero,
      Fin.val_succ, List.getElem_cons_succ, Nat.sub_zero]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    rw [Nat.add_sub_add_right]
    congr

/-- `c(d_j)` computed on a list: one plus the number of letters after the last `j` (`0` if absent). -/
def lastC : List (Fin n) → Fin n → ℕ
  | [], _ => 0
  | x :: w, j => if j ∈ w then lastC w j else if x = j then w.length + 1 else 0

theorem exists_last (j : Fin n) : ∀ w : List (Fin n), j ∈ w →
    ∃ t0 : Fin w.length, w[t0] = j ∧ (∀ t : Fin w.length, w[t] = j → t ≤ t0) ∧
      w.length - (t0 : ℕ) = lastC w j
  | [], h => absurd h (List.not_mem_nil)
  | x :: w, h => by
    by_cases hw : j ∈ w
    · obtain ⟨t0, h1, h2, h3⟩ := exists_last j w hw
      refine ⟨t0.succ, by simpa using h1, ?_, ?_⟩
      · intro t ht
        refine Fin.cases (motive := fun t : Fin (w.length + 1) => (x :: w)[t] = j → t ≤ t0.succ)
          (fun _ => Fin.zero_le _) (fun s hs => ?_) t ht
        have := h2 s (by simpa using hs)
        exact Fin.succ_le_succ_iff.mpr this
      · simp only [lastC, hw, if_true, List.length_cons, Fin.val_succ]; omega
    · have hx : x = j := by
        rcases List.mem_cons.mp h with h | h
        · exact h.symm
        · exact absurd h hw
      refine ⟨⟨0, by simp⟩, by simpa using hx, ?_, ?_⟩
      · intro t ht
        refine Fin.cases (motive := fun t : Fin (w.length + 1) => (x :: w)[t] = j → t ≤ ⟨0, by simp⟩)
          (fun _ => le_rfl) (fun s hs => ?_) t ht
        have hs' : w[s] = j := by simpa using hs
        exact absurd (hs' ▸ List.getElem_mem s.isLt) hw
      · simp [lastC, hw, hx]

theorem mem_turns {w : Fin m → Fin n} {j : Fin n} {t : Fin m} : t ∈ turns w j ↔ w t = j := by
  simp only [turns, Finset.mem_filter, Finset.mem_univ, true_and]

theorem lastC_eq (w : List (Fin n)) (j : Fin n) (hQ : (turns (turnFn w) j).Nonempty) :
    w.length - ((turns (turnFn w) j).max' hQ : ℕ) = lastC w j := by
  obtain ⟨t, ht⟩ := hQ
  have hjw : j ∈ w := by
    rw [mem_turns] at ht
    exact ht ▸ List.get_mem w t
  obtain ⟨t0, h1, h2, h3⟩ := exists_last j w hjw
  have hmax : (turns (turnFn w) j).max' ⟨t, ht⟩ = t0 := by
    apply le_antisymm
    · apply Finset.max'_le
      intro s hs
      rw [mem_turns] at hs
      exact h2 s (by simpa [turnFn] using hs)
    · apply Finset.le_max'
      rw [mem_turns]; simpa [turnFn] using h1
  rw [hmax, h3]

theorem mem_iff_turns_nonempty (w : List (Fin n)) (j : Fin n) :
    j ∈ w ↔ (turns (turnFn w) j).Nonempty := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := List.get_of_mem h
    exact ⟨t, mem_turns.mpr ht⟩
  · rintro ⟨t, ht⟩
    rw [mem_turns] at ht
    exact ht ▸ List.get_mem w t

/-- **Theorem 3.1 on words**: a word over two agents is universal (EFX for every positive-Borda
profile) iff for each agent `j` who picks, `F_j ≤ F_i + c(d_j)` for the other agent `i`. -/
theorem universal_two_iff (w : List (Fin 2)) :
    Universal ⊤ w ↔ ∀ i j : Fin 2, i ≠ j → j ∈ w → Fw w j ≤ Fw w i + lastC w j := by
  constructor
  · intro hU i j hij hj
    have hQ := (mem_iff_turns_nonempty w j).mp hj
    have := (two_agent_arc_iff (turnFn w) hij hQ).mp (fun σ => hU σ i j hij)
    rwa [chrono_eq_Fw, chrono_eq_Fw, lastC_eq] at this
  · intro h σ i j hij g hg
    have hQ : (turns (turnFn w) j).Nonempty := by
      rw [bundle_eq_image] at hg
      obtain ⟨t, ht, -⟩ := Finset.mem_image.mp hg
      exact ⟨t, ht⟩
    have hj := (mem_iff_turns_nonempty w j).mpr hQ
    have key := h i j hij hj
    rw [← chrono_eq_Fw, ← chrono_eq_Fw, ← lastC_eq w j hQ] at key
    exact (two_agent_arc_iff (turnFn w) hij hQ).mpr key σ g hg


theorem Fw_append (u v : List (Fin n)) (a : Fin n) :
    Fw (u ++ v) a = Fw u a + v.length * u.count a + Fw v a := by
  induction u with
  | nil => simp [Fw]
  | cons x u ih =>
    simp only [List.cons_append, Fw, ih, List.length_append, List.count_cons]
    by_cases h : x = a
    · simp [h]; ring
    · simp [h]

theorem lastC_of_not_mem {v : List (Fin n)} {j : Fin n} (h : j ∉ v) : lastC v j = 0 := by
  induction v with
  | nil => rfl
  | cons y v ih =>
    simp only [List.mem_cons, not_or] at h
    simp [lastC, h.2, Ne.symm h.1]

theorem lastC_append (u v : List (Fin n)) (j : Fin n) :
    lastC (u ++ v) j = if j ∈ v then lastC v j else if j ∈ u then lastC u j + v.length else 0 := by
  induction u with
  | nil =>
    split_ifs with h h'
    · rfl
    · simp at h'
    · exact lastC_of_not_mem h
  | cons x u ih =>
    simp only [List.cons_append, lastC, List.mem_append, ih, List.mem_cons, List.length_append]
    by_cases hv : j ∈ v
    · simp [hv]
    · by_cases hu : j ∈ u
      · simp [hv, hu]
      · by_cases hx : x = j
        · simp [hv, hu, hx]; ring
        · simp [hv, hu, hx, Ne.symm hx]

/-- The two-agent universality criterion of Theorem 3.1, as a decidable predicate on words. -/
def Good (w : List (Fin 2)) : Prop := ∀ i j : Fin 2, i ≠ j → j ∈ w → Fw w j ≤ Fw w i + lastC w j

instance (w : List (Fin 2)) : Decidable (Good w) := by unfold Good; infer_instance

/-- A word is neutral if both agents pick equally often and have equal chronological values. -/
def Neutral (u : List (Fin 2)) : Prop := u.count 0 = u.count 1 ∧ Fw u 0 = Fw u 1

instance (u : List (Fin 2)) : Decidable (Neutral u) := by unfold Neutral; infer_instance

theorem Fw_eq_of_neutral {u : List (Fin 2)} (hu : Neutral u) (v : List (Fin 2)) (i j : Fin 2) :
    (Fw (u ++ v) j : ℤ) - Fw (u ++ v) i = (Fw v j : ℤ) - Fw v i := by
  have hc : ∀ a : Fin 2, u.count a = u.count 0 ∧ Fw u a = Fw u 0 := by
    intro a; fin_cases a
    · simp
    · exact ⟨hu.1.symm, hu.2.symm⟩
  rw [Fw_append, Fw_append, (hc i).1, (hc i).2, (hc j).1, (hc j).2]
  push_cast; ring

/-- After a neutral word, the criterion depends only on what follows. -/
theorem good_append_neutral {u : List (Fin 2)} (hu : Neutral u) (v : List (Fin 2)) :
    Good (u ++ v) ↔ Good v := by
  constructor
  · intro h i j hij hj
    have := h i j hij (List.mem_append_right u hj)
    have e := Fw_eq_of_neutral hu v i j
    rw [lastC_append, if_pos hj] at this
    omega
  · intro h i j hij hj
    have e := Fw_eq_of_neutral hu v i j
    by_cases hjv : j ∈ v
    · have := h i j hij hjv
      rw [lastC_append, if_pos hjv]
      omega
    · have h0 : Fw v j = 0 := by
        clear e h hj
        induction v with
        | nil => rfl
        | cons y v ih =>
          simp only [List.mem_cons, not_or] at hjv
          simp [Fw, ih hjv.2, Ne.symm hjv.1]
      rw [h0] at e
      omega

theorem neutral_append {u v : List (Fin 2)} (hu : Neutral u) (hv : Neutral v) : Neutral (u ++ v) := by
  refine ⟨by simp [List.count_append, hu.1, hv.1], ?_⟩
  rw [Fw_append, Fw_append, hu.1, hu.2, hv.2]

theorem neutral_ABBA : Neutral [0, 1, 1, 0] := by decide
theorem neutral_BAAB : Neutral [1, 0, 0, 1] := by decide


/-- Every prefix of `w` satisfies the two-agent criterion. -/
def AllPrefGood (w : List (Fin 2)) : Prop := ∀ k ≤ w.length, Good (w.take k)

instance (w : List (Fin 2)) : Decidable (AllPrefGood w) := by unfold AllPrefGood; infer_instance

theorem allPrefGood_append_neutral {u : List (Fin 2)} (hu : Neutral u) (v : List (Fin 2)) :
    AllPrefGood (u ++ v) ↔ AllPrefGood u ∧ AllPrefGood v := by
  constructor
  · intro h
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · have := h k (by simp; omega)
      rwa [List.take_append_of_le_length hk] at this
    · have := h (u.length + k) (by simp; omega)
      rw [List.take_append, show u.length + k - u.length = k by omega,
        List.take_of_length_le (by omega)] at this
      exact (good_append_neutral hu _).mp this
  · rintro ⟨h1, h2⟩ k hk
    by_cases hku : k ≤ u.length
    · rw [List.take_append_of_le_length hku]; exact h1 k hku
    · rw [List.take_append, List.take_of_length_le (by omega)]
      exact (good_append_neutral hu _).mpr (h2 _ (by simp at hk; omega))

theorem allPrefGood_take {w : List (Fin 2)} (h : AllPrefGood w) (k : ℕ) :
    AllPrefGood (w.take k) := by
  intro l hl
  rw [List.take_take]
  exact h _ (by simp at hl ⊢; omega)

/-- The two blocks. -/
def IsBlock (b : List (Fin 2)) : Prop := b = [0, 1, 1, 0] ∨ b = [1, 0, 0, 1]

theorem small_case (w : List (Fin 2)) (hw : w.length ≤ 4) :
    AllPrefGood w ↔ (w <+: [0, 1, 1, 0] ∨ w <+: [1, 0, 0, 1]) := by
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, w⟩⟩⟩⟩⟩
  · decide
  · revert a; decide
  · revert a b; decide
  · revert a b c; decide
  · revert a b c d; decide
  · simp at hw; omega

theorem four_case (b : List (Fin 2)) (hb : b.length = 4) (h : AllPrefGood b) : IsBlock b := by
  rcases b with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, w⟩⟩⟩⟩⟩ <;> simp at hb
  revert h; unfold IsBlock; revert a b c d; decide

theorem block_neutral {b : List (Fin 2)} (hb : IsBlock b) : Neutral b := by
  rcases hb with rfl | rfl
  · exact neutral_ABBA
  · exact neutral_BAAB

theorem block_allPrefGood {b : List (Fin 2)} (hb : IsBlock b) : AllPrefGood b := by
  rcases hb with rfl | rfl <;> decide

theorem block_length {b : List (Fin 2)} (hb : IsBlock b) : b.length = 4 := by
  rcases hb with rfl | rfl <;> rfl

/-- The combinatorial core of Theorem 3.2: every prefix satisfies the criterion iff the word is a
prefix of a concatenation of the blocks `ABBA` and `BAAB`. -/
theorem allPrefGood_iff (w : List (Fin 2)) :
    AllPrefGood w ↔ ∃ bs : List (List (Fin 2)), (∀ b ∈ bs, IsBlock b) ∧ w <+: bs.flatten := by
  induction hN : w.length using Nat.strong_induction_on generalizing w with
  | _ N IH =>
    by_cases hw : w.length ≤ 4
    · rw [small_case w hw]
      constructor
      · rintro (h | h)
        · exact ⟨[[0, 1, 1, 0]], by simp [IsBlock], by simpa using h⟩
        · exact ⟨[[1, 0, 0, 1]], by simp [IsBlock], by simpa using h⟩
      · rintro ⟨bs, hbs, hpre⟩
        rcases bs with _ | ⟨b, bs⟩
        · left
          rw [List.flatten_nil, List.prefix_nil] at hpre
          subst hpre; exact List.nil_prefix
        · have hb := hbs b (by simp)
          have hbl := block_length hb
          have : w <+: b := by
            simp only [List.flatten_cons] at hpre
            exact List.prefix_of_prefix_length_le hpre (List.prefix_append _ _) (by omega)
          rcases hb with rfl | rfl
          · exact Or.inl this
          · exact Or.inr this
    · have hsplit : w.take 4 ++ w.drop 4 = w := List.take_append_drop 4 w
      have ih := IH (w.drop 4).length (by simp; omega) (w.drop 4) rfl
      constructor
      · intro h
        have hb : IsBlock (w.take 4) :=
          four_case _ (by simp; omega) (allPrefGood_take h 4)
        have h2 := ((allPrefGood_append_neutral (block_neutral hb) (w.drop 4)).mp
          (by rw [hsplit]; exact h)).2
        obtain ⟨bs, hbs, hpre⟩ := ih.mp h2
        refine ⟨w.take 4 :: bs, ?_, ?_⟩
        · intro b hb'
          rcases List.mem_cons.mp hb' with rfl | h'
          · exact hb
          · exact hbs b h'
        · rw [List.flatten_cons]
          have := (List.prefix_append_right_inj (w.take 4)).mpr hpre
          rwa [hsplit] at this
      · rintro ⟨bs, hbs, hpre⟩
        rcases bs with _ | ⟨b, bs⟩
        · rw [List.flatten_nil, List.prefix_nil] at hpre
          subst hpre; simp at hw
        · have hb := hbs b (by simp)
          have hbl := block_length hb
          simp only [List.flatten_cons] at hpre
          have htake : w.take 4 = b := by
            have h1 : w.take 4 <+: b ++ bs.flatten := (List.take_prefix 4 w).trans hpre
            have h2 : w.take 4 <+: b :=
              List.prefix_of_prefix_length_le h1 (List.prefix_append _ _) (by simp; omega)
            exact h2.eq_of_length (by simp; omega)
          have hdrop : w.drop 4 <+: bs.flatten := by
            rw [← hsplit, htake] at hpre
            exact (List.prefix_append_right_inj b).mp hpre
          have h2 := ih.mpr ⟨bs, fun b' hb' => hbs b' (List.mem_cons_of_mem _ hb'), hdrop⟩
          rw [← hsplit, htake]
          exact (allPrefGood_append_neutral (block_neutral hb) _).mpr ⟨block_allPrefGood hb, h2⟩


theorem universal_two_iff_good (w : List (Fin 2)) : Universal ⊤ w ↔ Good w := by
  rw [universal_two_iff]; rfl

/-- **Theorem 3.2 (fair after every pick).** A word over two agents `A = 0`, `B = 1` has all its
prefixes universal (EFX for every positive-Borda profile) iff it is a prefix of a concatenation of
the blocks `ABBA` and `BAAB`. -/
theorem fair_after_every_pick (w : List (Fin 2)) :
    (∀ k ≤ w.length, Universal ⊤ (w.take k)) ↔
      ∃ bs : List (List (Fin 2)), (∀ b ∈ bs, b = [0, 1, 1, 0] ∨ b = [1, 0, 0, 1]) ∧
        w <+: bs.flatten := by
  simp only [universal_two_iff_good]
  exact allPrefGood_iff w


/-- `(AB)^k`. -/
def ab : ℕ → List (Fin 2)
  | 0 => []
  | k + 1 => ab k ++ [0, 1]

theorem ab_facts : ∀ k, (ab k).length = 2 * k ∧ (ab k).count 0 = k ∧ (ab k).count 1 = k ∧
    Fw (ab k) 0 = k * (k + 1) ∧ Fw (ab k) 1 = k * k
  | 0 => by simp [ab, Fw]
  | k + 1 => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := ab_facts k
    refine ⟨by simp [ab, h1]; ring, by simp [ab, List.count_append, h2],
      by simp [ab, List.count_append, h3], ?_, ?_⟩
    · rw [ab, Fw_append, h4, h2]; simp [Fw]; ring
    · rw [ab, Fw_append, h5, h3]; simp [Fw]; ring

theorem lastC_ab (k : ℕ) (hk : 0 < k) : lastC (ab k) 0 = 2 ∧ lastC (ab k) 1 = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [ab, lastC_append, lastC_append]
  simp [lastC]

theorem good_ab (k : ℕ) : Good (ab k) ↔ k ≤ 2 := by
  obtain ⟨-, -, -, h4, h5⟩ := ab_facts k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · decide
  · obtain ⟨l0, l1⟩ := lastC_ab k hk
    have hk0 : (0 : Fin 2) ∈ ab k := by
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩; simp [ab]
    have hk1 : (1 : Fin 2) ∈ ab k := by
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩; simp [ab]
    constructor
    · intro h
      have := h 1 0 (by decide) hk0
      rw [h4, h5, l0] at this
      nlinarith
    · intro hk2 i j hij hj
      fin_cases i <;> fin_cases j <;> simp at hij
      · show Fw (ab k) 1 ≤ Fw (ab k) 0 + lastC (ab k) 1
        rw [h4, h5, l1]; nlinarith
      · show Fw (ab k) 0 ≤ Fw (ab k) 1 + lastC (ab k) 0
        rw [h4, h5, l0]; nlinarith

theorem good_ab_A (k : ℕ) : Good (ab k ++ [0]) ↔ k = 0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := ab_facts k
  have e0 : Fw (ab k ++ [0]) 0 = (k + 1) * (k + 1) := by
    rw [Fw_append, h4, h2]; simp [Fw]; ring
  have e1 : Fw (ab k ++ [0]) 1 = k * k + k := by
    rw [Fw_append, h5, h3]; simp [Fw]
  have l0 : lastC (ab k ++ [0]) 0 = 1 := by rw [lastC_append]; simp [lastC]
  constructor
  · intro h
    have := h 1 0 (by decide) (by simp)
    rw [e0, e1, l0] at this
    nlinarith
  · rintro rfl; decide

theorem flatten_replicate_take (k r : ℕ) (hr : r ≤ 1) :
    ((List.replicate (2 * k + r) ([0, 1] : List (Fin 2))).flatten).take (2 * k + r) =
      ab k ++ (if r = 1 then [0] else []) := by
  have hab : ∀ k, (List.replicate k ([0, 1] : List (Fin 2))).flatten = ab k := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ', List.flatten_append, ih]; simp [ab]
  have hsplit : List.replicate (2 * k + r) ([0, 1] : List (Fin 2)) =
      List.replicate k [0, 1] ++ List.replicate (k + r) [0, 1] := by
    rw [List.replicate_append_replicate]; congr 1; omega
  rw [hsplit, List.flatten_append, hab, List.take_append, (ab_facts k).1]
  rw [List.take_of_length_le (by rw [(ab_facts k).1]; omega)]
  congr 1
  rw [show 2 * k + r - 2 * k = r by omega]
  interval_cases r
  · simp
  · rcases Nat.eq_zero_or_pos (k + 1) with h | h
    · omega
    · obtain ⟨j, hj⟩ : ∃ j, k + 1 = j + 1 := ⟨k, rfl⟩
      rw [hj, List.replicate_succ]; simp

/-- **Remark 3.3.** Plain alternation `ABAB⋯` (the prefix of length `m` of `(AB)^∞`) is
universal for two agents exactly for `m ∈ {0, 1, 2, 4}`. -/
theorem alternation_universal_iff (m : ℕ) :
    Universal ⊤ (((List.replicate m ([0, 1] : List (Fin 2))).flatten).take m) ↔
      m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 4 := by
  rw [universal_two_iff_good]
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r ≤ 1 ∧ m = 2 * k + r := ⟨m / 2, m % 2, by omega, by omega⟩
  rw [flatten_replicate_take k r hr]
  interval_cases r
  · simp only [if_neg (by decide : ¬ (0 : ℕ) = 1), List.append_nil, good_ab]; omega
  · rw [if_pos rfl, good_ab_A]; omega


/-! ### Counting the words that are fair after every pick, and the Thue–Morse word -/

/-- Letter `r` of the block that starts with `c` (`c, 1-c, 1-c, c`). -/
def pat (c : Fin 2) (r : ℕ) : Fin 2 := if r = 1 ∨ r = 2 then 1 - c else c

/-- Pointwise form of "prefix of a concatenation of blocks". -/
def Pat (w : List (Fin 2)) : Prop :=
  ∀ t < w.length, w.getD t 0 = pat (w.getD (4 * (t / 4)) 0) (t % 4)

theorem pat_short (w : List (Fin 2)) (hw : w.length ≤ 4) :
    Pat w ↔ (w <+: [0, 1, 1, 0] ∨ w <+: [1, 0, 0, 1]) := by
  unfold Pat pat
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, w⟩⟩⟩⟩⟩
  · decide
  · revert a; decide
  · revert a b; decide
  · revert a b c; decide
  · revert a b c d; decide
  · simp at hw; omega

theorem block_pat {b : List (Fin 2)} (hb : IsBlock b) : Pat b := by
  rcases hb with rfl | rfl <;> (unfold Pat pat; decide)

theorem pat_block {b : List (Fin 2)} (hb4 : b.length = 4) (hb : Pat b) : IsBlock b := by
  rw [pat_short b hb4.le] at hb
  rcases hb with h | h
  · left; exact h.eq_of_length (by simp [hb4])
  · right; exact h.eq_of_length (by simp [hb4])

theorem getD_append_block {b : List (Fin 2)} (hb : b.length = 4) (v : List (Fin 2)) (t : ℕ) :
    (b ++ v).getD t 0 = if t < 4 then b.getD t 0 else v.getD (t - 4) 0 := by
  split_ifs with h
  · rw [List.getD_append _ _ _ _ (by omega)]
  · rw [List.getD_append_right _ _ _ _ (by omega), hb]

theorem pat_append {b : List (Fin 2)} (hb : IsBlock b) (v : List (Fin 2)) :
    Pat (b ++ v) ↔ Pat v := by
  have h4 := block_length hb
  have hbp := block_pat hb
  constructor
  · intro h t ht
    have := h (t + 4) (by simp [h4]; omega)
    rw [getD_append_block h4, getD_append_block h4, if_neg (by omega), if_neg (by omega),
      show t + 4 - 4 = t by omega, show 4 * ((t + 4) / 4) - 4 = 4 * (t / 4) by omega,
      show (t + 4) % 4 = t % 4 by omega] at this
    exact this
  · intro h t ht
    rw [getD_append_block h4, getD_append_block h4]
    by_cases ht4 : t < 4
    · rw [if_pos ht4, if_pos (by omega)]
      exact hbp t (by omega)
    · rw [if_neg ht4, if_neg (by omega),
        show 4 * (t / 4) - 4 = 4 * ((t - 4) / 4) by omega, show t % 4 = (t - 4) % 4 by omega]
      simp at ht
      exact h (t - 4) (by omega)

theorem pat_take {w : List (Fin 2)} (h : Pat w) (k : ℕ) : Pat (w.take k) := by
  intro t ht
  simp only [List.length_take] at ht
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take,
    List.getElem?_take, if_pos (by omega), if_pos (by omega), ← List.getD_eq_getElem?_getD,
    ← List.getD_eq_getElem?_getD]
  exact h t (by omega)

/-- `Pat` is exactly the block-concatenation criterion of Theorem 3.2. -/
theorem blocks_iff_pat (w : List (Fin 2)) :
    (∃ bs : List (List (Fin 2)), (∀ b ∈ bs, IsBlock b) ∧ w <+: bs.flatten) ↔ Pat w := by
  induction hN : w.length using Nat.strong_induction_on generalizing w with
  | _ N IH =>
    by_cases hw : w.length ≤ 4
    · rw [pat_short w hw]
      constructor
      · rintro ⟨bs, hbs, hp⟩
        rcases bs with _ | ⟨b, bs⟩
        · simp only [List.flatten_nil, List.prefix_nil] at hp
          subst hp; left; exact List.nil_prefix
        · have hb := hbs b List.mem_cons_self
          have hwb : w <+: b := List.prefix_of_prefix_length_le hp
            (by rw [List.flatten_cons]; exact List.prefix_append _ _)
            (by rw [block_length hb]; exact hw)
          rcases hb with rfl | rfl
          · left; exact hwb
          · right; exact hwb
      · rintro (h | h)
        · exact ⟨[[0, 1, 1, 0]], by simp [IsBlock], by simpa using h⟩
        · exact ⟨[[1, 0, 0, 1]], by simp [IsBlock], by simpa using h⟩
    · have hsplit : w = w.take 4 ++ w.drop 4 := (List.take_append_drop 4 w).symm
      have hlt : (w.drop 4).length < N := by simp; omega
      constructor
      · rintro ⟨bs, hbs, hp⟩
        rcases bs with _ | ⟨b, bs⟩
        · simp only [List.flatten_nil, List.prefix_nil] at hp
          subst hp; simp at hw
        · have hb := hbs b List.mem_cons_self
          rw [List.flatten_cons] at hp
          have hbw : b <+: w := List.prefix_of_prefix_length_le (List.prefix_append _ _) hp
            (by rw [block_length hb]; omega)
          obtain ⟨v, rfl⟩ := hbw
          rw [List.prefix_append_right_inj] at hp
          rw [pat_append hb]
          exact (IH _ (by simp [block_length hb] at hlt ⊢; omega) v rfl).mp
            ⟨bs, fun b' hb' => hbs b' (List.mem_cons_of_mem _ hb'), hp⟩
      · intro h
        have hb : IsBlock (w.take 4) :=
          pat_block (by simp; omega) (pat_take h 4)
        rw [hsplit, pat_append hb] at h
        obtain ⟨bs, hbs, hp⟩ := (IH _ hlt _ rfl).mpr h
        refine ⟨w.take 4 :: bs, ?_, ?_⟩
        · intro b' hb'
          rcases List.mem_cons.mp hb' with rfl | hb'
          · exact hb
          · exact hbs b' hb'
        · rw [List.flatten_cons, hsplit]
          rw [List.take_append_drop]
          conv_lhs => rw [← List.take_append_drop 4 w]
          exact (List.prefix_append_right_inj _).mpr hp

theorem fair_iff_pat (w : List (Fin 2)) :
    (∀ k ≤ w.length, Universal ⊤ (w.take k)) ↔ Pat w := by
  rw [fair_after_every_pick, ← blocks_iff_pat]
  rfl

theorem getD_ofFn {m : ℕ} (f : Fin m → Fin 2) (t : ℕ) (ht : t < m) :
    (List.ofFn f).getD t 0 = f ⟨t, ht⟩ := by
  simp [List.getD_eq_getElem?_getD, ht]

theorem pat_ofFn_iff {m : ℕ} (f : Fin m → Fin 2) :
    Pat (List.ofFn f) ↔ ∀ t : Fin m, f t = pat (f ⟨4 * (t / 4), by omega⟩) (t % 4) := by
  constructor
  · intro h t
    have := h t (by simp)
    rwa [getD_ofFn f t t.isLt, getD_ofFn f _ (by omega)] at this
  · intro h t ht
    simp only [List.length_ofFn] at ht
    rw [getD_ofFn f t ht, getD_ofFn f _ (by omega)]
    exact h ⟨t, ht⟩

theorem pat_zero (c : Fin 2) : pat c 0 = c := by simp [pat]

/-- **Theorem 3.2 (count).** For every `m` there are exactly `2 ^ ⌈m / 4⌉` words of length `m`
over two agents all of whose prefixes are universal. -/
theorem count_fair_words (m : ℕ) :
    Nat.card {f : Fin m → Fin 2 // ∀ k ≤ m, Universal ⊤ ((List.ofFn f).take k)} =
      2 ^ ((m + 3) / 4) := by
  have e1 : {f : Fin m → Fin 2 // ∀ k ≤ m, Universal ⊤ ((List.ofFn f).take k)} ≃
      {f : Fin m → Fin 2 // ∀ t : Fin m, f t = pat (f ⟨4 * (t / 4), by omega⟩) (t % 4)} :=
    Equiv.subtypeEquivRight (fun f => by
      rw [← pat_ofFn_iff, ← fair_iff_pat, List.length_ofFn])
  have e2 : {f : Fin m → Fin 2 // ∀ t : Fin m, f t = pat (f ⟨4 * (t / 4), by omega⟩) (t % 4)} ≃
      (Fin ((m + 3) / 4) → Fin 2) :=
    { toFun := fun f k => f.1 ⟨4 * k, by omega⟩
      invFun := fun c => ⟨fun t => pat (c ⟨t / 4, by omega⟩) (t % 4), fun t => by
        simp only
        rw [show 4 * ((t : ℕ) / 4) % 4 = 0 by omega, pat_zero]
        congr 2
        simp only [Fin.mk.injEq]
        omega⟩
      left_inv := fun f => by
        apply Subtype.ext; funext t
        simp only
        rw [f.2 t]
      right_inv := fun c => by
        funext k
        simp only
        rw [show 4 * (k : ℕ) % 4 = 0 by omega, pat_zero]
        congr 1
        apply Fin.ext
        simp only
        omega }
  rw [Nat.card_congr (e1.trans e2), Nat.card_fun]
  simp


theorem digits_sum_two (n b : ℕ) (hb : b < 2) :
    (Nat.digits 2 (2 * n + b)).sum = (Nat.digits 2 n).sum + b := by
  rcases Nat.eq_zero_or_pos (2 * n + b) with h | h
  · have hn : n = 0 := by omega
    have hb0 : b = 0 := by omega
    subst hn hb0; simp
  · rw [Nat.digits_def' (by norm_num) h, List.sum_cons,
      show (2 * n + b) % 2 = b by omega, show (2 * n + b) / 2 = n by omega]
    omega

theorem thueMorse_pat (t : ℕ) : thueMorse t = pat (thueMorse (4 * (t / 4))) (t % 4) := by
  have key : ∀ q r, r < 4 → (Nat.digits 2 (4 * q + r)).sum = (Nat.digits 2 q).sum + (r / 2 + r % 2) := by
    intro q r hr
    rw [show 4 * q + r = 2 * (2 * q + r / 2) + r % 2 by omega, digits_sum_two _ _ (by omega),
      digits_sum_two _ _ (by omega)]
    omega
  have h1 := key (t / 4) (t % 4) (by omega)
  have h2 := key (t / 4) 0 (by omega)
  rw [show 4 * (t / 4) + t % 4 = t by omega] at h1
  simp only [Nat.add_zero] at h2
  unfold thueMorse pat
  apply Fin.ext
  have hr : t % 4 < 4 := Nat.mod_lt _ (by norm_num)
  split_ifs with h
  · rw [Fin.sub_def]; simp only [Fin.val_one]
    rw [h1, h2]
    omega
  · show _ % 2 = _ % 2
    rw [h1, h2]
    omega

/-- **Theorem 3.2 (Thue–Morse).** Every prefix of the Thue–Morse word is universal for two agents. -/
theorem thueMorse_universal (m : ℕ) : Universal ⊤ (List.ofFn fun t : Fin m => thueMorse t) := by
  have h := (fair_iff_pat (List.ofFn fun t : Fin m => thueMorse t)).mpr
    ((pat_ofFn_iff _).mpr (fun t => thueMorse_pat t))
  have := h m (by simp)
  rwa [List.take_of_length_le (by simp)] at this

section General

variable {n : ℕ}

theorem val_le (σ : Fin n → Equiv.Perm (Fin m)) (a : Fin n) (g : Fin m) : val σ a g ≤ m := by
  have := (σ a g).isLt; unfold val; omega

theorem worth_le_card (σ : Fin n → Equiv.Perm (Fin m)) (i : Fin n) (S : Finset (Fin m)) :
    worth σ i S ≤ S.card * m := by
  unfold worth
  calc ∑ g ∈ S, val σ i g ≤ ∑ _g ∈ S, m := Finset.sum_le_sum (fun g _ => val_le σ i g)
    _ = S.card * m := by simp

theorem card_bundle_le (σ : Fin n → Equiv.Perm (Fin m)) (w : Fin m → Fin n) (a : Fin n) :
    (bundle σ w a).card ≤ (turns w a).card := Finset.card_image_le

/-- **Proposition 4.1 (case `m ≤ n`).** If no agent picks twice, the word is universal for every
comparison graph. -/
theorem universal_of_nodup (G : SimpleGraph (Fin n)) (w : List (Fin n)) (hw : w.Nodup) :
    Universal G w := by
  intro σ i j _ g hg
  have hcard : (bundle σ (turnFn w) j).card ≤ 1 := by
    refine (card_bundle_le σ _ j).trans ?_
    rw [Finset.card_le_one]
    intro s hs t ht
    rw [mem_turns] at hs ht
    exact (List.Nodup.get_inj_iff hw).mp (by simp only [turnFn] at hs ht; rw [hs, ht])
  have hempty : bundle σ (turnFn w) j \ {g} = ∅ := by
    rw [Finset.sdiff_eq_empty_iff_subset]
    intro x hx
    rw [Finset.mem_singleton]
    exact Finset.card_le_one.mp hcard x hx g hg
  rw [hempty]
  simp [worth]

/-- An agent owning turns `p ≠ q` values her bundle at least at `(m - p) + (m - q)`. -/
theorem worth_own_ge (σ : Fin n → Equiv.Perm (Fin m)) (w : Fin m → Fin n) (a : Fin n)
    {p q : Fin m} (hpq : p ≠ q) (hp : w p = a) (hq : w q = a) :
    (m - (p : ℕ)) + (m - (q : ℕ)) ≤ worth σ a (bundle σ w a) := by
  have hsub : ({taken σ w p, taken σ w q} : Finset (Fin m)) ⊆ bundle σ w a := by
    intro x hx
    rw [bundle_eq_image]
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_image_of_mem _ (mem_turns.mpr hp)
    · rw [Finset.mem_singleton.mp hx]; exact Finset.mem_image_of_mem _ (mem_turns.mpr hq)
  have hne : taken σ w p ≠ taken σ w q := fun h => hpq (taken_injective σ w h)
  have h1 := chrono_floor σ w p
  have h2 := chrono_floor σ w q
  rw [hp] at h1; rw [hq] at h2
  calc (m - (p : ℕ)) + (m - (q : ℕ)) ≤ val σ a (taken σ w p) + val σ a (taken σ w q) := by omega
    _ = worth σ a {taken σ w p, taken σ w q} := by
        rw [worth, Finset.sum_pair hne]
    _ ≤ worth σ a (bundle σ w a) := Finset.sum_le_sum_of_subset hsub


/-- An agent owning turn `p` values her bundle at least at `m - p`. -/
theorem worth_own_ge_one (σ : Fin n → Equiv.Perm (Fin m)) (w : Fin m → Fin n) (a : Fin n)
    {p : Fin m} (hp : w p = a) : m - (p : ℕ) ≤ worth σ a (bundle σ w a) := by
  have hmem : taken σ w p ∈ bundle σ w a := by
    rw [bundle_eq_image]; exact Finset.mem_image_of_mem _ (mem_turns.mpr hp)
  have h1 := chrono_floor σ w p
  rw [hp] at h1
  exact h1.trans (Finset.single_le_sum (f := val σ a) (fun _ _ => Nat.zero_le _) hmem)

/-- If nobody picks more than twice and everybody values her own bundle at least at `m`,
the word is universal for every graph. -/
theorem universal_of_floor (G : SimpleGraph (Fin n)) (w : List (Fin n))
    (hcard : ∀ j, (turns (turnFn w) j).card ≤ 2)
    (hfloor : ∀ σ i, w.length ≤ worth σ i (bundle σ (turnFn w) i)) : Universal G w := by
  intro σ i j _ g hg
  have h1 : (bundle σ (turnFn w) j \ {g}).card ≤ 1 := by
    rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hg]
    have := (card_bundle_le σ (turnFn w) j).trans (hcard j)
    omega
  calc worth σ i (bundle σ (turnFn w) j \ {g}) ≤ (bundle σ (turnFn w) j \ {g}).card * w.length :=
        worth_le_card σ i _
    _ ≤ 1 * w.length := Nat.mul_le_mul_right _ h1
    _ = w.length := one_mul _
    _ ≤ _ := hfloor σ i

theorem card_turns_le_two {w : Fin m → Fin n} {j : Fin n} (p q : Fin m)
    (h : ∀ t, w t = j → t = p ∨ t = q) : (turns w j).card ≤ 2 := by
  have hsub : turns w j ⊆ {p, q} := by
    intro t ht
    rcases h t (mem_turns.mp ht) with rfl | rfl <;> simp
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

theorem turnFn_snake (n : ℕ) (t : Fin (snake n).length) :
    ((turnFn (snake n) t : Fin n) : ℕ) = if (t : ℕ) < n then (t : ℕ) else 2 * n - 1 - t := by
  show (((snake n)[(t : ℕ)]'t.isLt : Fin n) : ℕ) = _
  simp only [snake, List.getElem_ofFn]

theorem turnFn_snake' (n : ℕ) (hn : 0 < n) (t : Fin (snake' n hn).length) :
    ((turnFn (snake' n hn) t : Fin n) : ℕ) =
      if (t : ℕ) = 0 then n - 1 else if (t : ℕ) ≤ n - 1 then (t : ℕ) - 1 else 2 * n - 2 - t := by
  show (((snake' n hn)[(t : ℕ)]'t.isLt : Fin n) : ℕ) = _
  simp only [snake', List.getElem_ofFn]

theorem turnFn_snake_mk (n k : ℕ) (hk : k < (snake n).length) :
    ((turnFn (snake n) ⟨k, hk⟩ : Fin n) : ℕ) = if k < n then k else 2 * n - 1 - k :=
  turnFn_snake n ⟨k, hk⟩

theorem turnFn_snake'_mk (n : ℕ) (hn : 0 < n) (k : ℕ) (hk : k < (snake' n hn).length) :
    ((turnFn (snake' n hn) ⟨k, hk⟩ : Fin n) : ℕ) =
      if k = 0 then n - 1 else if k ≤ n - 1 then k - 1 else 2 * n - 2 - k :=
  turnFn_snake' n hn ⟨k, hk⟩

/-- **Proposition 4.2 (first snake).** -/
theorem snake_universal (n : ℕ) : Universal ⊤ (snake n) := by
  have hl : (snake n).length = 2 * n := by simp [snake]
  apply universal_of_floor
  · intro j
    refine card_turns_le_two ⟨j, by omega⟩ ⟨2 * n - 1 - j, by omega⟩ (fun t ht => ?_)
    have hv := turnFn_snake n t
    rw [ht] at hv
    have ht2 := t.isLt
    split_ifs at hv with h
    · left; exact Fin.ext (by simp; omega)
    · right; exact Fin.ext (by simp; omega)
  · intro σ i
    have hi := i.isLt
    have hp : turnFn (snake n) ⟨i, by omega⟩ = i := by
      apply Fin.ext; rw [turnFn_snake_mk, if_pos hi]
    have hq : turnFn (snake n) ⟨2 * n - 1 - i, by omega⟩ = i := by
      apply Fin.ext; rw [turnFn_snake_mk]; split_ifs <;> omega
    have hne : (⟨i, by omega⟩ : Fin (snake n).length) ≠ ⟨2 * n - 1 - i, by omega⟩ := by
      intro h; simp [Fin.ext_iff] at h; omega
    have := worth_own_ge σ _ i hne hp hq
    simp only at this
    omega

/-- **Proposition 4.2 (second snake).** -/
theorem snake'_universal (n : ℕ) (hn : 0 < n) : Universal ⊤ (snake' n hn) := by
  have hl : (snake' n hn).length = 2 * n - 1 := by simp [snake']
  apply universal_of_floor
  · intro j
    have hj := j.isLt
    by_cases hjn : (j : ℕ) = n - 1
    · refine card_turns_le_two ⟨0, by omega⟩ ⟨0, by omega⟩ (fun t ht => ?_)
      have hv := turnFn_snake' n hn t
      rw [ht] at hv
      have ht2 := t.isLt
      left; apply Fin.ext; simp only
      split_ifs at hv <;> omega
    · refine card_turns_le_two ⟨j + 1, by omega⟩ ⟨2 * n - 2 - j, by omega⟩ (fun t ht => ?_)
      have hv := turnFn_snake' n hn t
      rw [ht] at hv
      have ht2 := t.isLt
      split_ifs at hv with h1 h2
      · omega
      · left; exact Fin.ext (by simp; omega)
      · right; exact Fin.ext (by simp; omega)
  · intro σ i
    have hi := i.isLt
    by_cases hin : (i : ℕ) = n - 1
    · have hp : turnFn (snake' n hn) ⟨0, by omega⟩ = i := by
        apply Fin.ext; rw [turnFn_snake'_mk]; split_ifs <;> first | contradiction | omega
      have := worth_own_ge_one σ _ i hp
      simp only at this
      omega
    · have hp : turnFn (snake' n hn) ⟨i + 1, by omega⟩ = i := by
        apply Fin.ext; rw [turnFn_snake'_mk]; split_ifs <;> first | contradiction | omega
      have hq : turnFn (snake' n hn) ⟨2 * n - 2 - i, by omega⟩ = i := by
        apply Fin.ext; rw [turnFn_snake'_mk]; split_ifs <;> first | contradiction | omega
      have hne : (⟨i + 1, by omega⟩ : Fin (snake' n hn).length) ≠ ⟨2 * n - 2 - i, by omega⟩ := by
        intro h; simp [Fin.ext_iff] at h; omega
      have := worth_own_ge σ _ i hne hp hq
      simp only at this
      omega

/-- **Example 2.6.** The word `1 2 3 2 3` (agents `0 1 2`) is not universal on the path `1 - 2 - 3`:
agents `1, 2` rank goods by index, agent `3` swaps the top two; agent `3` then envies agent `2`
even after removing a good. -/
theorem example_2_6 : ¬ Universal (SimpleGraph.pathGraph 3) ([0, 1, 2, 1, 2] : List (Fin 3)) := by
  intro h
  have hadj : (SimpleGraph.pathGraph 3).Adj 2 1 := by simp [SimpleGraph.pathGraph_adj]
  have := h (fun a => if a = 2 then Equiv.swap 3 4 else 1) 2 1 hadj
  unfold EFXArc at this
  revert this
  decide

/-- Identical chronological rankings refute universality as soon as some agent `i` values the bundle
of `j` without one of its goods more than her own. -/
theorem not_universal_of_chrono (w : List (Fin n)) {i j : Fin n} (hij : i ≠ j) {d : Fin w.length}
    (hd : turnFn w d = j)
    (h : ∑ t ∈ turns (turnFn w) i, (w.length - (t : ℕ)) <
      ∑ t ∈ (turns (turnFn w) j).erase d, (w.length - (t : ℕ))) : ¬ Universal ⊤ w := by
  intro hu
  have := hu (chronoProfile n w.length) i j hij d (by rw [bundle_chrono]; exact mem_turns.mpr hd)
  rw [bundle_chrono, bundle_chrono, worth, worth, Finset.sdiff_singleton_eq_erase] at this
  simp only [val_chrono] at this
  omega


theorem turnFn_roundRobin (n m : ℕ) (hn : 0 < n) (t : Fin (roundRobin n m hn).length) :
    ((turnFn (roundRobin n m hn) t : Fin n) : ℕ) = (t : ℕ) % n := by
  show (((roundRobin n m hn)[(t : ℕ)]'t.isLt : Fin n) : ℕ) = _
  simp only [roundRobin, List.getElem_ofFn]

/-- **Proposition 7.3 (round robin).** For `n ≥ 2`, the prefix of length `m` of `(1 2 … n)^∞` is
universal for `K_n` iff `m ≤ n` or `(n, m) = (2, 4)`. -/
theorem roundRobin_universal_iff (n m : ℕ) (hn : 2 ≤ n) :
    Universal ⊤ (roundRobin n m (by omega)) ↔ m ≤ n ∨ (n = 2 ∧ m = 4) := by
  have hn0 : 0 < n := by omega
  constructor
  · intro hu
    by_contra hc
    push Not at hc
    obtain ⟨hnm, h24⟩ := hc
    set w := roundRobin n m hn0 with hw
    have hL : w.length = m := by simp [hw, roundRobin]
    have hmem : ∀ (a : Fin n) (t : Fin w.length), t ∈ turns (turnFn w) a ↔ (t : ℕ) % n = a := by
      intro a t
      rw [mem_turns, Fin.ext_iff, turnFn_roundRobin]
    set i : Fin n := ⟨n - 1, by omega⟩
    set j : Fin n := ⟨0, hn0⟩
    have hiv : (i : ℕ) = n - 1 := rfl
    have hjv : (j : ℕ) = 0 := rfl
    have hij : i ≠ j := by
      intro h; have := congrArg Fin.val h; omega
    set P := turns (turnFn w) i
    set Q := turns (turnFn w) j
    have hPge : ∀ t ∈ P, n - 1 ≤ (t : ℕ) := by
      intro t ht
      have := (hmem i t).mp ht
      have := Nat.mod_le (t : ℕ) n
      omega
    set φ : Fin w.length → Fin w.length := fun t => ⟨t - (n - 1), by omega⟩
    have hφQ : ∀ t ∈ P, φ t ∈ Q := by
      intro t ht
      rw [hmem]
      have h1 := (hmem i t).mp ht
      rw [hiv] at h1; rw [hjv]
      exact Nat.sub_mod_eq_zero_of_mod_eq (by rw [h1, Nat.mod_eq_of_lt (by omega)])
    have hφinj : Set.InjOn φ P := by
      intro t ht t' ht' h
      have := hPge t ht
      have := hPge t' ht'
      simp only [φ, Fin.mk.injEq] at h
      exact Fin.ext (by omega)
    have hsumφ : ∑ t ∈ P.image φ, (w.length - (t : ℕ)) =
        ∑ t ∈ P, (w.length - (t : ℕ)) + P.card * (n - 1) := by
      rw [Finset.sum_image hφinj, ← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro t ht
      have := hPge t ht
      have := t.isLt
      simp only [φ]; omega
    have hsubQ : P.image φ ⊆ Q := by
      intro x hx
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
      exact hφQ t ht
    have hpn : (⟨n - 1, by omega⟩ : Fin w.length) ∈ P := by
      rw [hmem, hiv]; exact Nat.mod_eq_of_lt (by omega)
    have hcard1 : 1 ≤ P.card := Finset.card_pos.mpr ⟨_, hpn⟩
    by_cases hr : m % n = 0
    · -- `m = n k` with `k ≥ 2`: remove the good taken at turn `m - n`
      set k := m / n with hk
      have hmk : m = n * k := by
        have := Nat.div_add_mod m n; rw [hr, ← hk] at this; omega
      have hk2 : 2 ≤ k := by
        by_contra h'
        have : k ≤ 1 := by omega
        have : n * k ≤ n * 1 := Nat.mul_le_mul_left _ this
        omega
      have hcard : k ≤ P.card := by
        let f : Fin k → Fin w.length := fun q => ⟨n * q + (n - 1), by
          have h1 : n * ((q : ℕ) + 1) ≤ n * k := Nat.mul_le_mul_left _ q.isLt
          rw [Nat.mul_succ] at h1; omega⟩
        have hf : Function.Injective f := by
          intro q q' h
          simp only [f, Fin.mk.injEq] at h
          exact Fin.ext (Nat.eq_of_mul_eq_mul_left hn0 (by omega))
        have hsub : Finset.univ.image f ⊆ P := by
          intro x hx
          obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hx
          rw [hmem, hiv]
          simp only [f]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have := Finset.card_le_card hsub
        rwa [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin] at this
      have hnk : n * k = n * (k - 1) + n := by
        rw [← Nat.mul_succ]; congr 1; omega
      set d : Fin w.length := ⟨m - n, by omega⟩
      have hpm : (⟨m - 1, by omega⟩ : Fin w.length) ∈ P := by
        rw [hmem, hiv]
        simp only
        rw [show m - 1 = n * (k - 1) + (n - 1) by omega, Nat.mul_add_mod,
          Nat.mod_eq_of_lt (by omega)]
      have hdim : d ∈ P.image φ :=
        Finset.mem_image.mpr ⟨_, hpm, Fin.ext (by simp only [φ, d]; omega)⟩
      have hdQ : d ∈ Q := hsubQ hdim
      have hle : ∑ t ∈ (P.image φ).erase d, (w.length - (t : ℕ)) ≤
          ∑ t ∈ Q.erase d, (w.length - (t : ℕ)) :=
        Finset.sum_le_sum_of_subset (Finset.erase_subset_erase _ hsubQ)
      have hadd := Finset.sum_erase_add _ (fun t : Fin w.length => w.length - (t : ℕ)) hdim
      have hdv : w.length - ((d : Fin w.length) : ℕ) = n := by simp only [d]; omega
      rw [hdv, hsumφ] at hadd
      have hbig : n < P.card * (n - 1) := by
        rcases Nat.lt_or_ge n 3 with h3 | h3
        · have hn2 : n = 2 := by omega
          have hk3 : 3 ≤ k := by
            by_contra h'
            have : k = 2 := by omega
            exact h24 hn2 (by rw [hmk, hn2, this])
          rw [show n - 1 = 1 by omega]; omega
        · have : 2 * (n - 1) ≤ P.card * (n - 1) := Nat.mul_le_mul_right _ (by omega)
          omega
      apply not_universal_of_chrono w hij (d := d) ?_ ?_ hu
      · exact Fin.ext (by rw [turnFn_roundRobin]; exact (hmem j d).mp hdQ)
      · show ∑ t ∈ P, (w.length - (t : ℕ)) < ∑ t ∈ Q.erase d, (w.length - (t : ℕ))
        omega
    · -- `n ∤ m`: remove the good taken at turn `n ⌊m/n⌋`, which no shifted turn of `i` hits
      set k := m / n with hk
      have h1 := Nat.div_add_mod m n
      have h2 := Nat.lt_mul_div_succ m hn0
      rw [← hk] at h1 h2
      rw [Nat.mul_succ] at h2
      have hrpos : 0 < m % n := Nat.pos_of_ne_zero hr
      set d : Fin w.length := ⟨n * k, by omega⟩
      have hdQ : d ∈ Q := by rw [hmem, hjv]; exact Nat.mul_mod_right n k
      have hdnot : d ∉ P.image φ := by
        intro hx
        obtain ⟨t, ht, htd⟩ := Finset.mem_image.mp hx
        have := hPge t ht
        have := t.isLt
        simp only [φ, d, Fin.ext_iff] at htd
        omega
      have hsub2 : P.image φ ⊆ Q.erase d := by
        intro x hx
        exact Finset.mem_erase.mpr ⟨fun h => hdnot (h ▸ hx), hsubQ hx⟩
      have hle := Finset.sum_le_sum_of_subset (f := fun t : Fin w.length => w.length - (t : ℕ)) hsub2
      have : 1 ≤ P.card * (n - 1) := Nat.one_le_iff_ne_zero.mpr (by
        have : 0 < P.card * (n - 1) := Nat.mul_pos hcard1 (by omega)
        omega)
      apply not_universal_of_chrono w hij (d := d) ?_ ?_ hu
      · exact Fin.ext (by rw [turnFn_roundRobin]; exact (hmem j d).mp hdQ)
      · show ∑ t ∈ P, (w.length - (t : ℕ)) < ∑ t ∈ Q.erase d, (w.length - (t : ℕ))
        omega
  · rintro (h | ⟨rfl, rfl⟩)
    · apply universal_of_nodup
      rw [roundRobin, List.nodup_ofFn]
      intro s t hst
      simp only [Fin.mk.injEq] at hst
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hst
      exact Fin.ext hst
    · rw [universal_two_iff_good]
      decide +revert

/-! ### Extras: counts, chronological floor sums, Proposition 4.1 (second case) -/

theorem card_turns_eq_count (w : List (Fin n)) (a : Fin n) :
    (turns (turnFn w) a).card = w.count a := by
  induction w with
  | nil => simp [turns]
  | cons x w ih =>
    rw [List.count_cons, ← ih]
    simp only [turns, Finset.card_filter]
    refine (Fin.sum_univ_succ (n := w.length) (fun t : Fin (w.length + 1) =>
      if turnFn (x :: w) t = a then 1 else 0)).trans ?_
    simp only [turnFn, List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero,
      Fin.val_succ, List.getElem_cons_succ, beq_iff_eq]
    rw [add_comm]
    congr 1

theorem worth_bundle (σ : Fin n → Equiv.Perm (Fin m)) (w : Fin m → Fin n) (i a : Fin n) :
    worth σ i (bundle σ w a) = ∑ t ∈ turns w a, val σ i (taken σ w t) := by
  rw [bundle_eq_image, worth, Finset.sum_image (fun x _ y _ h => taken_injective σ w h)]

theorem chrono_le_worth (σ : Fin n → Equiv.Perm (Fin m)) (w : Fin m → Fin n) (i : Fin n) :
    chrono w i ≤ worth σ i (bundle σ w i) := by
  rw [worth_bundle, chrono]
  apply Finset.sum_le_sum
  intro t ht
  have := chrono_floor σ w t
  rwa [mem_turns.mp ht] at this

/-- **Proposition 4.1 (case `m > n`).** -/
theorem universal_of_indep (G : SimpleGraph (Fin n)) (I : Finset (Fin n))
    (hI : G.IsIndepSet (I : Set (Fin n))) (w : List (Fin n))
    (h1 : ∀ a ∉ I, w.count a = 1) (h2 : ∀ a ∈ I, w.count a = 2)
    (horder : ∀ s t : Fin w.length, w.get s ∉ I → w.get t ∈ I → s < t) : Universal G w := by
  intro σ i j hadj g hg
  have hcj := card_bundle_le σ (turnFn w) j
  rw [card_turns_eq_count] at hcj
  by_cases hj : j ∈ I
  · have hi : i ∉ I := fun hi => hI hi hj hadj.ne hadj
    -- `i` picks once, at a turn `p` before both turns of `j`
    have hci := card_turns_eq_count w i
    rw [h1 i hi] at hci
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hci
    have hpi : turnFn w p = i := mem_turns.mp (hp ▸ Finset.mem_singleton_self p)
    have hown : val σ i (taken σ (turnFn w) p) ≤ worth σ i (bundle σ (turnFn w) i) := by
      rw [worth_bundle, hp, Finset.sum_singleton]
    have hlt : ∀ x ∈ bundle σ (turnFn w) j, val σ i x < val σ i (taken σ (turnFn w) p) := by
      intro x hx
      rw [bundle_eq_image] at hx
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
      have hqj := mem_turns.mp hq
      have hpq : p < q := horder p q (by rw [← hpi] at hi; exact hi)
        (by show turnFn w q ∈ I; rw [hqj]; exact hj)
      have := val_taken_lt σ (turnFn w) hpq
      rwa [hpi] at this
    have hc1 : (bundle σ (turnFn w) j \ {g}).card ≤ 1 := by
      rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hg, h2 j hj] at *
      omega
    rcases (bundle σ (turnFn w) j \ {g}).eq_empty_or_nonempty with he | ⟨x, hx⟩
    · rw [he]; simp [worth]
    · have hsub : bundle σ (turnFn w) j \ {g} ⊆ {x} := by
        intro y hy
        rw [Finset.mem_singleton]
        exact Finset.card_le_one.mp hc1 y hy x hx
      calc worth σ i (bundle σ (turnFn w) j \ {g}) ≤ worth σ i {x} :=
            Finset.sum_le_sum_of_subset hsub
        _ = val σ i x := by rw [worth, Finset.sum_singleton]
        _ ≤ worth σ i (bundle σ (turnFn w) i) :=
            ((hlt x (Finset.mem_sdiff.mp hx).1).le).trans hown
  · have hcj1 : (bundle σ (turnFn w) j).card ≤ 1 := by rw [h1 j hj] at hcj; exact hcj
    have hempty : bundle σ (turnFn w) j \ {g} = ∅ := by
      rw [Finset.sdiff_eq_empty_iff_subset]
      intro x hx
      rw [Finset.mem_singleton]
      exact Finset.card_le_one.mp hcj1 x hx g hg
    rw [hempty]; simp [worth]

/-! ### Lemma 2.1 (realizability) -/

theorem rem_adm (σ : Fin n → Equiv.Perm (Fin m)) (w : Fin m → Fin n)
    (hadm : ∀ p g : Fin m, p < g → val σ (w p) g < val σ (w p) p) :
    ∀ k, k ≤ m → rem σ w k = univ.filter fun g : Fin m => k ≤ (g : ℕ)
  | 0, _ => by simp [rem]
  | k + 1, hk => by
    have hk' : k < m := hk
    rw [rem_succ_of_lt _ w hk', rem_adm σ w hadm k hk'.le]
    have ht : taken σ w ⟨k, hk'⟩ = ⟨k, hk'⟩ := by
      unfold taken
      rw [rem_adm σ w hadm k hk'.le]
      apply best_eq_of_max
      · simp
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        rcases Nat.lt_or_ge k y with h | h
        · exact (hadm ⟨k, hk'⟩ y h).le
        · rw [show y = ⟨k, hk'⟩ from Fin.ext (by show (y : ℕ) = k; omega)]
    rw [ht]
    ext g
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      have : (g : ℕ) ≠ k := fun h => h2 (Fin.ext h)
      omega
    · intro h
      exact ⟨by omega, fun h' => by rw [h'] at h; simp at h⟩

/-- **Lemma 2.1 (Realizability).** Goods are taken in index order iff every agent's ranking is
admissible. -/
theorem realizability (σ : Fin n → Equiv.Perm (Fin m)) (w : Fin m → Fin n) :
    (∀ t, taken σ w t = t) ↔ ∀ a (p g : Fin m), w p = a → p < g → val σ a g < val σ a p := by
  constructor
  · intro h a p g hp hpg
    have := val_taken_lt σ w hpg
    rwa [h, h, hp] at this
  · intro h t
    have hadm : ∀ p g : Fin m, p < g → val σ (w p) g < val σ (w p) p :=
      fun p g hpg => h _ p g rfl hpg
    unfold taken
    rw [rem_adm σ w hadm t t.isLt.le]
    apply best_eq_of_max
    · simp
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      rcases Nat.lt_or_ge t y with h' | h'
      · exact (hadm t y h').le
      · rw [show y = t from Fin.ext (by omega)]

/-! ### Theorem 3.2: infinite words and envy-freeness at block ends -/

theorem take_ofFn_nat (f : ℕ → Fin 2) (k m : ℕ) (hk : k ≤ m) :
    (List.ofFn fun t : Fin m => f t).take k = List.ofFn fun t : Fin k => f t := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2; simp

theorem fair_infinite (f : ℕ → Fin 2) :
    (∀ m, Universal ⊤ (List.ofFn fun t : Fin m => f t)) ↔
      ∀ k, [f (4 * k), f (4 * k + 1), f (4 * k + 2), f (4 * k + 3)] = [0, 1, 1, 0] ∨
        [f (4 * k), f (4 * k + 1), f (4 * k + 2), f (4 * k + 3)] = [1, 0, 0, 1] := by
  have key : (∀ m, Universal ⊤ (List.ofFn fun t : Fin m => f t)) ↔
      ∀ t, f t = pat (f (4 * (t / 4))) (t % 4) := by
    constructor
    · intro h t
      have hp := (fair_iff_pat (List.ofFn fun s : Fin (t + 1) => f s)).mp (fun k hk => by
        simp only [List.length_ofFn] at hk
        rw [take_ofFn_nat f k (t + 1) hk]; exact h k)
      exact (pat_ofFn_iff _).mp hp ⟨t, by omega⟩
    · intro h m
      have hp := (fair_iff_pat (List.ofFn fun s : Fin m => f s)).mpr
        ((pat_ofFn_iff _).mpr (fun s => h s))
      have := hp m (by simp)
      rwa [List.take_of_length_le (by simp)] at this
  rw [key]
  constructor
  · intro h k
    have h1 := h (4 * k + 1); have h2 := h (4 * k + 2); have h3 := h (4 * k + 3)
    rw [show (4 * k + 1) / 4 = k by omega, show (4 * k + 1) % 4 = 1 by omega] at h1
    rw [show (4 * k + 2) / 4 = k by omega, show (4 * k + 2) % 4 = 2 by omega] at h2
    rw [show (4 * k + 3) / 4 = k by omega, show (4 * k + 3) % 4 = 3 by omega] at h3
    rw [h1, h2, h3]
    generalize f (4 * k) = c
    revert c; unfold pat; decide
  · intro h t
    have hb := h (t / 4)
    have ht : t = 4 * (t / 4) + t % 4 := by omega
    have hr : t % 4 < 4 := Nat.mod_lt _ (by norm_num)
    generalize hq : t / 4 = q at hb ht
    generalize hr' : t % 4 = r at ht hr
    subst ht
    interval_cases r <;> try simp only [Nat.add_zero]
    all_goals rcases hb with hb | hb <;> simp only [List.cons.injEq] at hb <;>
      obtain ⟨h0, h1, h2, h3, -⟩ := hb <;> simp [pat, h0, h1, h2, h3]

theorem neutral_flatten (bs : List (List (Fin 2))) (hbs : ∀ b ∈ bs, IsBlock b) :
    Neutral bs.flatten := by
  induction bs with
  | nil => exact ⟨rfl, rfl⟩
  | cons b bs ih =>
    rw [List.flatten_cons]
    exact neutral_append (block_neutral (hbs b List.mem_cons_self))
      (ih fun b' hb' => hbs b' (List.mem_cons_of_mem _ hb'))

theorem worth_univ (σ : Fin n → Equiv.Perm (Fin m)) (i : Fin n) :
    worth σ i univ = ∑ t : Fin m, (m - (t : ℕ)) := by
  rw [worth]
  apply sum_eq_of_bij _ (val_injective σ i)
  intro t; simp only [val]; have := (σ i t).isLt; omega

theorem two_cover {i j : Fin 2} (hij : i ≠ j) (c : Fin 2) : c = i ∨ c = j := by
  revert i j c; decide

theorem worth_add_two (σ : Fin 2 → Equiv.Perm (Fin m)) (w : Fin m → Fin 2) {i j : Fin 2}
    (hij : i ≠ j) (x : Fin 2) :
    worth σ x (bundle σ w i) + worth σ x (bundle σ w j) = ∑ t : Fin m, (m - (t : ℕ)) := by
  rw [← worth_univ σ x, worth, worth, worth, ← Finset.sum_union]
  · congr 1
    ext g
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, bundle_eq_image, Finset.mem_image]
    obtain ⟨t, rfl⟩ := (taken_bijective σ w).2 g
    rcases two_cover hij (w t) with h | h
    · exact Or.inl ⟨t, mem_turns.mpr h, rfl⟩
    · exact Or.inr ⟨t, mem_turns.mpr h, rfl⟩
  · rw [Finset.disjoint_left]
    intro g hg1 hg2
    rw [bundle_eq_image] at hg1 hg2
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hg1
    obtain ⟨t, ht, hst⟩ := Finset.mem_image.mp hg2
    have := taken_injective σ w hst
    subst this
    exact hij ((mem_turns.mp hs).symm.trans (mem_turns.mp ht))

theorem chrono_add_two (w : Fin m → Fin 2) {i j : Fin 2} (hij : i ≠ j) :
    chrono w i + chrono w j = ∑ t : Fin m, (m - (t : ℕ)) := by
  have := worth_add_two (chronoProfile 2 m) w hij 0
  rw [bundle_chrono, bundle_chrono] at this
  rw [← this, worth, worth, chrono, chrono]
  congr 1 <;> exact Finset.sum_congr rfl (fun t _ => (val_chrono 0 t).symm)

/-- **Theorem 3.2 (block ends).** After complete blocks the allocation is envy-free. -/
theorem envy_free_block_ends (bs : List (List (Fin 2))) (hbs : ∀ b ∈ bs, IsBlock b)
    (σ : Fin 2 → Equiv.Perm (Fin bs.flatten.length)) (i j : Fin 2) (hij : i ≠ j) :
    worth σ i (bundle σ (turnFn bs.flatten) j) ≤ worth σ i (bundle σ (turnFn bs.flatten) i) := by
  have hN := neutral_flatten bs hbs
  have heq : chrono (turnFn bs.flatten) i = chrono (turnFn bs.flatten) j := by
    rw [chrono_eq_Fw, chrono_eq_Fw]
    rcases two_cover (show (0 : Fin 2) ≠ 1 by decide) i with rfl | rfl <;>
      rcases two_cover (show (0 : Fin 2) ≠ 1 by decide) j with rfl | rfl
    · rfl
    · exact hN.2
    · exact hN.2.symm
    · rfl
  have h1 := worth_add_two σ (turnFn bs.flatten) hij i
  have h2 := chrono_add_two (turnFn bs.flatten) hij
  have h3 := chrono_le_worth σ (turnFn bs.flatten) i
  omega

/-! ### `{0, …, n + α(G)} ∪ {2n - 1, 2n} ⊆ σ(G)` -/

theorem universal_mono {G : SimpleGraph (Fin n)} {w : List (Fin n)} (h : Universal ⊤ w) :
    Universal G w := fun σ i j hij => h σ i j hij.ne

theorem mem_spectrum_of_indep (G : SimpleGraph (Fin n)) (I : Finset (Fin n))
    (hI : G.IsIndepSet (I : Set (Fin n))) :
    n + I.card ∈ spectrum G := by
  classical
  set O := univ.filter fun a : Fin n => a ∉ I
  let w : List (Fin n) := O.toList ++ (I.toList ++ I.toList)
  have hO : O.card = n - I.card := by
    have : O = Iᶜ := by ext; simp [O]
    rw [this, Finset.card_compl, Fintype.card_fin]
  have hIn : I.card ≤ n := by
    have := Finset.card_le_univ I; simpa using this
  refine ⟨w, ?_, ?_⟩
  · simp only [w, List.length_append, Finset.length_toList, hO]; omega
  · apply universal_of_indep G I hI w
    · intro a ha
      have haO : a ∈ O := by simp [O, ha]
      simp only [w, List.count_append]
      rw [List.count_eq_one_of_mem (Finset.nodup_toList O) (Finset.mem_toList.mpr haO),
        List.count_eq_zero_of_not_mem (by simpa using ha)]
    · intro a ha
      have haO : a ∉ O := by simp [O, ha]
      simp only [w, List.count_append]
      rw [List.count_eq_zero_of_not_mem (by simpa using haO),
        List.count_eq_one_of_mem (Finset.nodup_toList I) (Finset.mem_toList.mpr ha)]
    · intro s t hs ht
      have hlen : O.toList.length = O.card := Finset.length_toList O
      have hs' : (s : ℕ) < O.toList.length := by
        by_contra hc
        apply hs
        show w[(s : ℕ)] ∈ I
        rw [List.getElem_append_right (by omega)]
        exact (List.mem_append.mp (List.getElem_mem _)).elim Finset.mem_toList.mp
          Finset.mem_toList.mp
      have ht' : O.toList.length ≤ (t : ℕ) := by
        by_contra hc
        have : w[(t : ℕ)] ∈ O := by
          rw [List.getElem_append_left (by omega)]
          exact Finset.mem_toList.mp (List.getElem_mem _)
        simp only [O, Finset.mem_filter] at this
        exact this.2 ht
      exact Fin.lt_def.mpr (by omega)

theorem spectrum_lower (G : SimpleGraph (Fin n)) (hn : 1 ≤ n) :
    {m | m ≤ n + G.indepNum} ∪ {2 * n - 1, 2 * n} ⊆ spectrum G := by
  intro m hm
  rcases hm with hm | hm
  · change m ≤ n + G.indepNum at hm
    rcases Nat.lt_or_ge n m with hnm | hnm
    · obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
      obtain ⟨I, hIS, hIc⟩ := Finset.exists_subset_card_eq (s := S) (n := m - n)
        (by rw [hS.card_eq]; omega)
      have hI : G.IsIndepSet (I : Set (Fin n)) := hS.isIndepSet.mono (by exact_mod_cast hIS)
      have := mem_spectrum_of_indep G I hI
      rwa [hIc, show n + (m - n) = m by omega] at this
    · refine ⟨List.ofFn fun t : Fin m => (⟨t, by omega⟩ : Fin n), by simp, ?_⟩
      apply universal_of_nodup
      rw [List.nodup_ofFn]
      intro s t h
      simp only [Fin.mk.injEq] at h
      exact Fin.ext h
  · rcases hm with rfl | hm
    · exact ⟨snake' n (by omega), by simp [snake'], universal_mono (snake'_universal n _)⟩
    · rw [Set.mem_singleton_iff] at hm; subst hm
      exact ⟨snake n, by simp [snake], universal_mono (snake_universal n)⟩

/-! ### Theorem 3.1 in the paper's notation -/

theorem F_eq_chrono (w : List (Fin n)) (a : Fin n) : F w a = chrono (turnFn w) a := rfl

theorem turnsOf_eq (w : List (Fin n)) (a : Fin n) : turnsOf w a = turns (turnFn w) a := rfl

theorem lastTurns_zero (w : List (Fin n)) (j : Fin n) : lastTurns w 0 j = ∅ := by
  simp [lastTurns]

theorem lastTurns_one (w : List (Fin n)) (j : Fin n) (hX : (turnsOf w j).Nonempty) :
    lastTurns w 1 j = {(turnsOf w j).max' hX} := by
  ext t
  simp only [lastTurns, Finset.mem_filter, Finset.mem_singleton, Nat.lt_one_iff,
    Finset.card_eq_zero, Finset.filter_eq_empty_iff, not_lt]
  constructor
  · rintro ⟨ht, hmax⟩
    exact le_antisymm ((turnsOf w j).le_max' t ht) (hmax ((turnsOf w j).max'_mem hX))
  · rintro rfl
    exact ⟨(turnsOf w j).max'_mem hX, fun s hs => (turnsOf w j).le_max' s hs⟩

theorem efhx_zero (w : List (Fin n)) (σ : Fin n → Equiv.Perm (Fin w.length)) (i j : Fin n) :
    efhxDefect w σ 0 i j =
      (worth σ i (bundle σ (turnFn w) j) : ℤ) - worth σ i (bundle σ (turnFn w) i) := by
  unfold efhxDefect
  simp only [Nat.zero_min, Nat.sub_zero, Finset.powersetCard_self, Finset.sup'_singleton]

theorem efhx_one_le (w : List (Fin n)) (σ : Fin n → Equiv.Perm (Fin w.length)) (i j : Fin n)
    (B : ℤ) (hB : ∀ g ∈ bundle σ (turnFn w) j,
      (worth σ i (bundle σ (turnFn w) j \ {g}) : ℤ) - worth σ i (bundle σ (turnFn w) i) ≤ B)
    (hne : (bundle σ (turnFn w) j).Nonempty) :
    efhxDefect w σ 1 i j ≤ B := by
  unfold efhxDefect
  have h1 : min 1 (bundle σ (turnFn w) j).card = 1 := by
    have := hne.card_pos; omega
  rw [sub_le_iff_le_add]
  apply Finset.sup'_le
  intro S hS
  rw [Finset.mem_powersetCard, h1] at hS
  obtain ⟨hSX, hSc⟩ := hS
  have hc : (bundle σ (turnFn w) j \ S).card = 1 := by
    rw [Finset.card_sdiff_of_subset hSX]; have := hne.card_pos; omega
  obtain ⟨g, hg⟩ := Finset.card_eq_one.mp hc
  have hgX : g ∈ bundle σ (turnFn w) j := (Finset.mem_sdiff.mp (hg ▸ Finset.mem_singleton_self g)).1
  have hS' : S = bundle σ (turnFn w) j \ {g} := by
    rw [← hg, Finset.sdiff_sdiff_eq_self hSX]
  rw [hS']
  have := hB g hgX
  linarith

theorem efhx_one_ge (w : List (Fin n)) (σ : Fin n → Equiv.Perm (Fin w.length)) (i j : Fin n)
    (g : Fin w.length) (hg : g ∈ bundle σ (turnFn w) j) :
    (worth σ i (bundle σ (turnFn w) j \ {g}) : ℤ) - worth σ i (bundle σ (turnFn w) i) ≤
      efhxDefect w σ 1 i j := by
  unfold efhxDefect
  have hpos := Finset.card_pos.mpr ⟨g, hg⟩
  have h1 : min 1 (bundle σ (turnFn w) j).card = 1 := by omega
  apply sub_le_sub_right
  apply Finset.le_sup' (fun S => (worth σ i S : ℤ))
  rw [Finset.mem_powersetCard, h1]
  refine ⟨Finset.sdiff_subset, ?_⟩
  rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hg]

theorem chrono_eq_rev (L : ℕ) : chronoProfile 2 L = fun _ => Fin.revPerm := rfl

theorem worth_chrono_turns (i : Fin n) (S : Finset (Fin m)) :
    worth (chronoProfile n m) i S = ∑ t ∈ S, (m - (t : ℕ)) :=
  Finset.sum_congr rfl (fun t _ => val_chrono i t)

/-- **Theorem 3.1, the defect formula for `h ∈ {0, 1}`.** -/
theorem two_agent_maxDefect (w : List (Fin 2)) {i j : Fin 2} (hij : i ≠ j)
    (hX : (turnsOf w j).Nonempty) (h : ℕ) (hh : h ≤ 1) :
    maxDefect w h i j = (F w j : ℤ) - F w i - (∑ t ∈ lastTurns w h j, cval w t : ℕ) ∧
      maxDefect w h i j = efhxDefect w (fun _ => Fin.revPerm) h i j := by
  -- value of the formula at the chronological profile, and an upper bound for every profile
  have hval : ∀ σ, efhxDefect w σ h i j ≤
      (F w j : ℤ) - F w i - (∑ t ∈ lastTurns w h j, cval w t : ℕ) := by
    intro σ
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hh with rfl | rfl
    · rw [efhx_zero, lastTurns_zero, Finset.sum_empty, Nat.cast_zero, sub_zero]
      have h1 := worth_add_two σ (turnFn w) hij i
      have h2 := chrono_add_two (turnFn w) hij
      have h3 := chrono_le_worth σ (turnFn w) i
      rw [F_eq_chrono, F_eq_chrono]
      omega
    · rw [lastTurns_one w j hX, Finset.sum_singleton]
      apply efhx_one_le
      · intro g hg
        have := two_agent_defect_le (turnFn w) hij hX σ g hg
        rw [F_eq_chrono, F_eq_chrono]
        exact this
      · rw [bundle_eq_image]; exact hX.image _
  have hchr : efhxDefect w (fun _ => Fin.revPerm) h i j =
      (F w j : ℤ) - F w i - (∑ t ∈ lastTurns w h j, cval w t : ℕ) := by
    apply le_antisymm (hval _)
    rw [← chrono_eq_rev]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hh with rfl | rfl
    · rw [efhx_zero, lastTurns_zero, Finset.sum_empty, Nat.cast_zero, sub_zero, bundle_chrono,
        bundle_chrono, worth_chrono_turns, worth_chrono_turns]
      rfl
    · rw [lastTurns_one w j hX, Finset.sum_singleton]
      have hd := (turnsOf w j).max'_mem hX
      have := efhx_one_ge w (chronoProfile 2 w.length) i j ((turnsOf w j).max' hX)
        (by rw [bundle_chrono]; exact hd)
      refine le_trans (le_of_eq ?_) this
      rw [bundle_chrono, bundle_chrono, worth_chrono_turns,
        worth_chrono_turns, F_eq_chrono, F_eq_chrono, chrono, chrono,
        Finset.sdiff_singleton_eq_erase]
      have hsum : ∑ t ∈ (turns (turnFn w) j).erase ((turnsOf w j).max' hX), (w.length - (t : ℕ)) +
          (w.length - ((turnsOf w j).max' hX : ℕ)) = ∑ t ∈ turns (turnFn w) j, (w.length - (t : ℕ)) :=
        Finset.sum_erase_add _ _ hd
      have := congrArg (Nat.cast : ℕ → ℤ) hsum
      simp only [cval]
      push_cast at this ⊢
      linarith
  have hmax : maxDefect w h i j = efhxDefect w (fun _ => Fin.revPerm) h i j := by
    apply le_antisymm
    · apply Finset.sup'_le
      intro σ _
      rw [hchr]; exact hval σ
    · exact Finset.le_sup' (fun σ => efhxDefect w σ h i j) (Finset.mem_univ _)
  exact ⟨hmax.trans hchr, hmax⟩

theorem max'_turnsOf (w : List (Fin n)) (j : Fin n) (h : (turnsOf w j).Nonempty) :
    (((turnsOf w j).max' h : Fin w.length) : ℕ) = ((turns (turnFn w) j).max' h : Fin w.length) := rfl

theorem efx_of_defect (w : List (Fin n)) (σ : Fin n → Equiv.Perm (Fin w.length)) (i j : Fin n)
    (h : efhxDefect w σ 1 i j ≤ 0) : EFXArc w σ i j := by
  intro g hg
  have := efhx_one_ge w σ i j g hg
  omega

theorem defect_of_efx (w : List (Fin n)) (σ : Fin n → Equiv.Perm (Fin w.length)) (i j : Fin n)
    (hne : (bundle σ (turnFn w) j).Nonempty) (h : EFXArc w σ i j) : efhxDefect w σ 1 i j ≤ 0 :=
  efhx_one_le w σ i j 0 (fun g hg => by have := h g hg; omega) hne

theorem turnsOf_nonempty_of_bundle (w : List (Fin n)) (σ : Fin n → Equiv.Perm (Fin w.length))
    (j : Fin n) (hne : (bundle σ (turnFn w) j).Nonempty) : (turnsOf w j).Nonempty := by
  rw [bundle_eq_image] at hne
  exact Finset.image_nonempty.mp hne

theorem le_maxDefect (w : List (Fin n)) (σ : Fin n → Equiv.Perm (Fin w.length)) (h : ℕ)
    (i j : Fin n) : efhxDefect w σ h i j ≤ maxDefect w h i j :=
  Finset.le_sup' (fun σ => efhxDefect w σ h i j) (Finset.mem_univ σ)

/-- **Theorem 3.1** (two agents), in full. -/
theorem two_agents (w : List (Fin 2)) :
    (∀ i j : Fin 2, i ≠ j → (turnsOf w j).Nonempty → ∀ h ≤ 1,
      maxDefect w h i j = (F w j : ℤ) - F w i - (∑ t ∈ lastTurns w h j, cval w t : ℕ) ∧
      maxDefect w h i j = efhxDefect w (fun _ => Fin.revPerm) h i j) ∧
    (Universal ⊤ w ↔ ∀ π : Equiv.Perm (Fin w.length), ∀ i j : Fin 2, i ≠ j →
      EFXArc w (fun _ => π) i j) ∧
    (Universal ⊤ w ↔
      (∀ hA : (turnsOf w 0).Nonempty, -(cval w ((turnsOf w 0).max' hA) : ℤ) ≤ (F w 1 : ℤ) - F w 0) ∧
      (∀ hB : (turnsOf w 1).Nonempty, (F w 1 : ℤ) - F w 0 ≤ cval w ((turnsOf w 1).max' hB))) ∧
    ((∀ σ : Fin 2 → Equiv.Perm (Fin w.length), ∀ i j : Fin 2, i ≠ j →
      worth σ i (bundle σ (turnFn w) j) ≤ worth σ i (bundle σ (turnFn w) i)) ↔ F w 0 = F w 1) := by
  refine ⟨fun i j hij hX h hh => two_agent_maxDefect w hij hX h hh, ?_, ?_, ?_⟩
  · constructor
    · intro hU π i j hij
      exact hU (fun _ => π) i j ((SimpleGraph.top_adj i j).mpr hij)
    · intro hπ σ i j hadj
      have hij : i ≠ j := (SimpleGraph.top_adj i j).mp hadj
      by_cases hne : (bundle σ (turnFn w) j).Nonempty
      · have hX := turnsOf_nonempty_of_bundle w σ j hne
        apply efx_of_defect
        have h1 := le_maxDefect w σ 1 i j
        have h2 := (two_agent_maxDefect w hij hX 1 le_rfl).2
        have hne' : (bundle (fun _ => Fin.revPerm) (turnFn w) j).Nonempty := by
          rw [bundle_eq_image]; exact hX.image _
        have h3 := defect_of_efx w _ i j hne' (hπ Fin.revPerm i j hij)
        omega
      · intro g hg
        exact absurd ⟨g, hg⟩ hne
  · rw [universal_two_iff]
    constructor
    · intro hU
      refine ⟨fun hA => ?_, fun hB => ?_⟩
      · have := hU 1 0 (by decide) ((mem_iff_turns_nonempty w 0).mpr hA)
        rw [← chrono_eq_Fw, ← chrono_eq_Fw, ← lastC_eq w 0 hA] at this
        simp only [F_eq_chrono, cval]
        have := max'_turnsOf w _ ‹_›
        omega
      · have := hU 0 1 (by decide) ((mem_iff_turns_nonempty w 1).mpr hB)
        rw [← chrono_eq_Fw, ← chrono_eq_Fw, ← lastC_eq w 1 hB] at this
        simp only [F_eq_chrono, cval]
        have := max'_turnsOf w _ ‹_›
        omega
    · rintro ⟨hA, hB⟩ i j hij hj
      have hQ := (mem_iff_turns_nonempty w j).mp hj
      rw [← chrono_eq_Fw, ← chrono_eq_Fw, ← lastC_eq w j hQ]
      have hc := fun a => (F_eq_chrono w a).symm
      rcases two_cover (show (0 : Fin 2) ≠ 1 by decide) j with rfl | rfl
      · have hi : i = 1 := by revert i; decide
        subst hi
        have := hA hQ
        have := max'_turnsOf w _ hQ
        simp only [F_eq_chrono, cval] at *
        omega
      · have hi : i = 0 := by revert i; decide
        subst hi
        have := hB hQ
        have := max'_turnsOf w _ hQ
        simp only [F_eq_chrono, cval] at *
        omega
  · constructor
    · intro hE
      have h01 := hE (fun _ => Fin.revPerm) 0 1 (by decide)
      have h10 := hE (fun _ => Fin.revPerm) 1 0 (by decide)
      rw [← chrono_eq_rev, bundle_chrono, bundle_chrono, worth_chrono_turns,
        worth_chrono_turns] at h01 h10
      rw [F_eq_chrono, F_eq_chrono]
      exact le_antisymm h10 h01
    · intro hF σ i j hij
      have hF' : chrono (turnFn w) i = chrono (turnFn w) j := by
        rw [← F_eq_chrono, ← F_eq_chrono]
        rcases two_cover (show (0 : Fin 2) ≠ 1 by decide) i with rfl | rfl
        · have : j = 1 := by revert j; decide
          subst this; exact hF
        · have : j = 0 := by revert j; decide
          subst this; exact hF.symm
      have h1 := worth_add_two σ (turnFn w) hij i
      have h2 := chrono_add_two (turnFn w) hij
      have h3 := chrono_le_worth σ (turnFn w) i
      omega

end General

end AnholcerEtAl2026.Lib

namespace AnholcerEtAl2026.Items
open Finset

set_option maxRecDepth 100000 in
theorem example_2_6 :
    ¬ Universal (SimpleGraph.pathGraph 3) ([0, 1, 2, 1, 2] : List (Fin 3)) ∧
    efhxDefect ([0, 1, 2, 1, 2] : List (Fin 3)) (fun _ => Fin.revPerm) 1 2 1 = 0 ∧
    (∃ σ, efhxDefect ([0, 1, 2, 1, 2] : List (Fin 3)) σ 1 2 1 = 1) ∧
    ∀ π : Equiv.Perm (Fin 5), ∀ i j, (SimpleGraph.pathGraph 3).Adj i j →
      EFXArc ([0, 1, 2, 1, 2] : List (Fin 3)) (fun _ => π) i j := by
  have hd : efhxDefect ([0, 1, 2, 1, 2] : List (Fin 3))
      (fun a => if a = 2 then Equiv.swap 3 4 else 1) 1 2 1 = 1 := by decide
  refine ⟨?_, by decide, ⟨_, hd⟩, ?_⟩
  · intro hU
    have hadj : (SimpleGraph.pathGraph 3).Adj 2 1 := by
      rw [SimpleGraph.pathGraph_adj]; decide
    have := Lib.defect_of_efx _ (fun a => if a = 2 then Equiv.swap 3 4 else 1) 2 1 (by decide) (hU _ 2 1 hadj)
    omega
  · intro π i j h
    rw [SimpleGraph.pathGraph_adj] at h
    unfold EFXArc
    fin_cases i <;> fin_cases j <;> simp at h <;> revert π <;> decide

theorem realizability {n : ℕ} (w : List (Fin n)) (σ : Fin n → Equiv.Perm (Fin w.length)) :
    (∀ t, taken σ (turnFn w) t = t) ↔
      ∀ a (p g : Fin w.length), w.get p = a → p < g → val σ a g < val σ a p :=
  Lib.realizability σ (turnFn w)

theorem chrono_floor {n : ℕ} (w : List (Fin n)) (σ : Fin n → Equiv.Perm (Fin w.length)) :
    (∀ p, cval w p ≤ val σ (w.get p) (taken σ (turnFn w) p)) ∧
      ∀ i, F w i ≤ worth σ i (bundle σ (turnFn w) i) :=
  ⟨fun p => Lib.chrono_floor σ (turnFn w) p, fun i => Lib.chrono_le_worth σ (turnFn w) i⟩

theorem two_agents (w : List (Fin 2)) :
    (∀ i j : Fin 2, i ≠ j → (turnsOf w j).Nonempty → ∀ h ≤ 1,
      maxDefect w h i j = (F w j : ℤ) - F w i - (∑ t ∈ lastTurns w h j, cval w t : ℕ) ∧
      maxDefect w h i j = efhxDefect w (fun _ => Fin.revPerm) h i j) ∧
    (Universal ⊤ w ↔ ∀ π : Equiv.Perm (Fin w.length), ∀ i j : Fin 2, i ≠ j →
      EFXArc w (fun _ => π) i j) ∧
    (Universal ⊤ w ↔
      (∀ hA : (turnsOf w 0).Nonempty, -(cval w ((turnsOf w 0).max' hA) : ℤ) ≤ (F w 1 : ℤ) - F w 0) ∧
      (∀ hB : (turnsOf w 1).Nonempty, (F w 1 : ℤ) - F w 0 ≤ cval w ((turnsOf w 1).max' hB))) ∧
    ((∀ σ : Fin 2 → Equiv.Perm (Fin w.length), ∀ i j : Fin 2, i ≠ j →
      worth σ i (bundle σ (turnFn w) j) ≤ worth σ i (bundle σ (turnFn w) i)) ↔ F w 0 = F w 1) :=
  Lib.two_agents w

theorem fair_after_every_pick :
    (∀ w : List (Fin 2), (∀ k ≤ w.length, Universal ⊤ (w.take k)) ↔
      ∃ bs : List (List (Fin 2)), (∀ b ∈ bs, b = [0, 1, 1, 0] ∨ b = [1, 0, 0, 1]) ∧
        w <+: bs.flatten) ∧
    (∀ f : ℕ → Fin 2, (∀ m, Universal ⊤ (List.ofFn fun t : Fin m => f t)) ↔
      ∀ k, [f (4 * k), f (4 * k + 1), f (4 * k + 2), f (4 * k + 3)] = [0, 1, 1, 0] ∨
        [f (4 * k), f (4 * k + 1), f (4 * k + 2), f (4 * k + 3)] = [1, 0, 0, 1]) ∧
    (∀ m, Nat.card {f : Fin m → Fin 2 // ∀ k ≤ m, Universal ⊤ ((List.ofFn f).take k)} =
      2 ^ ((m + 3) / 4)) ∧
    (∀ m, Universal ⊤ (List.ofFn fun t : Fin m => thueMorse t)) ∧
    (∀ bs : List (List (Fin 2)), (∀ b ∈ bs, b = [0, 1, 1, 0] ∨ b = [1, 0, 0, 1]) →
      ∀ σ : Fin 2 → Equiv.Perm (Fin bs.flatten.length), ∀ i j : Fin 2, i ≠ j →
        worth σ i (bundle σ (turnFn bs.flatten) j) ≤
          worth σ i (bundle σ (turnFn bs.flatten) i)) :=
  ⟨Lib.fair_after_every_pick, Lib.fair_infinite, Lib.count_fair_words, Lib.thueMorse_universal,
    fun bs hbs => Lib.envy_free_block_ends bs hbs⟩

theorem alternation_universal_iff (m : ℕ) :
    Universal ⊤ (((List.replicate m ([0, 1] : List (Fin 2))).flatten).take m) ↔
      m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 4 :=
  Lib.alternation_universal_iff m

theorem short_words {n : ℕ} (G : SimpleGraph (Fin n)) :
    (∀ w : List (Fin n), w.Nodup → Universal G w) ∧
    ∀ (I : Finset (Fin n)), G.IsIndepSet (I : Set (Fin n)) → ∀ w : List (Fin n),
      (∀ a ∉ I, w.count a = 1) → (∀ a ∈ I, w.count a = 2) →
      (∀ s t : Fin w.length, w.get s ∉ I → w.get t ∈ I → s < t) → Universal G w :=
  ⟨fun w hw => Lib.universal_of_nodup G w hw,
    fun I hI w h1 h2 h3 => Lib.universal_of_indep G I hI w h1 h2 h3⟩

theorem snake_universal (n : ℕ) (hn : 1 ≤ n) :
    Universal ⊤ (snake n) ∧ Universal ⊤ (snake' n (by omega)) :=
  ⟨Lib.snake_universal n, Lib.snake'_universal n _⟩

theorem spectrum_lower {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 1 ≤ n) :
    {m | m ≤ n + G.indepNum} ∪ {2 * n - 1, 2 * n} ⊆ spectrum G :=
  Lib.spectrum_lower G hn

theorem roundRobin_universal_iff (n m : ℕ) (hn : 2 ≤ n) :
    Universal ⊤ (roundRobin n m (by omega)) ↔ m ≤ n ∨ (n = 2 ∧ m = 4) :=
  Lib.roundRobin_universal_iff n m hn

end AnholcerEtAl2026.Items

open Finset AnholcerEtAl2026

theorem solution :
    (∀ w : List (Fin 2), (∀ k ≤ w.length, Universal ⊤ (w.take k)) ↔
      ∃ bs : List (List (Fin 2)), (∀ b ∈ bs, b = [0, 1, 1, 0] ∨ b = [1, 0, 0, 1]) ∧
        w <+: bs.flatten) ∧
    (∀ f : ℕ → Fin 2, (∀ m, Universal ⊤ (List.ofFn fun t : Fin m => f t)) ↔
      ∀ k, [f (4 * k), f (4 * k + 1), f (4 * k + 2), f (4 * k + 3)] = [0, 1, 1, 0] ∨
        [f (4 * k), f (4 * k + 1), f (4 * k + 2), f (4 * k + 3)] = [1, 0, 0, 1]) ∧
    (∀ m, Nat.card {f : Fin m → Fin 2 // ∀ k ≤ m, Universal ⊤ ((List.ofFn f).take k)} =
      2 ^ ((m + 3) / 4)) ∧
    (∀ m, Universal ⊤ (List.ofFn fun t : Fin m => thueMorse t)) ∧
    (∀ bs : List (List (Fin 2)), (∀ b ∈ bs, b = [0, 1, 1, 0] ∨ b = [1, 0, 0, 1]) →
      ∀ σ : Fin 2 → Equiv.Perm (Fin bs.flatten.length), ∀ i j : Fin 2, i ≠ j →
        worth σ i (bundle σ (turnFn bs.flatten) j) ≤
          worth σ i (bundle σ (turnFn bs.flatten) i)) :=
  Items.fair_after_every_pick 
