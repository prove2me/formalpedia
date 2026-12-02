-- Prove2me | solution 1 for AnholcerEtAl2026.universal_envy_freeness
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-02T17:33:11.57117+00:00
-- url     : https://prove2.me/submissions/dd5a1ef1-cb4c-49a5-99ea-d84124fc726f

import Theorems.hex_17.hex_7c.Thm_AnholcerEtAl2026_exact_defect
import Definitions.hex_77.hex_8f.Def_AnholcerEtAl2026_Defs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace AnholcerEtAl2026
open Finset

private abbrev ExactDefectFormula : Prop :=
  ∀ {n : ℕ} (w : List (Fin n)) (i j : Fin n), i ≠ j → (turnsOf w j).Nonempty → ∀ h : ℕ,
    maxDefect w h i j = (F w j : ℤ) - F w i - (∑ t ∈ lastTurns w h j, cval w t : ℕ) + Lam w h i j

private theorem lastTurns_zero {n : ℕ} (w : List (Fin n)) (j : Fin n) : lastTurns w 0 j = ∅ := by
  simp [lastTurns]

private theorem defect_zero {n : ℕ} (w : List (Fin n))
    (σ : Fin n → Equiv.Perm (Fin w.length)) (i j : Fin n) :
    efhxDefect w σ 0 i j =
      (worth σ i (bundle σ (turnFn w) j) : ℤ) - worth σ i (bundle σ (turnFn w) i) := by
  unfold efhxDefect
  simp

private theorem envy_iff_maxDefect {n : ℕ} (G : SimpleGraph (Fin n)) (w : List (Fin n)) :
    EnvyFreeUniversal G w ↔ ∀ i j, G.Adj i j → maxDefect w 0 i j ≤ 0 := by
  simp only [maxDefect, sup'_le_iff, mem_univ, true_implies, defect_zero, sub_nonpos, Int.ofNat_le]
  constructor
  · intro h i j hij σ
    exact h σ i j hij
  · intro h σ i j hij
    exact h i j hij σ

private theorem active_of_adj {n : ℕ} {G : SimpleGraph (Fin n)} {w : List (Fin n)}
    (hw : EnvyFreeUniversal G w) {i j : Fin n} (hij : G.Adj i j) (hj : (turnsOf w j).Nonempty) :
    (turnsOf w i).Nonempty := by
  by_contra hi
  have he := not_nonempty_iff_eq_empty.mp hi
  let σ : Fin n → Equiv.Perm (Fin w.length) := fun _ => Equiv.refl _
  have hb (a : Fin n) : bundle σ (turnFn w) a = (turnsOf w a).image (taken σ (turnFn w)) := rfl
  obtain ⟨t, ht⟩ := hj
  have hmem : taken σ (turnFn w) t ∈ bundle σ (turnFn w) j := by
    rw [hb]
    exact mem_image_of_mem _ ht
  have hpos : 0 < worth σ i (bundle σ (turnFn w) j) :=
    (Nat.succ_pos _).trans_le (Finset.single_le_sum (f := val σ i) (fun _ _ => Nat.zero_le _) hmem)
  have hle := hw σ i j hij
  rw [hb i, he, image_empty] at hle
  have hzero : worth σ i (∅ : Finset (Fin w.length)) = 0 := by simp [worth]
  rw [hzero] at hle
  omega

private theorem lift_nonneg {n : ℕ} (w : List (Fin n)) (h : ℕ) (i j : Fin n) (t : Fin w.length) :
    0 ≤ liftGain w h i j t := by
  rw [liftGain, sub_nonneg]
  exact le_sup' (f := walk w h i j) (mem_Icc.mpr ⟨le_rfl, t.isLt⟩)

private theorem active_edge {n : ℕ} (hex : ExactDefectFormula) {G : SimpleGraph (Fin n)} {w : List (Fin n)}
    (hw : EnvyFreeUniversal G w) {i j : Fin n} (hij : G.Adj i j) (hj : (turnsOf w j).Nonempty) :
    F w i = F w j ∧ Lam w 0 i j = 0 ∧ Lam w 0 j i = 0 := by
  have hi := active_of_adj hw hij hj
  have h₀ := (envy_iff_maxDefect G w).mp hw i j hij
  have h₁ := (envy_iff_maxDefect G w).mp hw j i hij.symm
  rw [hex w i j hij.ne hj, lastTurns_zero, sum_empty, Nat.cast_zero, sub_zero] at h₀
  rw [hex w j i hij.ne.symm hi, lastTurns_zero, sum_empty, Nat.cast_zero, sub_zero] at h₁
  have hl₀ : 0 ≤ Lam w 0 i j := sum_nonneg (fun t _ => lift_nonneg w 0 i j t)
  have hl₁ : 0 ≤ Lam w 0 j i := sum_nonneg (fun t _ => lift_nonneg w 0 j i t)
  exact ⟨by omega, by omega, by omega⟩

private theorem eps_zero {n : ℕ} (w : List (Fin n)) (i j : Fin n) (t : Fin w.length) :
    eps w 0 i j t = if w.get t = i then -1 else if w.get t = j then 1 else 0 := by
  simp [eps, lastTurns_zero, turnsOf]

private theorem reverse_walk {n : ℕ} (w : List (Fin n)) {i j : Fin n} (hij : i ≠ j) (y : ℕ) :
    walk w 0 j i y = -walk w 0 i j y := by
  rw [walk, walk, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro t _
  simp only [eps_zero, List.get_eq_getElem]
  by_cases hi : w[t.val] = i
  · simp [hi, hij]
  · by_cases hj : w[t.val] = j <;> simp [hi, hj, hij.symm]

private theorem walk_succ {n : ℕ} (w : List (Fin n)) (i j : Fin n) (t : Fin w.length) :
    walk w 0 i j (t.val + 1) = walk w 0 i j t.val + eps w 0 i j t := by
  unfold walk
  have he : (univ.filter (fun s : Fin w.length => s.val < t.val + 1)) =
      insert t (univ.filter (fun s : Fin w.length => s.val < t.val)) := by
    ext s
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    rw [Fin.ext_iff]
    omega
  rw [he, sum_insert (by simp), add_comm]

private theorem walk_eq_of_lifts {n : ℕ} (w : List (Fin n)) {i j : Fin n} (hij : i ≠ j)
    (t : Fin w.length) (h₀ : liftGain w 0 i j t = 0) (h₁ : liftGain w 0 j i t = 0)
    (y : ℕ) (hy : t.val + 1 ≤ y) (hy' : y ≤ w.length) : walk w 0 i j y = walk w 0 i j (t.val + 1) := by
  have hu : walk w 0 i j y ≤ (Icc (t.val + 1) w.length).sup' (nonempty_Icc.mpr t.isLt) (walk w 0 i j) :=
    le_sup' (f := walk w 0 i j) (mem_Icc.mpr ⟨hy, hy'⟩)
  have hv : walk w 0 j i y ≤ (Icc (t.val + 1) w.length).sup' (nonempty_Icc.mpr t.isLt) (walk w 0 j i) :=
    le_sup' (f := walk w 0 j i) (mem_Icc.mpr ⟨hy, hy'⟩)
  unfold liftGain at h₀ h₁
  rw [reverse_walk w hij y] at hv
  rw [reverse_walk w hij (t.val + 1)] at h₁
  omega

private theorem endpoint_before_other {n : ℕ} {w : List (Fin n)} {i j : Fin n} (hij : i ≠ j)
    (h₀ : Lam w 0 i j = 0) (h₁ : Lam w 0 j i = 0) {u t : Fin w.length}
    (hu : w.get u = i ∨ w.get u = j) (ht : w.get t ≠ i ∧ w.get t ≠ j) : u < t := by
  have lift_zero {a b : Fin n} (hl : Lam w 0 a b = 0) (ht' : w.get t ≠ a ∧ w.get t ≠ b) :
      liftGain w 0 a b t = 0 := by
    have hx : t ∈ univ.filter (fun s : Fin w.length => w.get s ≠ a ∧ w.get s ≠ b) := mem_filter.mpr ⟨mem_univ _, ht'⟩
    have hle : liftGain w 0 a b t ≤ Lam w 0 a b := single_le_sum (fun s _ => lift_nonneg w 0 a b s) hx
    exact le_antisymm (hl ▸ hle) (lift_nonneg w 0 a b t)
  have hq₀ := lift_zero h₀ ht
  have hq₁ := lift_zero h₁ ⟨ht.2, ht.1⟩
  by_contra! hle
  have hne : t ≠ u := by
    rintro rfl
    exact hu.elim ht.1 ht.2
  have hlt : t.val + 1 ≤ u.val := lt_of_le_of_ne hle hne
  have hh₀ := walk_eq_of_lifts w hij t hq₀ hq₁ u.val hlt u.isLt.le
  have hh₁ := walk_eq_of_lifts w hij t hq₀ hq₁ (u.val + 1) (by omega) u.isLt
  rw [walk_succ] at hh₁
  have hz : eps w 0 i j u = 0 := by omega
  rcases hu with h | h
  · simp only [eps_zero, List.get_eq_getElem] at hz h
    simp [h] at hz
  · simp only [eps_zero, List.get_eq_getElem] at hz h
    simp [h, hij.symm] at hz

private theorem active_degree_one {n : ℕ} (hex : ExactDefectFormula) {G : SimpleGraph (Fin n)} {w : List (Fin n)}
    (hw : EnvyFreeUniversal G w) {i j : Fin n} (hij : G.Adj i j) (hj : (turnsOf w j).Nonempty) :
    ∀ k, G.Adj j k → k = i := by
  intro k hjk
  by_contra hki
  have hi := active_of_adj hw hij hj
  have hk := active_of_adj hw hjk.symm hj
  have e₁ := active_edge hex hw hij hj
  have e₂ := active_edge hex hw hjk hk
  obtain ⟨p, hp⟩ := hi
  obtain ⟨q, hq⟩ := hk
  have hp' : w.get p = i := (mem_filter.mp hp).2
  have hq' : w.get q = k := (mem_filter.mp hq).2
  have h₁ := endpoint_before_other hij.ne e₁.2.1 e₁.2.2 (Or.inl hp') (t := q)
    (by simpa only [hq'] using ⟨hki, hjk.ne.symm⟩)
  have h₂ := endpoint_before_other hjk.ne e₂.2.1 e₂.2.2 (Or.inr hq') (t := p)
    (by simpa only [hp'] using ⟨hij.ne, Ne.symm hki⟩)
  exact (lt_asymm h₁ h₂).elim

private theorem active_K2_support {n : ℕ} (hex : ExactDefectFormula) {G : SimpleGraph (Fin n)} {w : List (Fin n)}
    (hw : EnvyFreeUniversal G w) (hne : ∀ a, ∃ b, G.Adj a b) (hlen : 0 < w.length) :
    ∃ i j, G.Adj i j ∧ (∀ a, G.Adj i a → a = j) ∧ (∀ a, G.Adj j a → a = i) ∧
      (∀ t : Fin w.length, w.get t = i ∨ w.get t = j) ∧ F w i = F w j := by
  let t₀ : Fin w.length := ⟨0, hlen⟩
  let i := w.get t₀
  have hi : (turnsOf w i).Nonempty := ⟨t₀, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  obtain ⟨j, hij⟩ := hne i
  have hj := active_of_adj hw hij.symm hi
  have hi1 := active_degree_one hex hw hij.symm hi
  have hj1 := active_degree_one hex hw hij hj
  have h₁ := active_edge hex hw hij hj
  refine ⟨i, j, hij, hi1, hj1, ?_, h₁.1⟩
  intro t
  by_contra! ht
  let a := w.get t
  have ha : (turnsOf w a).Nonempty := ⟨t, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  obtain ⟨b, hab⟩ := hne a
  have hb := active_of_adj hw hab.symm ha
  have hbi : b ≠ i := fun h => ht.2 (hi1 a (h ▸ hab.symm))
  have hbj : b ≠ j := fun h => ht.1 (hj1 a (h ▸ hab.symm))
  have h₂ := active_edge hex hw hab hb
  have hp := endpoint_before_other hij.ne h₁.2.1 h₁.2.2 (Or.inl (rfl : w.get t₀ = i)) ht
  have hq := endpoint_before_other hab.ne h₂.2.1 h₂.2.2 (Or.inl (rfl : w.get t = a)) (t := t₀)
    ⟨ht.1.symm, hbi.symm⟩
  exact lt_asymm hp hq

private theorem total_weights (m : ℕ) :
    (∑ t ∈ range m, (m - t)) * 2 = m * (m + 1) := by
  have he : (∑ t ∈ range m, (m - t)) = ∑ t ∈ range m, (t + 1) := by
    rw [← sum_range_reflect (fun t => m - t)]
    apply sum_congr rfl
    intro t ht
    have := mem_range.mp ht
    omega
  rw [he, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, add_mul,
    sum_range_id_mul_two]
  cases m with
  | zero => decide
  | succ m => simp; ring

private theorem length_mod_four {n : ℕ} {w : List (Fin n)} {i j : Fin n} (hij : i ≠ j)
    (hs : ∀ t : Fin w.length, w.get t = i ∨ w.get t = j) (he : F w i = F w j) :
    w.length % 4 = 0 ∨ w.length % 4 = 3 := by
  have hunion : turnsOf w i ∪ turnsOf w j = univ := by
    ext t
    simpa [turnsOf] using hs t
  have hd : Disjoint (turnsOf w i) (turnsOf w j) := by
    apply disjoint_left.mpr
    simp only [turnsOf, mem_filter, mem_univ, true_and]
    exact fun a ha hb => hij (ha.symm.trans hb)
  have hsum : F w i + F w j = ∑ t ∈ range w.length, (w.length - t) := by
    rw [F, F, ← sum_union hd, hunion]
    exact Fin.sum_univ_eq_sum_range (fun t => w.length - t) w.length
  have ht := total_weights w.length
  rw [← hsum, he] at ht
  have hm : w.length * (w.length + 1) % 4 = 0 := by omega
  conv_lhs at hm => rw [Nat.mul_mod]
  have hm1 : (w.length + 1) % 4 = (w.length % 4 + 1) % 4 := by omega
  rw [hm1] at hm
  have hr : w.length % 4 = 0 ∨ w.length % 4 = 1 ∨ w.length % 4 = 2 ∨ w.length % 4 = 3 := by omega
  rcases hr with h | h | h | h <;> simp_all

private def snakePair {n : ℕ} (i j : Fin n) (t : ℕ) : Fin n :=
  if t % 4 = 0 ∨ t % 4 = 3 then i else j

private theorem snakePair_sum {n : ℕ} {i j : Fin n} (hij : i ≠ j) (m k : ℕ) (hk : 4 * k ≤ m) :
    (∑ t ∈ range (4 * k),
      (((if snakePair i j t = i then (m - t : ℕ) else 0) : ℤ) -
       ((if snakePair i j t = j then (m - t : ℕ) else 0) : ℤ))) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 4 * (k + 1) = 4 * k + 1 + 1 + 1 + 1 by omega]
    simp only [sum_range_succ]
    rw [ih (by omega)]
    have h0 : (4 * k) % 4 = 0 := by omega
    have h1 : (4 * k + 1) % 4 = 1 := by omega
    have h2 : (4 * k + 1 + 1) % 4 = 2 := by omega
    have h3 : (4 * k + 1 + 1 + 1) % 4 = 3 := by omega
    simp [snakePair, h0, h1, h2, h3, hij, hij.symm]
    omega

private theorem balanced_snakePair {n : ℕ} {i j : Fin n} (hij : i ≠ j) (m : ℕ)
    (hm : m % 4 = 0 ∨ m % 4 = 3) :
    F (List.ofFn fun t : Fin m => snakePair i j t.val) i =
      F (List.ofFn fun t : Fin m => snakePair i j t.val) j := by
  let w := List.ofFn fun t : Fin m => snakePair i j t.val
  have hl : w.length = m := List.length_ofFn
  have hf (a : Fin n) : F w a = ∑ t ∈ range m, if snakePair i j t = a then m - t else 0 := by
    unfold F turnsOf
    rw [sum_filter]
    simp only [cval, hl]
    calc
      _ = ∑ t : Fin w.length, if snakePair i j t.val = a then m - t.val else 0 := by
        apply sum_congr rfl
        intro t _
        simp [w]
      _ = _ := by
        rw [Fin.sum_univ_eq_sum_range (fun t => if snakePair i j t = a then m - t else 0) w.length, hl]
  have hdiff : (∑ t ∈ range m,
      (((if snakePair i j t = i then (m - t : ℕ) else 0) : ℤ) -
       ((if snakePair i j t = j then (m - t : ℕ) else 0) : ℤ))) = 0 := by
    let k := m / 4
    have hz := snakePair_sum hij m k (by dsimp [k]; omega)
    rcases hm with hm | hm
    · have h : 4 * k = m := by dsimp [k]; omega
      rwa [h] at hz
    · have h : 4 * k + 1 + 1 + 1 = m := by dsimp [k]; omega
      rw [← h] at ⊢
      simp only [sum_range_succ]
      rw [← h] at hz
      rw [hz]
      have h0 : (4 * k) % 4 = 0 := by omega
      have h1 : (4 * k + 1) % 4 = 1 := by omega
      have h2 : (4 * k + 1 + 1) % 4 = 2 := by omega
      simp [snakePair, h0, h1, h2, hij, hij.symm]
      omega
  change F w i = F w j
  rw [hf, hf]
  rw [sum_sub_distrib, sub_eq_zero] at hdiff
  exact_mod_cast hdiff

private theorem snakePair_universal {n : ℕ} (hex : ExactDefectFormula) {G : SimpleGraph (Fin n)}
    {i j : Fin n} (hij : G.Adj i j) (hi : ∀ a, G.Adj i a → a = j)
    (hj : ∀ a, G.Adj j a → a = i) (m : ℕ) (hm : m % 4 = 0 ∨ m % 4 = 3) :
    EnvyFreeUniversal G (List.ofFn fun t : Fin m => snakePair i j t.val) := by
  let w := List.ofFn fun t : Fin m => snakePair i j t.val
  have hs (t : Fin w.length) : w.get t = i ∨ w.get t = j := by
    simp only [w, List.get_ofFn]
    unfold snakePair
    split <;> simp_all
  have he := balanced_snakePair hij.ne m hm
  change F w i = F w j at he
  have hedges (a b : Fin n) (hab : G.Adj a b) (hb : (turnsOf w b).Nonempty) :
      (a = i ∧ b = j) ∨ (a = j ∧ b = i) := by
    obtain ⟨t, ht⟩ := hb
    have ht' : w.get t = b := (mem_filter.mp ht).2
    rcases hs t with hh | hh
    · have hbi := ht'.symm.trans hh
      have ha : a = j := hi a (hbi ▸ hab.symm)
      exact Or.inr ⟨ha, hbi⟩
    · have hbj := ht'.symm.trans hh
      have ha : a = i := hj a (hbj ▸ hab.symm)
      exact Or.inl ⟨ha, hbj⟩
  have hl (a b : Fin n) (hs' : ∀ t : Fin w.length, w.get t = a ∨ w.get t = b) : Lam w 0 a b = 0 := by
    unfold Lam
    have hz : (univ.filter fun t : Fin w.length => w.get t ≠ a ∧ w.get t ≠ b) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      have h := (mem_filter.mp ht).2
      exact (hs' t).elim h.1 h.2
    rw [hz, sum_empty]
  apply (envy_iff_maxDefect G w).mpr
  intro a b hab
  by_cases hb : (turnsOf w b).Nonempty
  · rw [hex w a b hab.ne hb, lastTurns_zero, sum_empty, Nat.cast_zero, sub_zero]
    rcases hedges a b hab hb with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · subst a; subst b
      rw [he, hl i j hs]; omega
    · subst a; subst b
      rw [he, hl j i (fun t => (hs t).symm)]; omega
  · have hb' : turnsOf w b = ∅ := not_nonempty_iff_eq_empty.mp hb
    simp only [maxDefect, sup'_le_iff, mem_univ, true_implies, defect_zero, sub_nonpos]
    intro σ
    have hbundle : bundle σ (turnFn w) b = ∅ := by
      change (turnsOf w b).image (taken σ (turnFn w)) = ∅
      rw [hb', image_empty]
    simp only [hbundle, worth, sum_empty, Nat.cast_zero]
    exact Int.natCast_nonneg _

private theorem connected_degree_pos {n : ℕ} {G : SimpleGraph (Fin n)} (hc : G.Connected)
    (hn : 3 ≤ n) (a : Fin n) : ∃ b, G.Adj a b := by
  have hneighbor (b : Fin n) (hab : a ≠ b) : ∃ c, G.Adj a c := by
    obtain ⟨p⟩ := hc a b
    cases p with
    | nil => exact (hab rfl).elim
    | cons h _ => exact ⟨_, h⟩
  let b : Fin n := if a.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  apply hneighbor b
  unfold b
  split <;> intro ha <;> have hv := congrArg Fin.val ha <;> simp_all

private theorem connected_no_K2 {n : ℕ} {G : SimpleGraph (Fin n)} (hc : G.Connected)
    (hn : 3 ≤ n) : ¬ HasK2Component G := by
  rintro ⟨i, j, hij, hi, hj⟩
  have hwalk {a b : Fin n} (p : G.Walk a b) : a = i ∨ a = j → b = i ∨ b = j := by
    induction p with
    | nil => exact id
    | cons hadj p ih =>
      rintro (rfl | rfl)
      · exact ih (Or.inr (hi _ hadj))
      · exact ih (Or.inl (hj _ hadj))
  have hcard : (univ : Finset (Fin n)) ⊆ {i, j} := by
    intro a _
    obtain ⟨p⟩ := hc i a
    have hs : i = i ∨ i = j := .inl (Eq.refl i)
    simpa only [mem_insert, mem_singleton] using hwalk p hs
  have := card_le_card hcard
  simp [hij.ne] at this
  omega

private theorem universal_envy_of_exact (hex : ExactDefectFormula)
    {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ) (hm : 0 < m) :
    ((∀ v, ∃ u, G.Adj v u) →
      ((∃ w : List (Fin n), w.length = m ∧ EnvyFreeUniversal G w) ↔
        HasK2Component G ∧ (m % 4 = 0 ∨ m % 4 = 3))) ∧
    (G.Connected → 3 ≤ n → ¬ ∃ w : List (Fin n), w.length = m ∧ EnvyFreeUniversal G w) := by
  have hmain (hn : ∀ v, ∃ u, G.Adj v u) :
      (∃ w : List (Fin n), w.length = m ∧ EnvyFreeUniversal G w) ↔
        HasK2Component G ∧ (m % 4 = 0 ∨ m % 4 = 3) := by
    constructor
    · rintro ⟨w, rfl, hw⟩
      obtain ⟨i, j, hij, hi, hj, hs, he⟩ := active_K2_support hex hw hn hm
      exact ⟨⟨i, j, hij, hi, hj⟩, length_mod_four hij.ne hs he⟩
    · rintro ⟨⟨i, j, hij, hi, hj⟩, hm4⟩
      exact ⟨_, List.length_ofFn, snakePair_universal hex hij hi hj m hm4⟩
  refine ⟨hmain, ?_⟩
  intro hc hn hw
  exact connected_no_K2 hc hn ((hmain (connected_degree_pos hc hn)).mp hw).1

end AnholcerEtAl2026

namespace AnholcerEtAl2026
open Finset

theorem _root_.solution {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ) (hm : 0 < m) :
    ((∀ v, ∃ u, G.Adj v u) →
      ((∃ w : List (Fin n), w.length = m ∧ EnvyFreeUniversal G w) ↔
        HasK2Component G ∧ (m % 4 = 0 ∨ m % 4 = 3))) ∧
    (G.Connected → 3 ≤ n → ¬ ∃ w : List (Fin n), w.length = m ∧ EnvyFreeUniversal G w) := by
  exact universal_envy_of_exact AnholcerEtAl2026.exact_defect G m hm

end AnholcerEtAl2026
