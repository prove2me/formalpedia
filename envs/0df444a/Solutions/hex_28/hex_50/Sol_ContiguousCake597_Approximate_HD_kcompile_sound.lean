-- Prove2me | solution 1 for ContiguousCake597.Approximate.HD.kcompile_sound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:12:25.417807+00:00
-- url     : https://prove2.me/submissions/25c1239b-7093-402c-92e2-5820324a2f75

import Definitions.hex_82.hex_8a.Def_ContiguousCake597_Approximate_HDKC
import Theorems.hex_92.hex_06.Thm_ContiguousCake597_Approximate_threshold_gadgets

namespace ContiguousCake597.Approximate.HD

lemma kslot_some {gs : List KG} {j a : ℕ} (h : kslot gs j = some a) : j / 2 < gs.length := by
  by_contra hc
  have : gs[j / 2]? = none := List.getElem?_eq_none (by omega)
  simp [kslot, this] at h

lemma kslot_lt {gs : List KG} (hW : KNetWF gs) {j a : ℕ} (h : kslot gs j = some a) :
    a < gs.length := by
  have hk := kslot_some h
  have hw := hW (j / 2) hk
  unfold kslot at h
  rw [List.getElem?_eq_getElem hk] at h
  revert hw h
  generalize gs[j / 2] = g
  cases g <;> simp <;> (try split_ifs) <;> (try simp) <;> omega

lemma kprvAux_some {gs : List KG} {a : ℕ} : ∀ {m i : ℕ}, kprvAux gs a m = some i →
    i < m ∧ kslot gs i = some a ∧ ∀ i', i < i' → i' < m → kslot gs i' ≠ some a
  | 0, i, h => by simp [kprvAux] at h
  | m + 1, i, h => by
    unfold kprvAux at h
    split_ifs at h with hm
    · cases h; exact ⟨by omega, hm, fun i' h1 h2 => by omega⟩
    · obtain ⟨h1, h2, h3⟩ := kprvAux_some h
      refine ⟨by omega, h2, fun i' h4 h5 => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h5 with h6 | h6
      · exact h3 i' h4 h6
      · subst h6; exact hm

lemma kprvAux_none {gs : List KG} {a : ℕ} : ∀ {m : ℕ}, kprvAux gs a m = none →
    ∀ i < m, kslot gs i ≠ some a
  | 0, _, i, hi => by omega
  | m + 1, h, i, hi => by
    unfold kprvAux at h
    split_ifs at h with hm
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h6 | h6
    · exact kprvAux_none h i h6
    · subst h6; exact hm

lemma kprv_some {gs : List KG} {j j' : ℕ} (h : kprv gs j = some j') :
    ∃ a, kslot gs j = some a ∧ kslot gs j' = some a ∧ j' < j ∧
      ∀ i, j' < i → i < j → kslot gs i ≠ some a := by
  unfold kprv at h
  rcases hs : kslot gs j with _ | a
  · simp [hs] at h
  · rw [hs] at h
    obtain ⟨h1, h2, h3⟩ := kprvAux_some h
    exact ⟨a, rfl, h2, h1, h3⟩

lemma kprv_none {gs : List KG} {j a : ℕ} (hs : kslot gs j = some a) (h : kprv gs j = none) :
    ∀ i < j, kslot gs i ≠ some a := by
  unfold kprv at h
  rw [hs] at h
  exact kprvAux_none h

lemma kprv_inj {gs : List KG} {j1 j2 j : ℕ} (h1 : kprv gs j1 = some j) (h2 : kprv gs j2 = some j) :
    j1 = j2 := by
  obtain ⟨a1, s1, t1, l1, r1⟩ := kprv_some h1
  obtain ⟨a2, s2, t2, l2, r2⟩ := kprv_some h2
  have ha : a1 = a2 := by rw [t1] at t2; exact Option.some.inj t2
  subst ha
  rcases lt_trichotomy j1 j2 with h | h | h
  · exact absurd s1 (r2 j1 l1 h)
  · exact h
  · exact absurd s2 (r1 j2 l2 h)

lemma ktap_none {gs : List KG} {j a : ℕ} (hs : kslot gs j = some a) (h : kprv gs j = none) :
    ktap gs j = a := by
  simp [ktap, h, hs]

lemma ktap_some {gs : List KG} {j j' : ℕ} (h : kprv gs j = some j') : ktap gs j = kT gs j := by
  simp [ktap, h]

lemma ktap_cases {gs : List KG} (hW : KNetWF gs) {j a : ℕ} (hs : kslot gs j = some a) :
    (kprv gs j = none ∧ ktap gs j = a ∧ a < gs.length) ∨
      (∃ j', kprv gs j = some j' ∧ ktap gs j = kT gs j) := by
  rcases h : kprv gs j with _ | j'
  · exact Or.inl ⟨rfl, ktap_none hs h, kslot_lt hW hs⟩
  · exact Or.inr ⟨j', rfl, ktap_some h⟩

lemma ktap_lt {gs : List KG} (hW : KNetWF gs) {j a : ℕ} (hs : kslot gs j = some a) :
    ktap gs j < 11 * gs.length := by
  have := kslot_some hs
  rcases ktap_cases hW hs with ⟨_, h, h'⟩ | ⟨_, _, h⟩ <;> rw [h] <;> (try unfold kT) <;> omega

lemma ktap_inj {gs : List KG} (hW : KNetWF gs) {j j' a a' : ℕ} (hs : kslot gs j = some a)
    (hs' : kslot gs j' = some a') (he : ktap gs j = ktap gs j') : j = j' := by
  have hj := kslot_some hs
  have hj' := kslot_some hs'
  rcases ktap_cases hW hs with ⟨p1, e1, l1⟩ | ⟨_, p1, e1⟩ <;>
    rcases ktap_cases hW hs' with ⟨p2, e2, l2⟩ | ⟨_, p2, e2⟩ <;>
    rw [e1, e2] at he <;> (try unfold kT at he)
  · subst he
    rcases lt_trichotomy j j' with h | h | h
    · exact absurd hs (kprv_none hs' p2 j h)
    · exact h
    · exact absurd hs' (kprv_none hs p1 j' h)
  all_goals omega

lemma kin_node {gs : List KG} {k : ℕ} (hk : k < gs.length) : kin gs k = kinNode gs k := by
  simp [kin, hk]

lemma kin_G {gs : List KG} {k i : ℕ} (hk : k < gs.length) (hi : i < 6) :
    kin gs (kG gs k i) = kinG gs k i := by
  unfold kin kG
  rw [if_neg (by omega), if_pos (by omega)]
  congr 1 <;> omega

lemma kin_M {gs : List KG} {j : ℕ} (hj : j < 2 * gs.length) : kin gs (kM gs j) = kinM gs j := by
  unfold kin kM
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega)]
  congr 1; omega

lemma kin_T {gs : List KG} {j : ℕ} (hj : j < 2 * gs.length) : kin gs (kT gs j) = [kM gs j] := by
  unfold kin kT
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega)]
  simp only [kM, List.cons.injEq, and_true]; omega

end ContiguousCake597.Approximate.HD

namespace ContiguousCake597.Approximate.HD

lemma kcompile_n (gs : List KG) : (kcompile gs).n = 11 * gs.length + 1 := rfl

lemma kadj_iff (gs : List KG) (t v : Fin (kcompile gs).n) :
    (kcompile gs).adj t v = true ↔ t.val ∈ kin gs v.val := by
  simp [kcompile]

noncomputable def kZ (gs : List KG) (z : Fin (kcompile gs).n → ℝ) (v : ℕ) : ℝ :=
  if h : v < (kcompile gs).n then z ⟨v, h⟩ else 0

lemma kslot0 {gs : List KG} {k a : ℕ} {g : KG} (hg : gs[k]? = some g)
    (hga : g = .not a ∨ g = .copy a ∨ g = .purA a ∨ (∃ b, g = .nor a b ∨ g = .and a b ∨ g = .or a b)) :
    kslot gs (2 * k) = some a := by
  unfold kslot; rw [show 2 * k / 2 = k by omega, hg]
  rcases hga with h | h | h | ⟨b, h | h | h⟩ <;> subst h <;> simp

lemma kslot1 {gs : List KG} {k a b : ℕ} {g : KG} (hg : gs[k]? = some g)
    (hga : g = .nor a b ∨ g = .and a b ∨ g = .or a b) :
    kslot gs (2 * k + 1) = some b := by
  unfold kslot; rw [show (2 * k + 1) / 2 = k by omega, hg]
  have : (2 * k + 1) % 2 = 1 := by omega
  rcases hga with h | h | h <;> subst h <;> simp [this]

lemma kGlt {gs : List KG} {k i : ℕ} (hk : k < gs.length) (hi : i < 6) : kG gs k i < (kcompile gs).n := by
  rw [kcompile_n]; unfold kG; omega

lemma kNlt {gs : List KG} {k : ℕ} (hk : k < gs.length) : k < (kcompile gs).n := by
  rw [kcompile_n]; omega

lemma kTlt {gs : List KG} (hW : KNetWF gs) {j a : ℕ} (hs : kslot gs j = some a) : ktap gs j < (kcompile gs).n := by
  have := ktap_lt hW hs; rw [kcompile_n]; omega

section
variable {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ < 1/6) {gs : List KG} {z : Fin (kcompile gs).n → ℝ}
  (hz : HZTractability.IsThresholdSol κ (kcompile gs) z)
include hκ0 hκ hz

lemma w_not {u v : ℕ} (hu : u < (kcompile gs).n) (hv : v < (kcompile gs).n) (h : kin gs v = [u]) :
    (kZ gs z u ≤ κ → 1 - κ ≤ kZ gs z v) ∧ (1 - κ ≤ kZ gs z u → kZ gs z v ≤ κ) := by
  have := (threshold_gadgets κ hκ0 hκ _ z hz).1 ⟨u, hu⟩ ⟨v, hv⟩
    (fun t => by rw [kadj_iff]; simp [h, Fin.ext_iff])
  simpa [kZ, hu, hv] using this

lemma w_nor {u u' v : ℕ} (hu : u < (kcompile gs).n) (hu' : u' < (kcompile gs).n)
    (hv : v < (kcompile gs).n) (hne : u ≠ u') (h : kin gs v = [u, u']) :
    (kZ gs z u ≤ κ → kZ gs z u' ≤ κ → 1 - κ ≤ kZ gs z v) ∧
      (1 - κ ≤ kZ gs z u ∨ 1 - κ ≤ kZ gs z u' → kZ gs z v ≤ κ) := by
  have := (threshold_gadgets κ hκ0 hκ _ z hz).2.1 ⟨u, hu⟩ ⟨u', hu'⟩ ⟨v, hv⟩
    (by simp [Fin.ext_iff, hne]) (fun t => by rw [kadj_iff]; simp [h, Fin.ext_iff])
  simpa [kZ, hu, hu', hv] using this

lemma w_one {v : ℕ} (hv : v < (kcompile gs).n) (h : kin gs v = []) : 1 - κ ≤ kZ gs z v := by
  have e : Finset.univ.filter (fun u => (kcompile gs).adj u ⟨v, hv⟩ = true) = ∅ := by
    ext t; simp [kadj_iff, h]
  have := (hz.2 ⟨v, hv⟩).2 (by rw [e]; simp; linarith)
  simpa [kZ, hv] using this

lemma w_pur {u a b d c v w : ℕ} (hu : u < (kcompile gs).n) (ha : a < (kcompile gs).n)
    (hb : b < (kcompile gs).n) (hd : d < (kcompile gs).n) (hc : c < (kcompile gs).n)
    (hv : v < (kcompile gs).n) (hw : w < (kcompile gs).n) (hne : u ≠ b)
    (ea : kin gs a = [u]) (eb : kin gs b = [a]) (ed : kin gs d = [b]) (ew : kin gs w = [d])
    (ec : kin gs c = [u, b]) (ev : kin gs v = [c]) :
    (kZ gs z u ≤ κ → kZ gs z v ≤ κ ∧ kZ gs z w ≤ κ) ∧
      (1 - κ ≤ kZ gs z u → 1 - κ ≤ kZ gs z v ∧ 1 - κ ≤ kZ gs z w) ∧
      ((kZ gs z v ≤ κ ∨ 1 - κ ≤ kZ gs z v) ∨ (kZ gs z w ≤ κ ∨ 1 - κ ≤ kZ gs z w)) := by
  have := (threshold_gadgets κ hκ0 hκ _ z hz).2.2 ⟨u, hu⟩ ⟨a, ha⟩ ⟨b, hb⟩ ⟨d, hd⟩ ⟨c, hc⟩
    ⟨v, hv⟩ ⟨w, hw⟩ (by simp [Fin.ext_iff, hne])
    (fun t => by rw [kadj_iff]; simp [ea, Fin.ext_iff])
    (fun t => by rw [kadj_iff]; simp [eb, Fin.ext_iff])
    (fun t => by rw [kadj_iff]; simp [ed, Fin.ext_iff])
    (fun t => by rw [kadj_iff]; simp [ew, Fin.ext_iff])
    (fun t => by rw [kadj_iff]; simp [ec, Fin.ext_iff])
    (fun t => by rw [kadj_iff]; simp [ev, Fin.ext_iff])
  simpa [kZ, hu, ha, hb, hd, hc, hv, hw] using this

lemma w_tap (hW : KNetWF gs) : ∀ j a, kslot gs j = some a →
    (kZ gs z a ≤ κ → kZ gs z (ktap gs j) ≤ κ) ∧
      (1 - κ ≤ kZ gs z a → 1 - κ ≤ kZ gs z (ktap gs j)) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro a hs
    have hj := kslot_some hs
    rcases ktap_cases hW hs with ⟨_, e, _⟩ | ⟨j', p, e⟩
    · rw [e]; exact ⟨id, id⟩
    · obtain ⟨a', s1, s2, l, _⟩ := kprv_some p
      rw [hs] at s1; cases s1
      have ih' := ih j' l a s2
      have hj' := kslot_some s2
      have h1 := w_not hκ0 hκ hz (u := ktap gs j') (v := kM gs j)
        (by have := ktap_lt hW s2; rw [kcompile_n]; omega)
        (by rw [kcompile_n]; unfold kM; omega)
        (by rw [kin_M (by omega)]; simp [kinM, p])
      have h2 := w_not hκ0 hκ hz (u := kM gs j) (v := kT gs j)
        (by rw [kcompile_n]; unfold kM; omega)
        (by rw [kcompile_n]; unfold kT; omega)
        (kin_T (by omega))
      rw [e]
      have hk6 : κ < 1 - κ := by linarith
      constructor
      · intro h; exact h2.2 (h1.1 (ih'.1 h))
      · intro h; exact h2.1 (h1.2 (ih'.2 h))

lemma g_one {k : ℕ} (hk : k < gs.length) (hg : gs[k]? = some .one) : 1 - κ ≤ kZ gs z k :=
  w_one hκ0 hκ hz (kNlt hk) (by rw [kin_node hk]; simp [kinNode, hg])

lemma g_not (hW : KNetWF gs) {k a : ℕ} (hk : k < gs.length) (hg : gs[k]? = some (.not a)) :
    (kZ gs z a ≤ κ → 1 - κ ≤ kZ gs z k) ∧ (1 - κ ≤ kZ gs z a → kZ gs z k ≤ κ) := by
  have hs := kslot0 hg (Or.inl rfl)
  have t := w_tap hκ0 hκ hz hW _ _ hs
  have h1 := w_not hκ0 hκ hz (kTlt hW hs) (kNlt hk) (by rw [kin_node hk]; simp [kinNode, hg])
  exact ⟨fun h => h1.1 (t.1 h), fun h => h1.2 (t.2 h)⟩

lemma g_copy (hW : KNetWF gs) {k a : ℕ} (hk : k < gs.length) (hg : gs[k]? = some (.copy a)) :
    (kZ gs z a ≤ κ → kZ gs z k ≤ κ) ∧ (1 - κ ≤ kZ gs z a → 1 - κ ≤ kZ gs z k) := by
  have hs := kslot0 hg (Or.inr (Or.inl rfl))
  have t := w_tap hκ0 hκ hz hW _ _ hs
  have h1 := w_not hκ0 hκ hz (kTlt hW hs) (kGlt hk (i := 0) (by norm_num))
    (by rw [kin_G hk (by norm_num)]; simp [kinG, hg])
  have h2 := w_not hκ0 hκ hz (kGlt hk (i := 0) (by norm_num)) (kNlt hk)
    (by rw [kin_node hk]; simp [kinNode, hg])
  exact ⟨fun h => h2.2 (h1.1 (t.1 h)), fun h => h2.1 (h1.2 (t.2 h))⟩

lemma g_nor (hW : KNetWF gs) {k a b : ℕ} (hk : k < gs.length) (hg : gs[k]? = some (.nor a b)) :
    (kZ gs z a ≤ κ → kZ gs z b ≤ κ → 1 - κ ≤ kZ gs z k) ∧
      (1 - κ ≤ kZ gs z a ∨ 1 - κ ≤ kZ gs z b → kZ gs z k ≤ κ) := by
  have hs := kslot0 hg (Or.inr (Or.inr (Or.inr ⟨b, Or.inl rfl⟩)))
  have hs' := kslot1 hg (Or.inl rfl)
  have t := w_tap hκ0 hκ hz hW _ _ hs
  have t' := w_tap hκ0 hκ hz hW _ _ hs'
  have hne : ktap gs (2 * k) ≠ ktap gs (2 * k + 1) := fun e => by
    have := ktap_inj hW hs hs' e; omega
  have h1 := w_nor hκ0 hκ hz (kTlt hW hs) (kTlt hW hs') (kNlt hk) hne
    (by rw [kin_node hk]; simp [kinNode, hg])
  refine ⟨fun h h' => h1.1 (t.1 h) (t'.1 h'), fun h => h1.2 ?_⟩
  rcases h with h | h
  · exact Or.inl (t.2 h)
  · exact Or.inr (t'.2 h)

lemma g_and (hW : KNetWF gs) {k a b : ℕ} (hk : k < gs.length) (hg : gs[k]? = some (.and a b)) :
    (1 - κ ≤ kZ gs z a → 1 - κ ≤ kZ gs z b → 1 - κ ≤ kZ gs z k) ∧
      (kZ gs z a ≤ κ ∨ kZ gs z b ≤ κ → kZ gs z k ≤ κ) := by
  have hs := kslot0 hg (Or.inr (Or.inr (Or.inr ⟨b, Or.inr (Or.inl rfl)⟩)))
  have hs' := kslot1 hg (Or.inr (Or.inl rfl))
  have t := w_tap hκ0 hκ hz hW _ _ hs
  have t' := w_tap hκ0 hκ hz hW _ _ hs'
  have h0 := w_not hκ0 hκ hz (kTlt hW hs) (kGlt hk (i := 0) (by norm_num))
    (by rw [kin_G hk (by norm_num)]; simp [kinG, hg])
  have h2 := w_not hκ0 hκ hz (kTlt hW hs') (kGlt hk (i := 2) (by norm_num))
    (by rw [kin_G hk (by norm_num)]; simp [kinG, hg])
  have hne : kG gs k 0 ≠ kG gs k 2 := by unfold kG; omega
  have h1 := w_nor hκ0 hκ hz (kGlt hk (i := 0) (by norm_num)) (kGlt hk (i := 2) (by norm_num))
    (kNlt hk) hne (by rw [kin_node hk]; simp [kinNode, hg])
  refine ⟨fun h h' => h1.1 (h0.2 (t.2 h)) (h2.2 (t'.2 h')), fun h => h1.2 ?_⟩
  rcases h with h | h
  · exact Or.inl (h0.1 (t.1 h))
  · exact Or.inr (h2.1 (t'.1 h))

lemma g_or (hW : KNetWF gs) {k a b : ℕ} (hk : k < gs.length) (hg : gs[k]? = some (.or a b)) :
    (kZ gs z a ≤ κ → kZ gs z b ≤ κ → kZ gs z k ≤ κ) ∧
      (1 - κ ≤ kZ gs z a ∨ 1 - κ ≤ kZ gs z b → 1 - κ ≤ kZ gs z k) := by
  have hs := kslot0 hg (Or.inr (Or.inr (Or.inr ⟨b, Or.inr (Or.inr rfl)⟩)))
  have hs' := kslot1 hg (Or.inr (Or.inr rfl))
  have t := w_tap hκ0 hκ hz hW _ _ hs
  have t' := w_tap hκ0 hκ hz hW _ _ hs'
  have hne : ktap gs (2 * k) ≠ ktap gs (2 * k + 1) := fun e => by
    have := ktap_inj hW hs hs' e; omega
  have h1 := w_nor hκ0 hκ hz (kTlt hW hs) (kTlt hW hs') (kGlt hk (i := 0) (by norm_num)) hne
    (by rw [kin_G hk (by norm_num)]; simp [kinG, hg])
  have h2 := w_not hκ0 hκ hz (kGlt hk (i := 0) (by norm_num)) (kNlt hk)
    (by rw [kin_node hk]; simp [kinNode, hg])
  refine ⟨fun h h' => h2.2 (h1.1 (t.1 h) (t'.1 h')), fun h => h2.1 (h1.2 ?_)⟩
  rcases h with h | h
  · exact Or.inl (t.2 h)
  · exact Or.inr (t'.2 h)

lemma g_pur (hW : KNetWF gs) {k a : ℕ} (hk : k + 1 < gs.length) (hg : gs[k]? = some (.purA a))
    (hg1 : gs[k + 1]? = some (.purB a)) :
    (kZ gs z a ≤ κ → kZ gs z (k + 1) ≤ κ ∧ kZ gs z k ≤ κ) ∧
      (1 - κ ≤ kZ gs z a → 1 - κ ≤ kZ gs z (k + 1) ∧ 1 - κ ≤ kZ gs z k) ∧
      ((kZ gs z (k + 1) ≤ κ ∨ 1 - κ ≤ kZ gs z (k + 1)) ∨ (kZ gs z k ≤ κ ∨ 1 - κ ≤ kZ gs z k)) := by
  have hk' : k < gs.length := by omega
  have hs := kslot0 hg (Or.inr (Or.inr (Or.inl rfl)))
  have t := w_tap hκ0 hκ hz hW _ _ hs
  have h0 := w_not hκ0 hκ hz (kTlt hW hs) (kGlt hk' (i := 0) (by norm_num))
    (by rw [kin_G hk' (by norm_num)]; simp [kinG, hg])
  have h1 := w_not hκ0 hκ hz (kGlt hk' (i := 0) (by norm_num)) (kGlt hk' (i := 1) (by norm_num))
    (by rw [kin_G hk' (by norm_num)]; simp [kinG, hg])
  have hne : kG gs k 1 ≠ kG gs k 3 := by unfold kG; omega
  have P := w_pur hκ0 hκ hz (kGlt hk' (i := 1) (by norm_num)) (kGlt hk' (i := 2) (by norm_num))
    (kGlt hk' (i := 3) (by norm_num)) (kGlt hk' (i := 4) (by norm_num))
    (kGlt hk' (i := 5) (by norm_num)) (kNlt hk) (kNlt hk') hne
    (by rw [kin_G hk' (by norm_num)]; simp [kinG, hg])
    (by rw [kin_G hk' (by norm_num)]; simp [kinG, hg])
    (by rw [kin_G hk' (by norm_num)]; simp [kinG, hg])
    (by rw [kin_node hk']; simp [kinNode, hg])
    (by rw [kin_G hk' (by norm_num)]; simp [kinG, hg])
    (by rw [kin_node hk]; simp [kinNode, hg1])
  exact ⟨fun h => P.1 (h1.2 (h0.1 (t.1 h))), fun h => P.2.1 (h1.1 (h0.2 (t.2 h))), P.2.2⟩

end

end ContiguousCake597.Approximate.HD

namespace ContiguousCake597.Approximate.HD

lemma dec_f (κ r : ℝ) : dec κ r = some false ↔ r ≤ κ := by
  unfold dec; split_ifs with h1 h2 <;> simp [h1]

lemma dec_t {κ : ℝ} (hk6 : κ < 1 - κ) (r : ℝ) : dec κ r = some true ↔ 1 - κ ≤ r := by
  unfold dec; split_ifs with h1 h2
  · simp only [Option.some.injEq, Bool.false_eq_true, false_iff, not_le]; linarith
  · simp [h2]
  · simp [h2]

lemma dec_s {κ : ℝ} (r : ℝ) : (dec κ r).isSome ↔ (r ≤ κ ∨ 1 - κ ≤ r) := by
  unfold dec; split_ifs <;> simp_all

lemma kidx_eq (gs : List KG) (z : Fin (kcompile gs).n → ℝ) {k : ℕ} (hk : k < gs.length) :
    z (kidx gs k) = kZ gs z k := by
  have h : k < (kcompile gs).n := kNlt hk
  simp only [kZ, h, dif_pos]
  congr 1; ext; simp only [kidx]; omega

theorem kcompile_sound (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ : κ < 1/6) (gs : List KG) (h : KNetWF gs)
    (z : Fin (kcompile gs).n → ℝ) (hz : HZTractability.IsThresholdSol κ (kcompile gs) z) :
    KSat gs (fun k => dec κ (z (kidx gs k))) := by
  intro k hk
  have hk6 : κ < 1 - κ := by linarith
  have X : ∀ a < gs.length, dec κ (z (kidx gs a)) = dec κ (kZ gs z a) :=
    fun a ha => by rw [kidx_eq gs z ha]
  have hw := h k hk
  have hg : gs[k]? = some gs[k] := List.getElem?_eq_getElem hk
  revert hw hg
  generalize gs[k] = g
  intro hw hg
  cases g with
  | one =>
    simp only [KG.Sat]; rw [X k hk, dec_t hk6]; exact g_one hκ0 hκ hz hk hg
  | not a =>
    have ha : a < gs.length := hw
    have G := g_not hκ0 hκ hz h hk hg
    simp only [KG.Sat]; rw [X k hk, X a ha]
    intro b hb; cases b
    · rw [dec_f] at hb; rw [Bool.not_false, dec_t hk6]; exact G.1 hb
    · rw [dec_t hk6] at hb; rw [Bool.not_true, dec_f]; exact G.2 hb
  | copy a =>
    have ha : a < gs.length := hw
    have G := g_copy hκ0 hκ hz h hk hg
    simp only [KG.Sat]; rw [X k hk, X a ha]
    intro b hb; cases b
    · rw [dec_f] at hb ⊢; exact G.1 hb
    · rw [dec_t hk6] at hb ⊢; exact G.2 hb
  | nor a b =>
    obtain ⟨ha, hb, _⟩ : a < gs.length ∧ b < gs.length ∧ a ≠ b := hw
    have G := g_nor hκ0 hκ hz h hk hg
    simp only [KG.Sat]; rw [X k hk, X a ha, X b hb, dec_f, dec_f, dec_t hk6, dec_t hk6, dec_t hk6,
      dec_f]
    exact G
  | and a b =>
    obtain ⟨ha, hb⟩ : a < gs.length ∧ b < gs.length := hw
    have G := g_and hκ0 hκ hz h hk hg
    simp only [KG.Sat]; rw [X k hk, X a ha, X b hb, dec_f, dec_f, dec_t hk6, dec_t hk6, dec_t hk6,
      dec_f]
    exact G
  | or a b =>
    obtain ⟨ha, hb⟩ : a < gs.length ∧ b < gs.length := hw
    have G := g_or hκ0 hκ hz h hk hg
    simp only [KG.Sat]; rw [X k hk, X a ha, X b hb, dec_f, dec_f, dec_t hk6, dec_t hk6, dec_t hk6,
      dec_f]
    exact G
  | purA a =>
    obtain ⟨ha, hg1⟩ : a < gs.length ∧ gs[k+1]? = some (.purB a) := hw
    have hk1 : k + 1 < gs.length := by
      by_contra hc; rw [List.getElem?_eq_none (by omega)] at hg1; cases hg1
    have G := g_pur hκ0 hκ hz h hk1 hg hg1
    simp only [KG.Sat]; rw [X k hk, X a ha, X (k + 1) hk1, dec_s, dec_s]
    refine ⟨fun b hb => ?_, by tauto⟩
    cases b
    · rw [dec_f] at hb ⊢; rw [dec_f]; exact (G.1 hb).symm
    · rw [dec_t hk6] at hb ⊢; rw [dec_t hk6]; exact (G.2.1 hb).symm
  | purB a =>
    obtain ⟨ha, hk1, hg1⟩ : a < gs.length ∧ 1 ≤ k ∧ gs[k-1]? = some (.purA a) := hw
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hg1
    have G := g_pur hκ0 hκ hz h hk hg1 hg
    simp only [KG.Sat]; rw [X (k' + 1) hk, X a ha]
    intro b hb; cases b
    · rw [dec_f] at hb ⊢; exact (G.1 hb).1
    · rw [dec_t hk6] at hb ⊢; exact (G.2.1 hb).1

end ContiguousCake597.Approximate.HD

namespace ContiguousCake597.Approximate.HD

def kcons (gs : List KG) (j : ℕ) : ℕ :=
  match gs[j / 2]? with
  | some (.not _) => j / 2
  | some (.nor _ _) => j / 2
  | some (.and _ _) => if j % 2 = 0 then kG gs (j / 2) 0 else kG gs (j / 2) 2
  | _ => kG gs (j / 2) 0

lemma kin_len (gs : List KG) (v : ℕ) : (kin gs v).length ≤ 2 := by
  dsimp only [kin]
  split_ifs
  · unfold kinNode; split <;> (try split_ifs) <;> simp
  · unfold kinG; split <;> (try split_ifs) <;> simp
  · unfold kinM; split <;> simp
  · simp
  · simp

lemma kin_big {gs : List KG} {v : ℕ} (hv : 11 * gs.length ≤ v) : kin gs v = [] := by
  unfold kin; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

lemma edge_cls {gs : List KG} {u v : ℕ} (h : u ∈ kin gs v) :
    (∃ j a, kslot gs j = some a ∧ u = ktap gs j ∧ v = kcons gs j) ∨
    (∃ j j', kprv gs j = some j' ∧ u = ktap gs j' ∧ v = kM gs j) ∨
    (∃ j, j < 2 * gs.length ∧ u = kM gs j ∧ v = kT gs j) ∨
    (∃ k, k < gs.length ∧ ((u = kG gs k 0 ∧ (v = k ∨ v = kG gs k 1)) ∨
      (u = kG gs k 1 ∧ (v = kG gs k 2 ∨ v = kG gs k 5)) ∨
      (u = kG gs k 2 ∧ (v = kG gs k 3 ∨ v = k)) ∨
      (u = kG gs k 3 ∧ (v = kG gs k 4 ∨ v = kG gs k 5)) ∨
      (u = kG gs k 4 ∧ v = k) ∨ (u = kG gs k 5 ∧ v = k + 1))) := by
  by_cases hv1 : v < gs.length
  · rw [kin_node hv1] at h
    unfold kinNode at h
    rcases hg : gs[v]? with _ | g
    · simp [hg] at h
    cases g with
    | one => simp [hg] at h
    | not a =>
      simp [hg] at h
      exact Or.inl ⟨2 * v, a, kslot0 hg (Or.inl rfl), h, by
        simp [kcons, show 2 * v / 2 = v by omega, hg]⟩
    | copy a =>
      simp [hg] at h
      exact Or.inr (Or.inr (Or.inr ⟨v, hv1, Or.inl ⟨h, Or.inl rfl⟩⟩))
    | nor a b =>
      simp [hg] at h
      rcases h with h | h
      · exact Or.inl ⟨2 * v, a, kslot0 hg (Or.inr (Or.inr (Or.inr ⟨b, Or.inl rfl⟩))), h, by
          simp [kcons, show 2 * v / 2 = v by omega, hg]⟩
      · exact Or.inl ⟨2 * v + 1, b, kslot1 hg (Or.inl rfl), h, by
          simp [kcons, show (2 * v + 1) / 2 = v by omega, hg]⟩
    | and a b =>
      simp [hg] at h
      rcases h with h | h
      · exact Or.inr (Or.inr (Or.inr ⟨v, hv1, Or.inl ⟨h, Or.inl rfl⟩⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨v, hv1, Or.inr (Or.inr (Or.inl ⟨h, Or.inr rfl⟩))⟩))
    | or a b =>
      simp [hg] at h
      exact Or.inr (Or.inr (Or.inr ⟨v, hv1, Or.inl ⟨h, Or.inl rfl⟩⟩))
    | purA a =>
      simp [hg] at h
      exact Or.inr (Or.inr (Or.inr ⟨v, hv1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, rfl⟩))))⟩))
    | purB a =>
      simp [hg] at h
      obtain ⟨h1, h⟩ := h
      exact Or.inr (Or.inr (Or.inr ⟨v - 1, by omega,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, by omega⟩))))⟩))
  by_cases hv2 : v < 7 * gs.length
  · have hk : (v - gs.length) / 6 < gs.length := by omega
    have hi : (v - gs.length) % 6 < 6 := Nat.mod_lt _ (by norm_num)
    have hv : v = kG gs ((v - gs.length) / 6) ((v - gs.length) % 6) := by unfold kG; omega
    generalize (v - gs.length) / 6 = k at hk hv
    generalize (v - gs.length) % 6 = i at hi hv
    subst hv
    rw [kin_G hk hi] at h
    unfold kinG at h
    rcases hg : gs[k]? with _ | g
    · simp [hg] at h
    cases g with
    | copy a =>
      simp [hg] at h
      obtain ⟨rfl, h⟩ := h
      exact Or.inl ⟨2 * k, a, kslot0 hg (Or.inr (Or.inl rfl)), h, by
        simp [kcons, show 2 * k / 2 = k by omega, hg]⟩
    | and a b =>
      simp [hg] at h
      split_ifs at h with h0 h2
      · subst h0; simp at h
        exact Or.inl ⟨2 * k, a, kslot0 hg (Or.inr (Or.inr (Or.inr ⟨b, Or.inr (Or.inl rfl)⟩))), h,
          by simp [kcons, show 2 * k / 2 = k by omega, hg]⟩
      · subst h2; simp at h
        exact Or.inl ⟨2 * k + 1, b, kslot1 hg (Or.inr (Or.inl rfl)), h, by
          simp [kcons, show (2 * k + 1) / 2 = k by omega, hg, show (2 * k + 1) % 2 = 1 by omega]⟩
      · simp at h
    | or a b =>
      simp [hg] at h
      obtain ⟨rfl, h⟩ := h
      rcases h with h | h
      · exact Or.inl ⟨2 * k, a, kslot0 hg (Or.inr (Or.inr (Or.inr ⟨b, Or.inr (Or.inr rfl)⟩))), h,
          by simp [kcons, show 2 * k / 2 = k by omega, hg]⟩
      · exact Or.inl ⟨2 * k + 1, b, kslot1 hg (Or.inr (Or.inr rfl)), h, by
          simp [kcons, show (2 * k + 1) / 2 = k by omega, hg]⟩
    | purA a =>
      simp [hg] at h
      split_ifs at h with h0 h1 h2 h3 h4 h5 <;> simp at h
      · subst h0
        exact Or.inl ⟨2 * k, a, kslot0 hg (Or.inr (Or.inr (Or.inl rfl))), h, by
          simp [kcons, show 2 * k / 2 = k by omega, hg]⟩
      · subst h1; exact Or.inr (Or.inr (Or.inr ⟨k, hk, Or.inl ⟨h, Or.inr rfl⟩⟩))
      · subst h2; exact Or.inr (Or.inr (Or.inr ⟨k, hk, Or.inr (Or.inl ⟨h, Or.inl rfl⟩)⟩))
      · subst h3
        exact Or.inr (Or.inr (Or.inr ⟨k, hk, Or.inr (Or.inr (Or.inl ⟨h, Or.inl rfl⟩))⟩))
      · subst h4
        exact Or.inr (Or.inr (Or.inr ⟨k, hk, Or.inr (Or.inr (Or.inr (Or.inl ⟨h, Or.inl rfl⟩)))⟩))
      · subst h5
        rcases h with h | h
        · exact Or.inr (Or.inr (Or.inr ⟨k, hk, Or.inr (Or.inl ⟨h, Or.inr rfl⟩)⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨k, hk,
            Or.inr (Or.inr (Or.inr (Or.inl ⟨h, Or.inr rfl⟩)))⟩))
    | _ => simp [hg] at h
  by_cases hv3 : v < 11 * gs.length
  · have hj : (v - 7 * gs.length) / 2 < 2 * gs.length := by omega
    rcases Nat.mod_two_eq_zero_or_one (v - 7 * gs.length) with hp | hp
    · have hv : v = kM gs ((v - 7 * gs.length) / 2) := by unfold kM; omega
      generalize (v - 7 * gs.length) / 2 = j at hj hv
      subst hv
      rw [kin_M hj] at h
      unfold kinM at h
      rcases hp' : kprv gs j with _ | j'
      · simp [hp'] at h
      · simp [hp'] at h
        exact Or.inr (Or.inl ⟨j, j', hp', h, rfl⟩)
    · have hv : v = kT gs ((v - 7 * gs.length) / 2) := by unfold kT; omega
      generalize (v - 7 * gs.length) / 2 = j at hj hv
      subst hv
      rw [kin_T hj] at h
      simp at h
      exact Or.inr (Or.inr (Or.inl ⟨j, hj, h, rfl⟩))
  · rw [kin_big (by omega)] at h; simp at h

end ContiguousCake597.Approximate.HD

namespace ContiguousCake597.Approximate.HD

lemma ktap_ne_M {gs : List KG} (hW : KNetWF gs) {j a j' : ℕ} (hs : kslot gs j = some a) :
    ktap gs j ≠ kM gs j' := by
  rcases ktap_cases hW hs with ⟨_, e, l⟩ | ⟨_, _, e⟩ <;> rw [e] <;> (try unfold kT) <;> unfold kM <;>
    omega

lemma ktap_ne_G {gs : List KG} (hW : KNetWF gs) {j a k i : ℕ} (hs : kslot gs j = some a)
    (hk : k < gs.length) (hi : i < 6) : ktap gs j ≠ kG gs k i := by
  rcases ktap_cases hW hs with ⟨_, e, l⟩ | ⟨_, _, e⟩ <;> rw [e] <;> (try unfold kT) <;> unfold kG <;>
    omega

lemma kM_ne_G {gs : List KG} {j k i : ℕ} (hk : k < gs.length) (hi : i < 6) : kM gs j ≠ kG gs k i := by
  unfold kM kG; omega

lemma out_two {gs : List KG} (hW : KNetWF gs) (u : ℕ) :
    ∃ p q : ℕ, ∀ v, u ∈ kin gs v → v = p ∨ v = q := by
  by_cases hA : ∃ j a, kslot gs j = some a ∧ u = ktap gs j
  · obtain ⟨j, a, hs, rfl⟩ := hA
    have key : ∀ v, ktap gs j ∈ kin gs v → v = kcons gs j ∨ ∃ j'', kprv gs j'' = some j ∧ v = kM gs j'' := by
      intro v hv
      rcases edge_cls hv with ⟨j1, a1, hs1, e, rfl⟩ | ⟨j2, j', hp, e, rfl⟩ | ⟨j3, _, e, rfl⟩ |
          ⟨k, hk, H⟩
      · have := ktap_inj hW hs hs1 e; subst this; exact Or.inl rfl
      · obtain ⟨a', _, s', _⟩ := kprv_some hp
        have := ktap_inj hW hs s' e; subst this; exact Or.inr ⟨j2, hp, rfl⟩
      · exact absurd e (ktap_ne_M hW hs)
      · exfalso
        rcases H with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;>
          exact ktap_ne_G hW hs hk (by norm_num) e
    by_cases hN : ∃ j'', kprv gs j'' = some j
    · obtain ⟨j'', hj''⟩ := hN
      refine ⟨kcons gs j, kM gs j'', fun v hv => ?_⟩
      rcases key v hv with e | ⟨j2, hp, e⟩
      · exact Or.inl e
      · rw [kprv_inj hp hj''] at e; exact Or.inr e
    · refine ⟨kcons gs j, kcons gs j, fun v hv => ?_⟩
      rcases key v hv with e | ⟨j2, hp, e⟩
      · exact Or.inl e
      · exact absurd ⟨j2, hp⟩ hN
  by_cases hB : ∃ j, j < 2 * gs.length ∧ u = kM gs j
  · obtain ⟨j, hj, rfl⟩ := hB
    refine ⟨kT gs j, kT gs j, fun v hv => ?_⟩
    rcases edge_cls hv with ⟨j1, a1, hs1, e, rfl⟩ | ⟨j2, j', hp, e, rfl⟩ | ⟨j3, _, e, rfl⟩ |
        ⟨k, hk, H⟩
    · exact absurd e.symm (ktap_ne_M hW hs1)
    · obtain ⟨a', _, s', _⟩ := kprv_some hp
      exact absurd e.symm (ktap_ne_M hW s')
    · left; unfold kM at e; unfold kT; omega
    · exfalso
      rcases H with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;>
        exact kM_ne_G hk (by norm_num) e
  by_cases hC : ∃ k, k < gs.length ∧ ∃ i, i < 6 ∧ u = kG gs k i
  · obtain ⟨k, hk, i, hi, rfl⟩ := hC
    refine ⟨[k, kG gs k 2, kG gs k 3, kG gs k 4, k, k + 1].getD i 0,
      [kG gs k 1, kG gs k 5, k, kG gs k 5, k, k + 1].getD i 0, fun v hv => ?_⟩
    rcases edge_cls hv with ⟨j1, a1, hs1, e, rfl⟩ | ⟨j2, j', hp, e, rfl⟩ | ⟨j3, _, e, rfl⟩ |
        ⟨k', hk', H⟩
    · exact absurd e.symm (ktap_ne_G hW hs1 hk hi)
    · obtain ⟨a', _, s', _⟩ := kprv_some hp
      exact absurd e.symm (ktap_ne_G hW s' hk hi)
    · exact absurd e.symm (kM_ne_G hk hi)
    · interval_cases i <;>
        rcases H with ⟨e, h | h⟩ | ⟨e, h | h⟩ | ⟨e, h | h⟩ | ⟨e, h | h⟩ | ⟨e, h⟩ | ⟨e, h⟩ <;>
        simp only [List.getD_cons_zero, List.getD_cons_succ] <;> unfold kG at * <;> omega
  · refine ⟨0, 0, fun v hv => ?_⟩
    exfalso
    rcases edge_cls hv with ⟨j1, a1, hs1, e, rfl⟩ | ⟨j2, j', hp, e, rfl⟩ | ⟨j3, hj3, e, rfl⟩ |
        ⟨k', hk', H⟩
    · exact hA ⟨j1, a1, hs1, e⟩
    · obtain ⟨a', _, s', _⟩ := kprv_some hp
      exact hA ⟨j', a', s', e⟩
    · exact hB ⟨j3, hj3, e⟩
    · rcases H with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;>
        exact hC ⟨k', hk', _, by norm_num, e⟩

theorem kcompile_deg (gs : List KG) (h : KNetWF gs) (hne : gs ≠ []) :
    1 ≤ (kcompile gs).n ∧ ∀ v, (kcompile gs).indeg v ≤ 2 ∧ (kcompile gs).outdeg v ≤ 2 := by
  refine ⟨by rw [kcompile_n]; omega, fun v => ⟨?_, ?_⟩⟩
  · unfold HZTractability.ThrGraph.indeg
    calc _ ≤ (kin gs v.val).toFinset.card :=
          Finset.card_le_card_of_injOn Fin.val
            (by intro u hu; simp only [Finset.coe_filter, Finset.mem_univ, true_and,
                  Set.mem_ofPred_eq] at hu; simpa [kadj_iff] using hu)
            Fin.val_injective.injOn
      _ ≤ (kin gs v.val).length := List.toFinset_card_le _
      _ ≤ 2 := kin_len gs v.val
  · obtain ⟨p, q, H⟩ := out_two h v.val
    unfold HZTractability.ThrGraph.outdeg
    calc _ ≤ ({p, q} : Finset ℕ).card :=
          Finset.card_le_card_of_injOn Fin.val
            (by
              intro t ht
              simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ht
              rcases H _ ((kadj_iff gs v t).1 ht) with e | e <;> simp [e])
            Fin.val_injective.injOn
      _ ≤ 2 := Finset.card_le_two

end ContiguousCake597.Approximate.HD

open ContiguousCake597.Approximate.HD in
theorem solution (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ : κ < 1/6) (gs : List KG) (h : KNetWF gs)
    (z : Fin (kcompile gs).n → ℝ) (hz : HZTractability.IsThresholdSol κ (kcompile gs) z) :
    KSat gs (fun k => dec κ (z (kidx gs k))) :=
  kcompile_sound κ hκ0 hκ gs h z hz
