-- Prove2me | solution 1 for BeyondLowerQuota.proposition_22_uqer_no_ejr_subset
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T01:58:03.432881+00:00
-- url     : https://prove2.me/submissions/154337a5-4a26-4a04-b9b7-819aa5217597

import Definitions.hex_f9.hex_89.Def_BeyondLowerQuota_EliminationRules
open BeyondLowerQuota
namespace BLQ_P2122
variable {V C : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
variable (E : Election V C)
set_option linter.unusedSectionVars false
theorem card_V_pos (E : Election V C) : 0 < Fintype.card V := by
  have h1 := E.k_le_card; have h2 := E.one_le_k
  obtain ⟨c⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card C by omega)
  obtain ⟨i, -⟩ := E.supported c
  exact Fintype.card_pos_iff.mpr ⟨i⟩
theorem floor_quota (N' : Finset V) :
    ⌊E.quota N'⌋ = ((E.k * N'.card / Fintype.card V : ℕ) : ℤ) := by
  unfold Election.quota
  rw [← Nat.cast_mul, ← Int.natCast_floor_eq_floor (by positivity), Nat.floor_div_eq_div]
def S (W : Finset C) (d : C) (ℓ : ℕ) : Finset V :=
  (E.supporters d).filter (fun i => E.sat W i < ℓ)
def TV (W : Finset C) (d : C) (ℓ : ℕ) : Prop :=
  d ∉ W ∧ 0 < (S E W d ℓ).card ∧ ℓ * Fintype.card V ≤ E.k * (S E W d ℓ).card
theorem tv_viol {W : Finset C} {d : C} {ℓ : ℕ} (h : TV E W d ℓ) :
    E.IsEJRViolation W d (S E W d ℓ) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, Finset.filter_subset _ _, Finset.card_pos.mp h2, fun i hi => ?_⟩
  rw [floor_quota]
  have hi' := (Finset.mem_filter.mp hi).2
  have : ℓ ≤ E.k * (S E W d ℓ).card / Fintype.card V :=
    (Nat.le_div_iff_mul_le (card_V_pos E)).mpr h3
  exact_mod_cast (lt_of_lt_of_le hi' this)
theorem viol_tv {W : Finset C} {d : C} {N' : Finset V} (h : E.IsEJRViolation W d N') :
    ∃ ℓ, ℓ ≤ E.k ∧ TV E W d ℓ ∧ N'.card ≤ (S E W d ℓ).card := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  set ℓ := E.k * N'.card / Fintype.card V with hℓ
  have hsub : N' ⊆ S E W d ℓ := by
    intro i hi
    refine Finset.mem_filter.mpr ⟨h2 hi, ?_⟩
    have := h4 i hi
    rw [floor_quota] at this
    exact_mod_cast this
  have hc := Finset.card_le_card hsub
  have hpos := card_V_pos E
  refine ⟨ℓ, ?_, ⟨h1, lt_of_lt_of_le h3.card_pos hc, ?_⟩, hc⟩
  · have : N'.card ≤ Fintype.card V := Finset.card_le_univ _
    calc ℓ ≤ E.k * Fintype.card V / Fintype.card V := Nat.div_le_div_right (Nat.mul_le_mul_left _ this)
      _ = E.k := Nat.mul_div_cancel _ hpos
  · calc ℓ * Fintype.card V ≤ E.k * N'.card := Nat.div_mul_le_self _ _
      _ ≤ E.k * (S E W d ℓ).card := Nat.mul_le_mul_left _ hc
theorem ejr_of {W : Finset C} (h : ∀ d ℓ, ℓ ≤ E.k → ¬ TV E W d ℓ) : E.EJRPlus W := by
  intro d N' hv
  obtain ⟨ℓ, hℓ, ht, -⟩ := viol_tv E hv
  exact h d ℓ hℓ ht
theorem not_tv_of_ejr {W : Finset C} (h : E.EJRPlus W) : ∀ d ℓ, ℓ ≤ E.k → ¬ TV E W d ℓ :=
  fun d ℓ _ ht => h d _ (tv_viol E ht)
theorem step_good {W W' : Finset C} (h : E.GJCRStep W W') :
    ∃ d ℓ, ℓ ≤ E.k ∧ TV E W d ℓ ∧
      (∀ d' ℓ', ℓ' ≤ E.k → TV E W d' ℓ' → (S E W d' ℓ').card ≤ (S E W d ℓ).card) ∧
      W' = insert d W := by
  obtain ⟨d, N', hv, hmax, rfl⟩ := h
  obtain ⟨ℓ, hℓ, ht, hc⟩ := viol_tv E hv
  exact ⟨d, ℓ, hℓ, ht, fun d' ℓ' _ ht' => le_trans (hmax d' _ (tv_viol E ht')) hc, rfl⟩
theorem good_step {W : Finset C} {d : C} {ℓ : ℕ} (ht : TV E W d ℓ)
    (hmax : ∀ d' ℓ', ℓ' ≤ E.k → TV E W d' ℓ' → (S E W d' ℓ').card ≤ (S E W d ℓ).card) :
    E.GJCRStep W (insert d W) := by
  refine ⟨d, S E W d ℓ, tv_viol E ht, fun d' N'' hv => ?_, rfl⟩
  obtain ⟨ℓ', hℓ', ht', hc⟩ := viol_tv E hv
  exact le_trans hc (hmax d' ℓ' hℓ' ht')
end BLQ_P2122
namespace BLQ_P2122
def G22 : Finset (Fin 26) :=
  Finset.univ.filter (fun c => (2 ≤ c.val ∧ c.val ≤ 7) ∨ (10 ≤ c.val ∧ c.val ≤ 15) ∨
    (18 ≤ c.val ∧ c.val ≤ 23))
def A22 (i : Fin 15) : Finset (Fin 26) :=
  if i.val = 0 then {0, 1, 2, 3} else if i.val = 1 then {0, 1, 4, 5}
  else if i.val = 2 then {0, 1, 6, 7} else if i.val = 3 then {8, 9, 10, 11}
  else if i.val = 4 then {8, 9, 12, 13} else if i.val = 5 then {8, 9, 14, 15}
  else if i.val = 6 then {16, 17, 18, 19} else if i.val = 7 then {16, 17, 20, 21}
  else if i.val = 8 then {16, 17, 22, 23} else if i.val ≤ 11 then G22 else {24, 25}
def E22 : Election (Fin 15) (Fin 26) where
  A := A22
  k := 10
  one_le_k := by norm_num
  k_le_card := by simp
  supported := by decide
def hats : List (Fin 26) := [0, 1, 8, 9, 16, 17]
def Ws22 (j : ℕ) : Finset (Fin 26) := Finset.univ.filter (fun c => c ∉ hats.take j)
theorem e22_supp_ge : ∀ c : Fin 26, 3 ≤ (E22.supporters c).card := by decide
theorem e22_candQuota (c : Fin 26) :
    E22.candQuota c = (10 : ℝ) * ((E22.supporters c).card : ℝ) / 15 := by
  simp [Election.candQuota, Election.quota, E22]
theorem e22_ceil_ge (c : Fin 26) : 2 ≤ ⌈E22.candQuota c⌉ := by
  have h := e22_supp_ge c
  have : (1 : ℤ) < ⌈E22.candQuota c⌉ := by
    rw [Int.lt_ceil, e22_candQuota]
    have : (3 : ℝ) ≤ ((E22.supporters c).card : ℝ) := by exact_mod_cast h
    push_cast; linarith
  omega
theorem e22_hat_data : ∀ j < 6, ∃ h : Fin 26, hats[j]? = some h ∧ h ∈ Ws22 j ∧
    (E22.supporters h).card = 3 ∧ (∀ i ∈ E22.supporters h, 2 < E22.sat (Ws22 j) i) ∧
    (Ws22 j).card ≠ 10 ∧ Ws22 (j + 1) = (Ws22 j).erase h := by
  decide
theorem e22_final : ∀ c ∈ Ws22 6, ∃ i ∈ E22.supporters c, E22.sat (Ws22 6) i ≤ 2 := by
  decide
theorem e22_violator (j : ℕ) (h : Fin 26) (hm : h ∈ Ws22 j) (hs : (E22.supporters h).card = 3)
    (hsat : ∀ i ∈ E22.supporters h, 2 < E22.sat (Ws22 j) i) : E22.IsUQViolator (Ws22 j) h := by
  refine ⟨hm, fun i hi => ?_⟩
  have hc : ⌈E22.candQuota h⌉ ≤ 2 := by
    rw [Int.ceil_le, e22_candQuota, hs]; norm_num
  have := hsat i hi
  omega
theorem e22_run : E22.IsUQERRun Ws22 6 := by
  refine ⟨by decide, fun j hj => ?_, Or.inr ?_⟩
  · obtain ⟨h, -, hm, hs, hsat, hcard, herase⟩ := e22_hat_data j hj
    have hv := e22_violator j h hm hs hsat
    refine ⟨?_, ⟨h, hv, fun c' _ => hs ▸ e22_supp_ge c', herase⟩⟩
    rintro (hc | hc)
    · exact hcard hc
    · exact hc h hv
  · rintro c ⟨hc, hall⟩
    obtain ⟨i, hi, hle⟩ := e22_final c hc
    have := hall i hi
    have := e22_ceil_ge c
    omega
theorem e22_floor (N' : Finset (Fin 15)) : ⌊E22.quota N'⌋ = ((10 * N'.card / 15 : ℕ) : ℤ) := by
  rw [floor_quota]; rfl
theorem e22_pair {W : Finset (Fin 26)} (hE : E22.EJRPlus W) {d : Fin 26} (hd : d ∉ W)
    {a b : Fin 15} (hab : a ≠ b) (ha : d ∈ E22.A a) (hb : d ∈ E22.A b) :
    1 ≤ E22.sat W a ∨ 1 ≤ E22.sat W b := by
  by_contra hcon
  push Not at hcon
  apply hE d {a, b}
  refine ⟨hd, ?_, by simp, ?_⟩
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    simp only [Election.supporters, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hi with rfl | rfl <;> assumption
  · intro i hi
    rw [e22_floor, Finset.card_pair hab]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · have := hcon.1; norm_num; omega
    · have := hcon.2; norm_num; omega
theorem e22_triple {W : Finset (Fin 26)} (hE : E22.EJRPlus W) {d : Fin 26} (hd : d ∉ W)
    {a b c : Fin 15} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha : d ∈ E22.A a)
    (hb : d ∈ E22.A b) (hc : d ∈ E22.A c) :
    2 ≤ E22.sat W a ∨ 2 ≤ E22.sat W b ∨ 2 ≤ E22.sat W c := by
  by_contra hcon
  push Not at hcon
  apply hE d {a, b, c}
  refine ⟨hd, ?_, by simp, ?_⟩
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    simp only [Election.supporters, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hi with rfl | rfl | rfl <;> assumption
  · intro i hi
    have h3 : ({a, b, c} : Finset (Fin 15)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
    rw [e22_floor, h3]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    obtain ⟨h1, h2, h3⟩ := hcon
    rcases hi with rfl | rfl | rfl <;> norm_num <;> omega
theorem e22_group {W : Finset (Fin 26)} (hE : E22.EJRPlus W) {d : Fin 26} (hd : d ∉ W)
    {a b c : Fin 15} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha : d ∈ E22.A a)
    (hb : d ∈ E22.A b) (hc : d ∈ E22.A c) :
    3 ≤ E22.sat W a + E22.sat W b + E22.sat W c := by
  have h1 := e22_triple hE hd hab hac hbc ha hb hc
  have h2 := e22_pair hE hd hab ha hb
  have h3 := e22_pair hE hd hac ha hc
  have h4 := e22_pair hE hd hbc hb hc
  omega
def T22 : Finset (Fin 15) := {0, 1, 2, 3, 4, 5, 6, 7, 8, 12}
theorem e22_cover : ∀ x ∈ Ws22 6, ∃ i ∈ T22, x ∈ E22.A i := by decide
theorem e22_disj : ∀ i ∈ T22, ∀ j ∈ T22, i ≠ j →
    Disjoint (E22.A i ∩ Ws22 6) (E22.A j ∩ Ws22 6) := by decide
theorem e22_card_eq {W : Finset (Fin 26)} (hW : W ⊆ Ws22 6) :
    W.card = ∑ i ∈ T22, E22.sat W i := by
  have hW' : W = T22.biUnion (fun i => E22.A i ∩ W) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_inter]
    constructor
    · intro hx
      obtain ⟨i, hi, hxi⟩ := e22_cover x (hW hx)
      exact ⟨i, hi, hxi, hx⟩
    · rintro ⟨i, -, -, hx⟩; exact hx
  conv_lhs => rw [hW']
  rw [Finset.card_biUnion]
  · rfl
  · intro i hi j hj hij
    exact Disjoint.mono (Finset.inter_subset_inter_left hW) (Finset.inter_subset_inter_left hW)
      (e22_disj i hi j hj hij)
theorem e22_no_ejr : ∀ W : Finset (Fin 26), W ⊆ Ws22 6 → W.card = E22.k → ¬ E22.EJRPlus W := by
  intro W hW hk hE
  have hn0 : ∀ d ∈ hats, d ∉ Ws22 6 := by decide
  have hn : ∀ d ∈ hats, d ∉ W := fun d hd hdW => hn0 d hd (hW hdW)
  have g1 := e22_group hE (hn 0 (by decide)) (a := 0) (b := 1) (c := 2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have g2 := e22_group hE (hn 8 (by decide)) (a := 3) (b := 4) (c := 5) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have g3 := e22_group hE (hn 16 (by decide)) (a := 6) (b := 7) (c := 8) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have hsame : ∀ W' : Finset (Fin 26), E22.sat W' 13 = E22.sat W' 12 ∧ E22.sat W' 14 = E22.sat W' 12 :=
    fun W' => ⟨rfl, rfl⟩
  have g4 : 2 ≤ E22.sat W 12 := by
    by_cases h24 : (24 : Fin 26) ∈ W
    · by_cases h25 : (25 : Fin 26) ∈ W
      · have : E22.A 12 ∩ W = {24, 25} := by
          ext x; simp only [Finset.mem_inter, E22, A22]
          constructor
          · rintro ⟨hx, -⟩; simpa using hx
          · intro hx; refine ⟨by simpa using hx, ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
        simp only [Election.sat, this]; decide
      · have := e22_triple hE h25 (a := 12) (b := 13) (c := 14) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)
        rw [(hsame W).1, (hsame W).2] at this; omega
    · have := e22_triple hE h24 (a := 12) (b := 13) (c := 14) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
      rw [(hsame W).1, (hsame W).2] at this; omega
  have hc := e22_card_eq hW
  rw [hk] at hc
  have hk10 : E22.k = 10 := rfl
  rw [hk10] at hc
  simp (config := {decide := true}) only [T22, Finset.sum_insert, Finset.mem_insert,
    Finset.mem_singleton, Finset.sum_singleton] at hc
  omega
end BLQ_P2122
theorem solution :
    ∃ (n m : ℕ) (E : Election (Fin n) (Fin m)) (Ws : ℕ → Finset (Fin m)) (jstar : ℕ),
      E.IsUQERRun Ws jstar ∧
        ∀ W : Finset (Fin m), W ⊆ Ws jstar → W.card = E.k → ¬ E.EJRPlus W :=
  ⟨15, 26, BLQ_P2122.E22, BLQ_P2122.Ws22, 6, BLQ_P2122.e22_run, BLQ_P2122.e22_no_ejr⟩
