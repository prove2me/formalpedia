-- Prove2me | Definitions.hex_c5.hex_21.Def_RNotes_P2M_PartI_entry_4_3_1_a_aux
-- name    : RNotes_P2M_PartI_entry_4_3_1_a_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-14T07:22:17.923727+00:00
-- url     : https://prove2.me/theorems/c5211bf5-e3c1-5a58-bcae-4bb7449ce6df
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_4_3_1_a_aux
-- statement:
--   Support module `RNotes.P2M.PartI.entry_4_3_1_a_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 23 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_4_3_1_a_aux of the rnote repository at d8d674d3.

import Definitions.hex_4b.hex_d0.Def_RNotes_P2M_PartI_entry_1_7_1_aux
import Definitions.hex_c8.hex_1f.Def_RNotes_P2M_PartI_entry_1_9_3_p01_aux
import Definitions.hex_37.hex_03.Def_RNotes_Foundation_AnalyticQPochhammer
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Key product identities for Entries 4.3.1 and 4.3.2

Route: `.goedel/route-key43.md` K0–K13.  All products are `RNotes.qPochhammerInfinity`;
`F` is `RNotes.ramanujanTheta`.  The common scalar is `L = E2 * E10^2 / E20`.
-/
namespace RamanujanLostNotebook.PartI
open RNotes
open scoped BigOperators Topology

noncomputable section

/-- `E d = (t^d; t^d)_∞`. -/
def E43 (t : ℂ) (d : ℕ) : ℂ := RNotes.qPochhammerInfinity (t^d) (t^d)

/-- `p j = (t^j; t^10)_∞`. -/
def p43 (t : ℂ) (j : ℕ) : ℂ := RNotes.qPochhammerInfinity (t^j) (t^10)

/-- `n j = (-t^j; t^10)_∞`. -/
def n43 (t : ℂ) (j : ℕ) : ℂ := RNotes.qPochhammerInfinity (-(t^j)) (t^10)

/-- `D j = (t^j; t^20)_∞`. -/
def D43 (t : ℂ) (j : ℕ) : ℂ := RNotes.qPochhammerInfinity (t^j) (t^20)

/-- `A(x) = (x,x^5)(x^4,x^5)(x^5,x^5)` with base `x^5`. -/
def A43 (t x : ℂ) : ℂ :=
  RNotes.qPochhammerInfinity x (x^5) *
    RNotes.qPochhammerInfinity (x^4) (x^5) *
      RNotes.qPochhammerInfinity (x^5) (x^5)

/-- `B(x) = (x^2,x^5)(x^3,x^5)(x^5,x^5)` with base `x^5`. -/
def B43 (t x : ℂ) : ℂ :=
  RNotes.qPochhammerInfinity (x^2) (x^5) *
    RNotes.qPochhammerInfinity (x^3) (x^5) *
      RNotes.qPochhammerInfinity (x^5) (x^5)

/-- Norm bound for `t^j` with `j > 0`. -/
private lemma norm_tpow_lt_one (t : ℂ) (ht : ‖t‖ < 1) (j : ℕ) (hj : 0 < j) :
    ‖t ^ j‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg t) ht (by omega)

/-- A convergent q-Pochhammer product with `‖a‖ < 1` is nonzero. -/
private lemma qPochhammerInfinity_ne_zero_of_norm_lt_one (a q : ℂ) (hq : ‖q‖ < 1)
    (ha : ‖a‖ < 1) : RNotes.qPochhammerInfinity a q ≠ 0 := by
  apply RNotes.qPochhammerInfinity_ne_zero
  · exact hq
  · intro n
    rw [RNotes.qPochhammerFactor, sub_ne_zero]
    intro h
    have hnorm : ‖a * q^n‖ < 1 := by
      rw [norm_mul, norm_pow]
      rcases n with _ | n
      · simpa using ha
      · exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg a) ha
          (pow_lt_one₀ (norm_nonneg q) hq (by omega)).le
    rw [← h, norm_one] at hnorm
    exact (lt_irrefl 1) hnorm

/-- `p j` is nonzero for `j > 0`. -/
private lemma p43_ne (t : ℂ) (ht : ‖t‖ < 1) (j : ℕ) (hj : 0 < j) : p43 t j ≠ 0 := by
  unfold p43
  exact qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
    (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg t) ht (by norm_num))
    (norm_tpow_lt_one t ht j hj)

/-- `n j` is nonzero for `j > 0`. -/
private lemma n43_ne (t : ℂ) (ht : ‖t‖ < 1) (j : ℕ) (hj : 0 < j) : n43 t j ≠ 0 := by
  unfold n43
  exact qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
    (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg t) ht (by norm_num))
    (by rw [norm_neg]; exact norm_tpow_lt_one t ht j hj)

/-- `D j` is nonzero for `j > 0`. -/
private lemma D43_ne (t : ℂ) (ht : ‖t‖ < 1) (j : ℕ) (hj : 0 < j) : D43 t j ≠ 0 := by
  unfold D43
  exact qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
    (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg t) ht (by norm_num))
    (norm_tpow_lt_one t ht j hj)

/-- `E d` is nonzero for `d > 0`. -/
private lemma E43_ne (t : ℂ) (ht : ‖t‖ < 1) (d : ℕ) (hd : 0 < d) : E43 t d ≠ 0 := by
  unfold E43
  exact qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ (norm_tpow_lt_one t ht d hd)
    (norm_tpow_lt_one t ht d hd)

/-- K1, row A(t): `A(t) = p1 p6 * p4 p9 * p5 p10`. -/
theorem crossSplit_A (t : ℂ) (ht : ‖t‖ < 1) :
    A43 t t = p43 t 1 * p43 t 6 * (p43 t 4 * p43 t 9) * (p43 t 5 * p43 t 10) := by
  have ht5 : ‖t^5‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg t) ht (by norm_num)
  unfold A43 p43
  rw [RNotes.qPochhammerInfinity_even_odd t (t^5) ht5,
      RNotes.qPochhammerInfinity_even_odd (t^4) (t^5) ht5,
      RNotes.qPochhammerInfinity_even_odd (t^5) (t^5) ht5]
  simp only [show (t^5)^2 = t^10 by ring, show t * t^5 = t^6 by ring,
    show t^4 * t^5 = t^9 by ring, show t^5 * t^5 = t^10 by ring,
    pow_one]

/-- K1, row A(-t): `A(-t) = n1 p6 * p4 n9 * n5 p10`. -/
theorem crossSplit_Aneg (t : ℂ) (ht : ‖t‖ < 1) :
    A43 t (-t) = n43 t 1 * p43 t 6 * (p43 t 4 * n43 t 9) * (n43 t 5 * p43 t 10) := by
  have ht5 : ‖(-t)^5‖ < 1 := by
    rw [show (-t)^5 = -(t^5) by ring, norm_neg, norm_pow]
    exact pow_lt_one₀ (norm_nonneg t) ht (by norm_num)
  unfold A43 p43 n43
  rw [RNotes.qPochhammerInfinity_even_odd (-t) ((-t)^5) ht5,
      RNotes.qPochhammerInfinity_even_odd ((-t)^4) ((-t)^5) ht5,
      RNotes.qPochhammerInfinity_even_odd ((-t)^5) ((-t)^5) ht5]
  ring_nf

/-- K1, row B(t): `B(t) = p2 p7 * p3 p8 * p5 p10`. -/
theorem crossSplit_B (t : ℂ) (ht : ‖t‖ < 1) :
    B43 t t = p43 t 2 * p43 t 7 * (p43 t 3 * p43 t 8) * (p43 t 5 * p43 t 10) := by
  have ht5 : ‖t^5‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg t) ht (by norm_num)
  unfold B43 p43
  rw [RNotes.qPochhammerInfinity_even_odd (t^2) (t^5) ht5,
      RNotes.qPochhammerInfinity_even_odd (t^3) (t^5) ht5,
      RNotes.qPochhammerInfinity_even_odd (t^5) (t^5) ht5]
  simp only [show (t^5)^2 = t^10 by ring, show t^2 * t^5 = t^7 by ring,
    show t^3 * t^5 = t^8 by ring, show t^5 * t^5 = t^10 by ring]

/-- K1, row B(-t): `B(-t) = p2 n7 * n3 p8 * n5 p10`. -/
theorem crossSplit_Bneg (t : ℂ) (ht : ‖t‖ < 1) :
    B43 t (-t) = p43 t 2 * n43 t 7 * (n43 t 3 * p43 t 8) * (n43 t 5 * p43 t 10) := by
  have ht5 : ‖(-t)^5‖ < 1 := by
    rw [show (-t)^5 = -(t^5) by ring, norm_neg, norm_pow]
    exact pow_lt_one₀ (norm_nonneg t) ht (by norm_num)
  unfold B43 p43 n43
  rw [RNotes.qPochhammerInfinity_even_odd ((-t)^2) ((-t)^5) ht5,
      RNotes.qPochhammerInfinity_even_odd ((-t)^3) ((-t)^5) ht5,
      RNotes.qPochhammerInfinity_even_odd ((-t)^5) ((-t)^5) ht5]
  ring_nf

/-- K2: `X = L * (p1 p9 n3 n7)` and `Y = L * (n1 n9 p3 p7)`,
where `L = p2 p4 p6 p8 p10² p5 n5`. -/
theorem crossSplit (t : ℂ) (ht : ‖t‖ < 1) :
    A43 t t * B43 t (-t) =
        (p43 t 2 * p43 t 4 * p43 t 6 * p43 t 8 * p43 t 10^2 * p43 t 5 * n43 t 5) *
          (p43 t 1 * p43 t 9 * n43 t 3 * n43 t 7) ∧
    A43 t (-t) * B43 t t =
        (p43 t 2 * p43 t 4 * p43 t 6 * p43 t 8 * p43 t 10^2 * p43 t 5 * n43 t 5) *
          (n43 t 1 * n43 t 9 * p43 t 3 * p43 t 7) := by
  constructor
  · rw [crossSplit_A t ht, crossSplit_Bneg t ht]
    ring
  · rw [crossSplit_Aneg t ht, crossSplit_B t ht]
    ring

/-- K3: `L * E20 = E2 * E10²`. -/
theorem crossScalar (t : ℂ) (ht : ‖t‖ < 1) :
    (p43 t 2 * p43 t 4 * p43 t 6 * p43 t 8 * p43 t 10^2 * p43 t 5 * n43 t 5) * E43 t 20
      = E43 t 2 * E43 t 10^2 := by
  have ht2 : ‖t^2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg t) ht (by norm_num)
  have ht10 : ‖t^10‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg t) ht (by norm_num)
  have hsplit : E43 t 2 = p43 t 2 * p43 t 4 * p43 t 6 * p43 t 8 * p43 t 10 := by
    unfold E43 p43
    rw [p71_splitPow t ht 2 2 5 (by norm_num) (by norm_num)]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul,
      show 2 + 2 * 0 = 2 by norm_num, show 2 + 2 * 1 = 4 by norm_num,
      show 2 + 2 * 2 = 6 by norm_num, show 2 + 2 * 3 = 8 by norm_num,
      show 2 + 2 * 4 = 10 by norm_num, show 2 * 5 = 10 by norm_num]
  have hp5n5 : p43 t 5 * n43 t 5 = D43 t 10 := by
    unfold p43 n43 D43
    rw [RNotes.qPochhammerInfinity_mul_neg (t^5) (t^10) ht10]
    simp only [show (t^5)^2 = t^10 by ring, show (t^10)^2 = t^20 by ring]
  have hE10 : E43 t 10 = D43 t 10 * E43 t 20 := by
    unfold E43 D43
    rw [RNotes.qPochhammerInfinity_even_odd (t^10) (t^10) ht10]
    simp only [show (t^10)^2 = t^20 by ring, show t^10 * t^10 = t^20 by ring]
  rw [hsplit, show p43 t 10 = E43 t 10 by rfl, hE10, ← hp5n5]
  ring

/-- K4–K5: `X * E20 = E2 * U` and `Y * E20 = E2 * V`, where
`U = F(-t,-t^9) F(t^3,t^7)` and `V = F(t,t^9) F(-t^3,-t^7)`. -/
theorem crossTheta (t : ℂ) (ht : ‖t‖ < 1) (ht0 : t ≠ 0) :
    A43 t t * B43 t (-t) * E43 t 20 = E43 t 2 *
        (RNotes.ramanujanTheta (-(t^1)) (-(t^9)) *
          RNotes.ramanujanTheta (t^3) (t^7)) ∧
    A43 t (-t) * B43 t t * E43 t 20 = E43 t 2 *
        (RNotes.ramanujanTheta (t^1) (t^9) *
          RNotes.ramanujanTheta (-(t^3)) (-(t^7))) := by
  have hU : RNotes.ramanujanTheta (-(t^1)) (-(t^9)) *
        RNotes.ramanujanTheta (t^3) (t^7)
      = p43 t 1 * p43 t 9 * n43 t 3 * n43 t 7 * E43 t 10^2 := by
    rw [p71_jtpNeg t ht0 ht 1 9 (by norm_num), p71_jtpPos t ht0 ht 3 7 (by norm_num)]
    unfold p43 n43 E43
    simp only [show 1 + 9 = 10 by norm_num, show 3 + 7 = 10 by norm_num]
    ring
  have hV : RNotes.ramanujanTheta (t^1) (t^9) *
        RNotes.ramanujanTheta (-(t^3)) (-(t^7))
      = n43 t 1 * n43 t 9 * p43 t 3 * p43 t 7 * E43 t 10^2 := by
    rw [p71_jtpPos t ht0 ht 1 9 (by norm_num), p71_jtpNeg t ht0 ht 3 7 (by norm_num)]
    unfold p43 n43 E43
    simp only [show 1 + 9 = 10 by norm_num, show 3 + 7 = 10 by norm_num]
    ring
  constructor
  · rw [crossSplit t ht |>.1, hU]
    rw [show (p43 t 2 * p43 t 4 * p43 t 6 * p43 t 8 * p43 t 10^2 * p43 t 5 * n43 t 5) *
          (p43 t 1 * p43 t 9 * n43 t 3 * n43 t 7) * E43 t 20
        = ((p43 t 2 * p43 t 4 * p43 t 6 * p43 t 8 * p43 t 10^2 * p43 t 5 * n43 t 5) * E43 t 20) *
          (p43 t 1 * p43 t 9 * n43 t 3 * n43 t 7) by ring]
    rw [crossScalar t ht]
    ring
  · rw [crossSplit t ht |>.2, hV]
    rw [show (p43 t 2 * p43 t 4 * p43 t 6 * p43 t 8 * p43 t 10^2 * p43 t 5 * n43 t 5) *
          (n43 t 1 * n43 t 9 * p43 t 3 * p43 t 7) * E43 t 20
        = ((p43 t 2 * p43 t 4 * p43 t 6 * p43 t 8 * p43 t 10^2 * p43 t 5 * n43 t 5) * E43 t 20) *
          (n43 t 1 * n43 t 9 * p43 t 3 * p43 t 7) by ring]
    rw [crossScalar t ht]
    ring

/-- K6–K8: `U + V = 2 * E4 * E20`. -/
theorem crossThetaSum (t : ℂ) (ht : ‖t‖ < 1) (ht0 : t ≠ 0) :
    (RNotes.ramanujanTheta (-(t^1)) (-(t^9)) * RNotes.ramanujanTheta (t^3) (t^7)) +
      (RNotes.ramanujanTheta (t^1) (t^9) * RNotes.ramanujanTheta (-(t^3)) (-(t^7)))
      = 2 * E43 t 4 * E43 t 20 := by
  have ht10 : ‖t^10‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg t) ht (by norm_num)
  have ht20 : ‖t^20‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg t) ht (by norm_num)
  have hsch := p71_schroeter (-t) (-(t^9)) (t^3) (t^7)
    (neg_ne_zero.mpr ht0) (neg_ne_zero.mpr (pow_ne_zero 9 ht0))
      (pow_ne_zero 3 ht0) (pow_ne_zero 7 ht0)
    (by ring) (by rw [neg_mul_neg, show t * t^9 = t^10 by ring]; exact ht10)
  rw [show -t * t^3 = -(t^4) by ring, show -(t^9) * t^7 = -(t^16) by ring,
    show -t * t^7 = -(t^8) by ring, show -(t^9) * t^3 = -(t^12) by ring] at hsch
  simp only [neg_neg] at hsch
  have h4 : RNotes.ramanujanTheta (-(t^4)) (-(t^16)) = D43 t 4 * D43 t 16 * E43 t 20 := by
    rw [p71_jtpNeg t ht0 ht 4 16 (by norm_num)]
    unfold D43 E43
    simp only [show 4 + 16 = 20 by norm_num]
  have h8 : RNotes.ramanujanTheta (-(t^8)) (-(t^12)) = D43 t 8 * D43 t 12 * E43 t 20 := by
    rw [p71_jtpNeg t ht0 ht 8 12 (by norm_num)]
    unfold D43 E43
    simp only [show 8 + 12 = 20 by norm_num]
  have hE4 : E43 t 4 = D43 t 4 * D43 t 8 * D43 t 12 * D43 t 16 * E43 t 20 := by
    unfold E43 D43
    rw [p71_splitPow t ht 4 4 5 (by norm_num) (by norm_num)]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul,
      show 4 + 4 * 0 = 4 by norm_num, show 4 + 4 * 1 = 8 by norm_num,
      show 4 + 4 * 2 = 12 by norm_num, show 4 + 4 * 3 = 16 by norm_num,
      show 4 + 4 * 4 = 20 by norm_num, show 4 * 5 = 20 by norm_num]
  rw [pow_one, hsch, h4, h8, hE4]
  ring

/-- K10–K12: `V - U = 2 * t * E2 * E20³ / (E4 * E10)`. -/
theorem crossThetaSub (t : ℂ) (ht : ‖t‖ < 1) (ht0 : t ≠ 0) :
    (RNotes.ramanujanTheta (t^1) (t^9) * RNotes.ramanujanTheta (-(t^3)) (-(t^7))) -
      (RNotes.ramanujanTheta (-(t^1)) (-(t^9)) * RNotes.ramanujanTheta (t^3) (t^7))
      = 2 * t * E43 t 2 * E43 t 20^3 / (E43 t 4 * E43 t 10) := by
  have ht10 : ‖t^10‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg t) ht (by norm_num)
  have hsch := p93_schroeter_odd t (t^9) (-(t^3)) (-(t^7))
    ht0 (pow_ne_zero 9 ht0) (neg_ne_zero.mpr (pow_ne_zero 3 ht0))
    (neg_ne_zero.mpr (pow_ne_zero 7 ht0))
    (by ring) (by rw [show t * t^9 = t^10 by ring]; exact ht10)
  have e1 : t^9 / -(t^3) = -(t^6) := by
    rw [div_eq_iff (neg_ne_zero.mpr (pow_ne_zero 3 ht0))]; ring
  have e2 : t * (-(t^3))^2 * -(t^7) = -(t^14) := by ring
  have e3 : t^9 / -(t^7) = -(t^2) := by
    rw [div_eq_iff (neg_ne_zero.mpr (pow_ne_zero 7 ht0))]; ring
  have e4 : t * -(t^3) * (-(t^7))^2 = -(t^18) := by ring
  rw [e1, e2, e3, e4] at hsch
  simp only [neg_neg] at hsch
  have h6 : RNotes.ramanujanTheta (-(t^6)) (-(t^14)) = D43 t 6 * D43 t 14 * E43 t 20 := by
    rw [p71_jtpNeg t ht0 ht 6 14 (by norm_num)]
    unfold D43 E43
    simp only [show 6 + 14 = 20 by norm_num]
  have h2 : RNotes.ramanujanTheta (-(t^2)) (-(t^18)) = D43 t 2 * D43 t 18 * E43 t 20 := by
    rw [p71_jtpNeg t ht0 ht 2 18 (by norm_num)]
    unfold D43 E43
    simp only [show 2 + 18 = 20 by norm_num]
  have hE2 : E43 t 2 = D43 t 2 * D43 t 4 * D43 t 6 * D43 t 8 * D43 t 10 * D43 t 12 *
      D43 t 14 * D43 t 16 * D43 t 18 * E43 t 20 := by
    unfold E43 D43
    rw [p71_splitPow t ht 2 2 10 (by norm_num) (by norm_num)]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul,
      show 2 + 2 * 0 = 2 by norm_num, show 2 + 2 * 1 = 4 by norm_num,
      show 2 + 2 * 2 = 6 by norm_num, show 2 + 2 * 3 = 8 by norm_num,
      show 2 + 2 * 4 = 10 by norm_num, show 2 + 2 * 5 = 12 by norm_num,
      show 2 + 2 * 6 = 14 by norm_num, show 2 + 2 * 7 = 16 by norm_num,
      show 2 + 2 * 8 = 18 by norm_num, show 2 + 2 * 9 = 20 by norm_num,
      show 2 * 10 = 20 by norm_num] <;> ring
  have hE4 : E43 t 4 = D43 t 4 * D43 t 8 * D43 t 12 * D43 t 16 * E43 t 20 := by
    unfold E43 D43
    rw [p71_splitPow t ht 4 4 5 (by norm_num) (by norm_num)]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul,
      show 4 + 4 * 0 = 4 by norm_num, show 4 + 4 * 1 = 8 by norm_num,
      show 4 + 4 * 2 = 12 by norm_num, show 4 + 4 * 3 = 16 by norm_num,
      show 4 + 4 * 4 = 20 by norm_num, show 4 * 5 = 20 by norm_num]
  have hE10 : E43 t 10 = D43 t 10 * E43 t 20 := by
    unfold E43 D43
    rw [RNotes.qPochhammerInfinity_even_odd (t^10) (t^10) ht10]
    simp only [show (t^10)^2 = t^20 by ring, show t^10 * t^10 = t^20 by ring]
  have hden : E43 t 4 * E43 t 10 ≠ 0 :=
    mul_ne_zero (E43_ne t ht 4 (by norm_num)) (E43_ne t ht 10 (by norm_num))
  rw [pow_one, hsch, h6, h2, eq_div_iff hden, hE2, hE4, hE10]
  ring

/-- K9: `X + Y = 2 * E2 * E4`. -/
theorem crossSum (t : ℂ) (ht : ‖t‖ < 1) (ht0 : t ≠ 0) :
    A43 t t * B43 t (-t) + A43 t (-t) * B43 t t = 2 * E43 t 2 * E43 t 4 := by
  have hth := crossTheta t ht ht0
  have hs := crossThetaSum t ht ht0
  have hE20 : E43 t 20 ≠ 0 := E43_ne t ht 20 (by norm_num)
  have hX : A43 t t * B43 t (-t) = E43 t 2 *
      (RNotes.ramanujanTheta (-(t^1)) (-(t^9)) * RNotes.ramanujanTheta (t^3) (t^7)) / E43 t 20 := by
    rw [eq_div_iff hE20]
    exact hth.1
  have hY : A43 t (-t) * B43 t t = E43 t 2 *
      (RNotes.ramanujanTheta (t^1) (t^9) * RNotes.ramanujanTheta (-(t^3)) (-(t^7))) / E43 t 20 := by
    rw [eq_div_iff hE20]
    exact hth.2
  rw [hX, hY]
  rw [show E43 t 2 *
        (RNotes.ramanujanTheta (-(t^1)) (-(t^9)) * RNotes.ramanujanTheta (t^3) (t^7)) / E43 t 20 +
      E43 t 2 *
        (RNotes.ramanujanTheta (t^1) (t^9) * RNotes.ramanujanTheta (-(t^3)) (-(t^7))) / E43 t 20
      = E43 t 2 / E43 t 20 *
        ((RNotes.ramanujanTheta (-(t^1)) (-(t^9)) * RNotes.ramanujanTheta (t^3) (t^7)) +
          (RNotes.ramanujanTheta (t^1) (t^9) * RNotes.ramanujanTheta (-(t^3)) (-(t^7)))) by ring]
  rw [hs]
  field_simp [hE20]

/-- K13: `Y - X = 2 * t * E2² * E20² / (E4 * E10)`. -/
theorem crossSub (t : ℂ) (ht : ‖t‖ < 1) (ht0 : t ≠ 0) :
    A43 t (-t) * B43 t t - A43 t t * B43 t (-t) =
      2 * t * E43 t 2^2 * E43 t 20^2 / (E43 t 4 * E43 t 10) := by
  have hth := crossTheta t ht ht0
  have hs := crossThetaSub t ht ht0
  have hE20 : E43 t 20 ≠ 0 := E43_ne t ht 20 (by norm_num)
  have hE4 : E43 t 4 ≠ 0 := E43_ne t ht 4 (by norm_num)
  have hE10 : E43 t 10 ≠ 0 := E43_ne t ht 10 (by norm_num)
  have hX : A43 t t * B43 t (-t) = E43 t 2 *
      (RNotes.ramanujanTheta (-(t^1)) (-(t^9)) * RNotes.ramanujanTheta (t^3) (t^7)) / E43 t 20 := by
    rw [eq_div_iff hE20]
    exact hth.1
  have hY : A43 t (-t) * B43 t t = E43 t 2 *
      (RNotes.ramanujanTheta (t^1) (t^9) * RNotes.ramanujanTheta (-(t^3)) (-(t^7))) / E43 t 20 := by
    rw [eq_div_iff hE20]
    exact hth.2
  rw [hX, hY]
  rw [show E43 t 2 *
        (RNotes.ramanujanTheta (t^1) (t^9) * RNotes.ramanujanTheta (-(t^3)) (-(t^7))) / E43 t 20 -
      E43 t 2 *
        (RNotes.ramanujanTheta (-(t^1)) (-(t^9)) * RNotes.ramanujanTheta (t^3) (t^7)) / E43 t 20
      = E43 t 2 / E43 t 20 *
        ((RNotes.ramanujanTheta (t^1) (t^9) * RNotes.ramanujanTheta (-(t^3)) (-(t^7))) -
          (RNotes.ramanujanTheta (-(t^1)) (-(t^9)) * RNotes.ramanujanTheta (t^3) (t^7))) by ring]
  rw [hs]
  field_simp [hE20, hE4, hE10]

end
end RamanujanLostNotebook.PartI


