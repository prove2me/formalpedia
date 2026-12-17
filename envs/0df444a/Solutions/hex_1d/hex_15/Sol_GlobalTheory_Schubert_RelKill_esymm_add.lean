-- Prove2me | solution 1 for GlobalTheory.Schubert.RelKill.esymm_add
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-17T02:22:11.633299+00:00
-- url     : https://prove2.me/submissions/0b6f2d5b-510b-4423-b4f9-98596278b958

import Mathlib
import Definitions.hex_a2.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SchubGamApply
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_01.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagMapChernRootsX
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.GoodMetric
open Classical
open GlobalTheory GlobalTheory.Schubert GlobalTheory.Schubert.RelKill
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem _root_.solution {R : Type*} [CommSemiring R] (s t : Multiset R) (n : ℕ) :
    (s + t).esymm n = ∑ i ∈ Finset.range (n + 1), s.esymm i * t.esymm (n - i) := by
  have hc : ∀ (u : Multiset R) (k : ℕ),
      ((u.map fun a => (1 + Polynomial.C a * Polynomial.X : Polynomial R)).prod).coeff k = u.esymm k := by
    intro u k
    induction u using Multiset.induction_on generalizing k with
    | empty =>
      cases k with
      | zero => simp [Multiset.esymm, Polynomial.coeff_one]
      | succ k =>
        rw [Multiset.esymm, Multiset.powersetCard_eq_empty _ (by simp)]
        simp [Polynomial.coeff_one]
    | cons a u ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, add_mul, one_mul, Polynomial.coeff_add, mul_assoc,
        Polynomial.coeff_C_mul]
      cases k with
      | zero => simp [ih, Multiset.esymm, Polynomial.coeff_X_mul_zero]
      | succ k =>
        rw [Polynomial.coeff_X_mul, ih, ih]
        simp [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_map, Function.comp_def,
          Multiset.prod_cons, Multiset.sum_map_mul_left]
  rw [← hc, Multiset.map_add, Multiset.prod_add, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [hc]
