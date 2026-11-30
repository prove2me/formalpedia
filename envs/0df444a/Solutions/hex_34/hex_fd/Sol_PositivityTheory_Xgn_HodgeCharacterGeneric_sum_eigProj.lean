-- Prove2me | solution 1 for PositivityTheory.Xgn.HodgeCharacterGeneric.sum_eigProj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:37:52.105536+00:00
-- url     : https://prove2.me/submissions/034a2787-6b1e-4db3-9cc0-d810a96a0e7f

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e5.hex_24.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_HodgeCharacterGeneric
import Theorems.hex_d6.hex_b1.Thm_PositivityTheory_Xgn_HodgeCharacterGeneric_sum_emb
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.HodgeCharacterGeneric
open Polynomial GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.HT.LatBasic TensorProduct
variable {E : Type} [Field E] [NumberField E] {K : Type} [Field K] [CharZero K]
variable {V : Type} [AddCommGroup V] [Module K V]
namespace PositivityTheory.Xgn.HodgeCharacterGeneric
theorem _root_.solution [Fintype (E →+* K)] (h : Nat.card (E →+* K) = Module.finrank ℚ E)
    (ρ : 𝓞 E →+* Module.End K V) : ∑ s, eigProj ρ s = 1 := by
  classical
  set b := RingOfIntegers.basis E with hb
  have h1 : (1 : E) = ∑ j, ((b.repr 1 j : ℤ) : E) * integralBasis E j := by
    have := congrArg (algebraMap (𝓞 E) E) (b.sum_repr 1)
    simpa [integralBasis_apply, map_sum, zsmul_eq_mul] using this.symm
  have hrep : ∀ k, Algebra.trace ℚ E (dualInt E k) = ((b.repr 1 k : ℤ) : ℚ) := by
    intro k
    conv_lhs => rw [← mul_one (dualInt E k), h1, Finset.mul_sum, map_sum]
    simp_rw [mul_left_comm (dualInt E _), ← zsmul_eq_mul, map_zsmul, trace_dualInt]
    simp
  simp only [eigProj]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, sum_emb h, hrep]
  calc ∑ k, algebraMap ℚ K ((b.repr 1 k : ℤ) : ℚ) • ρ (b k) = ρ (∑ k, b.repr 1 k • b k) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_zsmul, map_intCast, Int.cast_smul_eq_zsmul]
    _ = 1 := by rw [b.sum_repr, map_one]
end PositivityTheory.Xgn.HodgeCharacterGeneric
