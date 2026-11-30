-- Prove2me | solution 1 for GlobalTheory.GtDescent.isAdicComplete_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T08:53:01.409913+00:00
-- url     : https://prove2.me/submissions/dc672f2e-0fc1-40f1-8bfe-531595bf535c

import Mathlib
import Definitions.hex_79.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThickenedPointToTorusExtensionGenerator
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_c1.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsAdicCompleteOfNe
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GtDescent
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.GtDescent
theorem _root_.solution {W : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
    [IsAdicComplete (IsLocalRing.maximalIdeal W) W] {I : Ideal W} (h0 : I ≠ ⊥) (h1 : I ≠ ⊤) : IsAdicComplete I W := by
  have hle : I ≤ IsLocalRing.maximalIdeal W := IsLocalRing.le_maximalIdeal h1
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible W
  obtain ⟨e, he⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible h0 hϖ
  have he' : IsLocalRing.maximalIdeal W ^ e = I := by
    rw [he, hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]
  have hm : ∀ n, I ^ n • (⊤ : Submodule W W) ≤ IsLocalRing.maximalIdeal W ^ n • ⊤ := fun n =>
    Submodule.smul_mono_left (Ideal.pow_right_mono hle n)
  have : IsHausdorff I W := ⟨fun x hx => IsHausdorff.haus' (I := IsLocalRing.maximalIdeal W) x fun n => (hx n).mono (hm n)⟩
  have : IsPrecomplete I W := ⟨fun u hu => by
    obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := IsLocalRing.maximalIdeal W) u fun {m n} hmn => (hu hmn).mono (hm m)
    refine ⟨L, fun n => (hu (Nat.le_mul_of_pos_left n e.succ_pos)).trans ((hL _).mono (Submodule.smul_mono_left ?_))⟩
    rw [pow_mul, ← he']
    exact Ideal.pow_right_mono (Ideal.pow_le_pow_right e.le_succ) n⟩
  exact ⟨⟩
end GlobalTheory.GtDescent
