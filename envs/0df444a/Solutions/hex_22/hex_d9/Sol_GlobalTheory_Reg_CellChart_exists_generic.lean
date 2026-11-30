-- Prove2me | solution 1 for GlobalTheory.Reg.CellChart.exists_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:44:56.54592+00:00
-- url     : https://prove2.me/submissions/1054ac46-ae0b-4dd1-9fec-6a7f0fa0523d

import Mathlib
import Definitions.hex_c6.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_Reframe
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_b3.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsTriangularReframeExistsAndUniqueStatement
import Definitions.hex_70.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_TriangularReframeCompBaseChangeBorelStatement
import Definitions.hex_1e.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FrameBorelGroupoidPropertiesStatement
import Definitions.hex_4d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFlagCoordinatesCellChangeBirationalStatement
import Definitions.hex_e1.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_PolyChartSmoothFractionLift
import Definitions.hex_e6.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsLowerMulUpperOfLeadingMinors
import Definitions.hex_49.hex_88.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFlagCellChartOverFramedAffineOpen
import Theorems.hex_6c.hex_5f.Thm_GlobalTheory_Reg_CellChart_spMap_inj
import Theorems.hex_85.hex_45.Thm_GlobalTheory_Reg_CellChart_exists_algHom_fac
import Theorems.hex_44.hex_a0.Thm_Formalism_L2_Pj_spMap_comp_ring
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open GlobalTheory GlobalTheory.Reg GlobalTheory.Reg.CellChart
namespace GlobalTheory.Reg.CellChart
theorem _root_.solution {K A κ : Type} [CommRing K] [CommRing A] [IsDomain A] [Algebra K A] [Field κ] [Algebra K κ]
    {X : Scheme.{0}} (s : X ⟶ Sp K) (j : Sp A ⟶ X) [IsOpenImmersion j] (hj : j ≫ s = spMap (algebraMap K A))
    (m : Sp κ ⟶ X) (hs : m ≫ s = spMap (algebraMap K κ)) (hr : Set.range m ⊆ Set.range j)
    (β : κ →+* FractionRing A) (hβ : spMap β ≫ m = spMap (algebraMap A (FractionRing A)) ≫ j) :
    ∃ f : A →ₐ[K] κ, spMap f.toRingHom ≫ j = m ∧ Function.Injective f ∧
      ∀ y : κ, ∃ a b : A, b ≠ 0 ∧ y * f b = f a := by
  obtain ⟨f, hf⟩ := exists_algHom_fac s j hj m hs hr
  have h2 : β.comp f.toRingHom = algebraMap A (FractionRing A) := by
    apply spMap_inj
    rw [← cancel_mono j, ← spMap_comp_ring, Category.assoc, hf, hβ]
  have h3 : ∀ a, β (f a) = algebraMap A (FractionRing A) a := fun a => DFunLike.congr_fun h2 a
  refine ⟨f, hf, fun a b hab => IsFractionRing.injective A (FractionRing A) (by rw [← h3, ← h3, hab]), fun y => ?_⟩
  obtain ⟨a, b, hb, e⟩ := IsFractionRing.div_surjective (A := A) (β y)
  refine ⟨a, b, nonZeroDivisors.ne_zero hb, β.injective ?_⟩
  rw [map_mul, h3, h3, ← e, div_mul_cancel₀ _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb)]
end GlobalTheory.Reg.CellChart
