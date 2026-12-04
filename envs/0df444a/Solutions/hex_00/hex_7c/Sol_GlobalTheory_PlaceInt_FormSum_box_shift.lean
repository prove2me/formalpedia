-- Prove2me | solution 1 for GlobalTheory.PlaceInt.FormSum.box_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T11:22:44.957728+00:00
-- url     : https://prove2.me/submissions/490f3a55-28ba-44e7-a5a4-7d91e86dfcc2

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_7f.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffDmonNCongr
import Definitions.hex_0e.hex_51.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalModuleMatrixApplyPointsActionLawsStatement
import Definitions.hex_6e.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupTranslateAutomorphismAndMatrixKernel
import Definitions.hex_87.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GaugeThirdDifferenceSymmetryIntegralExponentialsStatement
import Definitions.hex_03.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsIntegralExponentialSimilitudeGaugeStatement
import Definitions.hex_f9.hex_de.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ProdSymmetricTranslationUnitsEqKappaRatioStatement
import Definitions.hex_44.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ConnectionValueLevelKappaMulPullbackStatement
import Definitions.hex_38.hex_25.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_CoeffSingleEq
import Definitions.hex_d1.hex_73.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_JacobianNonzeroSplittingOfProductStatement
import Definitions.hex_2c.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HarmonicValueIntegralPointEqValueOnBiextensionCoStatement
import Definitions.hex_87.hex_91.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralChartFormalBiextensionGaugeBoundStatement
import Definitions.hex_83.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_RegularSectionIntegralGermUniqueScaleStatement
import Definitions.hex_9c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupPointsOfIntegralChartSpecStatement
import Definitions.hex_5d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_KillsFormalPointsIffMemCoordinateKernelStatement
import Definitions.hex_a0.hex_71.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FiniteHeightFormalGroupUniformisedModelStatement
import Definitions.hex_44.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SplitKernelFormalGroupOfRationalTorsionStatement
import Definitions.hex_0c.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsTranslateUnitSymmetricFormalGroupPointStatement
import Definitions.hex_24.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SumHarmonicValuesFormalKernelSimilitude
import Theorems.hex_e8.hex_7a.Thm_GlobalTheory_PlaceInt_FormSum_sm_one
import Theorems.hex_d0.hex_f7.Thm_GlobalTheory_PlaceInt_FormSum_copy_shift
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_a9.hex_90.Thm_GlobalTheory_IsGradedMap_shift
import Theorems.hex_b2.hex_71.Thm_GlobalTheory_IsHilbertPoly_shift
import Theorems.hex_f2.hex_62.Thm_GlobalTheory_PlaceInt_MatAct_sm_pt
import Theorems.hex_60.hex_c6.Thm_GlobalTheory_PlaceInt_ShiftPf_evV_hom
import Theorems.hex_3b.hex_22.Thm_GlobalTheory_PlaceInt_ShiftPf_shift_equiv
import Theorems.hex_79.hex_fb.Thm_GlobalTheory_PlaceInt_ShiftPf_sm_pt
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory GlobalTheory.PlaceInt GlobalTheory.PlaceInt.FormSum
open GlobalTheory.PlaceInt.ShiftPf
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
  {d : ℕ} {O : Type} [CommRing O] [StarRing O] (B : FB V d O) {n : ℕ}
namespace GlobalTheory.PlaceInt.FormSum
theorem _root_.solution {α : Fin n → Fin d → V} (hα : ∀ b, Small (α b)) (u f : Fin n → PS V 1 d) :
    ∏ b, evV (n := n) ![pt V d b] (u b * shift B.G.F (fun _ => α b) (f b)) =
      (∏ b, evV (n := n) ![pt V d b] (u b)) * shift B.G.F α (∏ b, evV (n := n) ![pt V d b] (f b)) := by
  have hmul : ∀ b (x y : PS V 1 d), evV (n := n) ![pt V d b] (x * y) =
      evV (n := n) ![pt V d b] x * evV (n := n) ![pt V d b] y := by
    intro b x y
    obtain ⟨ψ, -, hψ⟩ := evV_hom (sm_one (n := n) (sm_pt (V := V) (d := d) b))
    rw [hψ, hψ, hψ, _root_.map_mul]
  obtain ⟨ψ, hψ⟩ := shift_equiv B hα
  calc ∏ b, evV (n := n) ![pt V d b] (u b * shift B.G.F (fun _ => α b) (f b))
      = ∏ b, (evV (n := n) ![pt V d b] (u b) * ψ (evV (n := n) ![pt V d b] (f b))) := by
        refine Finset.prod_congr rfl (fun b _ => ?_)
        rw [hmul, copy_shift B hα, hψ]
    _ = _ := by rw [Finset.prod_mul_distrib, hψ, _root_.map_prod]
end GlobalTheory.PlaceInt.FormSum
