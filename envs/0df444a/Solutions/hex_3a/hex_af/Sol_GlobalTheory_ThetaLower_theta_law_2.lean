-- Prove2me | solution 2 for GlobalTheory.ThetaLower.theta_law
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:20:16.618166+00:00
-- url     : https://prove2.me/submissions/96fd725b-e42c-4610-ba27-ce289174bcb7

import Mathlib
import Definitions.hex_86.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ThConst
import Definitions.hex_19.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_IsBlockProd
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_f4.hex_9e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ThetaValCAlpha
import Definitions.hex_76.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_AnChart
import Definitions.hex_bf.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupGenTies
import Definitions.hex_4b.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ThetaWeightBounds
import Definitions.hex_05.hex_2d.Def_Formalism_LocalToGlobal_ProjectiveLattices_SupNDataOfNonneg
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_56.hex_92.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_SupGenTies
import Definitions.hex_67.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_GCauchyHolds
import Definitions.hex_f0.hex_75.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_SemicharUnitFrame
import Definitions.hex_13.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_AppellHumbertSectionEntireWithFactor
import Definitions.hex_f6.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ThetaFunctionTorusL2Norm
import Definitions.hex_76.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_RelabellingGoodEmbeddingIsTypeFn
import Definitions.hex_3c.hex_79.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaRuleValuePeriods
import Definitions.hex_a2.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PolyDerivLevelSqEqAlpha
import Definitions.hex_da.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HmEqDiagonal
import Definitions.hex_ff.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsTorusOfRows
import Definitions.hex_f5.hex_04.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsTorusAtOfIsTorusOf
import Definitions.hex_ea.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PolyDerivProdFockEqTranslate
import Definitions.hex_fe.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsPiActLOfIsTorusOf
import Definitions.hex_3c.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsRepsLevelTranslates
import Definitions.hex_a3.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_DatumNsmulEqZero
import Definitions.hex_75.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_DeterminantBlockProductRenameTorusPolynomial
import Definitions.hex_97.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumLeFinsumOfSurjectsOntoFinset
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_39.hex_cf.Thm_GlobalTheory_EtaAn_isFnOf_entire_factor
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_0f.hex_26.Thm_GlobalTheory_semichar_unit_frame
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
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
open GlobalTheory GlobalTheory.ThetaLower
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.AnVal GlobalTheory.BlockTh GlobalTheory.EtaAn
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.ThetaLower
theorem _root_.solution {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H} {Xo : Moduli Dw l} {c : Coeff l}
    {σ : c.F →+* ℂ} {r : ℕ} {U : Unf Xo c σ r} (hU : IsUnf U) {k : U.Comp} {x : (U.X k).dom} (W : UnfAt U k x)
    (Wu : UnitAt W) (hu : ∀ τ' i', ‖FD.dmin (U.X k).Gm x.1 τ' i'‖ = 1) :
    Differentiable ℂ Wu.θ ∧ ∀ a z, Wu.θ (z + W.Pm a) =
      (((Int.negOnePow ((W.F.Di (W.ik k)).EF a (H.w0 • a)) : ℤˣ) : ℤ) : ℂ) *
        Complex.exp (Real.pi * hermForm Wu.Hm z (W.Pm a) + Real.pi / 2 * hermForm Wu.Hm (W.Pm a) (W.Pm a)) *
          Wu.θ z := by
  have hF : AHFrame W.F (W.ik k) W.Pm Wu.Hm Wu.χl Wu.fr :=
    ⟨Wu.herm, Wu.pos, Wu.c1, Wu.c2, Wu.c3, Wu.c4, fun j hj => by
      rw [← W.pt]; exact Wu.c5 j hj, Wu.c6⟩
  have gen : ∀ (y : Sp ℂ ⟶ Xo.X) (_ : y = W.F.u (W.ik k) W.Pm) (s : LB.Sec (PPx y)),
      IsFnOf W.F (W.ik k) W.Pm Wu.fr y s Wu.θ → Differentiable ℂ Wu.θ ∧ ∀ a z, Wu.θ (z + W.Pm a) =
        Wu.χl (W.Pm a) * Complex.exp (Real.pi * hermForm Wu.Hm z (W.Pm a) +
          Real.pi / 2 * hermForm Wu.Hm (W.Pm a) (W.Pm a)) * Wu.θ z := by
    rintro y rfl s hs
    exact isFnOf_entire_factor E H Dw l Xo _ _ _ W.F (W.ik k) W.Pm Wu.Hm Wu.χl Wu.fr W.per hF s Wu.θ hs
  obtain ⟨h1, h2⟩ := gen (U.un k x).x W.pt (U.un k x).s Wu.c7
  refine ⟨h1, fun a z => ?_⟩
  rw [h2, GlobalTheory.semichar_unit_frame Xo c σ r U hU k x W Wu hu a, Int.cast_negOnePow]
end GlobalTheory.ThetaLower
