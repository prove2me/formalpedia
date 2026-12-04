-- Prove2me | solution 1 for GlobalTheory.FlagMod.tanPull_toModel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T04:33:40.283187+00:00
-- url     : https://prove2.me/submissions/9ae20236-1a93-4cf8-99c2-805d7a695402

import Mathlib
import Definitions.hex_8c.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueSubMemInitSpan
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_40.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_FrMapComp
import Definitions.hex_c0.hex_21.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_IndepPts
import Definitions.hex_94.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ModelChartLiftCoordsGeneratorIndep
import Definitions.hex_87.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieBasisCoordinatesBijectiveTangent
import Definitions.hex_b9.hex_be.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsCombAtIffCoordinateCombination
import Definitions.hex_46.hex_99.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsEigenvectorIffLieBasisCoordinates
import Definitions.hex_59.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFrPtTie
import Definitions.hex_50.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_TieBaseChange
import Definitions.hex_ba.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_AppLEInjective
import Definitions.hex_0c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FrameBorelGroupoidProperties
import Definitions.hex_46.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_EvaluationLawsGenericFramesAtlasHold
import Definitions.hex_35.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointBaseChangeUniqueReflIff
import Definitions.hex_01.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeCommBaseChange
import Definitions.hex_19.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LowerTriIsUnitDet
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_97.hex_51.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsAlgHomOfComp
import Theorems.hex_64.hex_c7.Thm_GlobalTheory_FlagMod_toModel_eq_iff
import Theorems.hex_c3.hex_0b.Thm_Formalism_L2_Pj_dualMap_comp_alg
import Theorems.hex_3b.hex_c0.Thm_GlobalTheory_Frames_EigenBaseChange_dualMap_comp_alg
import Theorems.hex_f8.hex_e4.Thm_GlobalTheory_Frames_FramedBaseChange_dualMap_comp_alg
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_e8.hex_b9.Thm_P2M_GlobalTheory_Frames_NonzeroGenerates_spMap_comp__4a0bc5d1b73d
import Theorems.hex_f7.hex_9e.Thm_P2M_GlobalTheory_Frames_SecCalc_spMap_comp__7a01e427db9f
import Theorems.hex_b3.hex_1a.Thm_P2M_GlobalTheory_LiftBaseChange_spMap_comp__61d589053ff2
import Theorems.hex_cd.hex_76.Thm_P2M_GlobalTheory_SecGlue_spMap_comp__8f671bc530ae
import Theorems.hex_0f.hex_ab.Thm_P2M_GlobalTheory_TanMod_spMap_comp__ec2060aa7fa9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagMod
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv mkT tanM_ext tv_mem actR)
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β}
variable {S S' : Type} [CommRing S] [CommRing S']
namespace GlobalTheory.FlagMod
theorem _root_.solution (φ : S →+* S') (y : Sp S ⟶ Xo.XF c) {x₀ : Sp S ⟶ Xo.X} (h₀ : y ≫ pullback.fst _ _ = x₀)
    {x : Sp S ⟶ Y.X} (hx : y ≫ Y.j = x) {w : Sp (DualNumber S) ⟶ Xo.univ.t.G.left} (hw : IsTanAt x₀ w)
    {y' : Sp S' ⟶ Xo.XF c} (ey : spMap φ ≫ y = y') {x₀' : Sp S' ⟶ Xo.X} (h₀' : y' ≫ pullback.fst _ _ = x₀')
    {x' : Sp S' ⟶ Y.X} (hx' : y' ≫ Y.j = x') (e : spMap φ ≫ x = x') {w' : Sp (DualNumber S') ⟶ Xo.univ.t.G.left}
    (hw' : IsTanAt x₀' w') (ew : w' = spMap (dualMap φ) ≫ w) :
    tanPull φ e (toModel Y y h₀ hx hw) = toModel Y y' h₀' hx' hw' := by
  refine ((toModel_eq_iff y' h₀' hx' hw' _).2 ⟨spMap (dualMap φ) ≫ liftTan Y y (h₀ ▸ hw), ?_, ?_, ?_⟩).symm
  · rw [Category.assoc, liftTan_over, ← ey, ← Category.assoc, ← Category.assoc, spMap_comp', spMap_comp',
      dualMap_comp_alg]
  · rw [Category.assoc, liftTan_univ, ew]
  · rw [Category.assoc]; rfl
end GlobalTheory.FlagMod
