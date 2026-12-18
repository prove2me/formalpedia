-- Prove2me | solution 1 for GlobalTheory.UTautData.twist_keeps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T00:59:03.765487+00:00
-- url     : https://prove2.me/submissions/332c88c5-cac6-4857-9e4c-b28676f16eeb

import Mathlib
import Definitions.hex_ad.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsMonoFamNontrivial
import Definitions.hex_ce.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EvenDefect
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_c6.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsScalarFormTraceForm
import Definitions.hex_3f.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TraceFormTwistIsoOfPullback
import Definitions.hex_b9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPullbackDegPreStrictLineBundleIso
import Definitions.hex_65.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValEqOfAppInjective
import Definitions.hex_06.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TauBimultOfIsPullDeg
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_01.hex_20.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_BetaAtClosedPoint
import Definitions.hex_dc.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FromBaseAlt
import Definitions.hex_92.hex_93.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUnifOfIsMumfordOf
import Definitions.hex_aa.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodsInCoordinatesFromBasePullDeg
import Definitions.hex_ac.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToUnitTKLeft
import Definitions.hex_54.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsLastFurther
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GensOfPsiUnitOn
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_81.hex_af.Thm_GlobalTheory_TauTwist_psiEven_twist
import Theorems.hex_fc.hex_d9.Thm_GlobalTheory_TauTwist_psi_weight_zero_twist
import Theorems.hex_40.hex_dc.Thm_GlobalTheory_TauTwist_tauBimult_twist
import Theorems.hex_74.hex_97.Thm_GlobalTheory_ThetaFamily_IsFibreFrame_rescale


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UTautData
namespace GlobalTheory.UTautData
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] (D : DegPre R) {O : Type} [CommRing O] [StarRing O]
    [Module O D.X] (oa : D.OAct O) (w0 : O) (hw : w0 + star w0 = 1) (he : D.PsiEven) (hb : D.TauBimult)
    (hW : TraceFormTwistIso D oa w0) (T : D.X → D.X → (FractionRing R)ˣ) (hs : GlobalTheory.TauTwist.IsScalarForm O T)
    (g : D.X → (FractionRing R)ˣ) (hg : g = fun y => T y (w0 • y)) :
    letI : Module O (GlobalTheory.PolDeg.rescale D g).X := ‹Module O D.X›
    (GlobalTheory.PolDeg.rescale D g).PsiEven ∧ (GlobalTheory.PolDeg.rescale D g).TauBimult ∧
      ∃ oa1 : (GlobalTheory.PolDeg.rescale D g).OAct O, oa1.onB = oa.onB ∧ TraceFormTwistIso (GlobalTheory.PolDeg.rescale D g) oa1 w0 := by
  subst hg
  exact ⟨GlobalTheory.TauTwist.psiEven_twist hs w0 he, GlobalTheory.TauTwist.tauBimult_twist hw hs hb,
    GlobalTheory.TauTwist.twistAct hw hs oa, rfl, GlobalTheory.TauTwist.psi_weight_zero_twist hw hs hW⟩
end GlobalTheory.UTautData
