-- Prove2me | solution 2 for GlobalTheory.Models.exists_localSystems_ample
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T06:39:39.304536+00:00
-- url     : https://prove2.me/submissions/9d1de5f4-b0a0-4571-aa8c-31fc66134aa7

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_27.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_TopAmpExists
import Definitions.hex_5e.hex_b6.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ArcFamSt
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_a0.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLocalModelSystemAmpleFramesFullLevelStatement
import Definitions.hex_3c.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RaisedModelFiniteCoverAmpleFramesStatement
import Definitions.hex_ab.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LocalModelSystemTransitionSiegelClausesStatement
import Definitions.hex_d7.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelStructureConditionsAndSplitFibresStatement
import Definitions.hex_69.hex_53.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGlobalModelOfLocalModelsStatement
import Definitions.hex_39.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PrimeToPartLevelExistsUniqueMono
import Definitions.hex_2d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CoefficientFieldIntegersDedekindFractionField
import Definitions.hex_26.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLocalModelSystemsAmpleFrames
import Theorems.hex_5a.hex_33.Thm_GlobalTheory_CoeffRings_coeff_isDedFrac
import Theorems.hex_31.hex_47.Thm_GlobalTheory_Models_primeToPart_spec
import Theorems.hex_8e.hex_ee.Thm_GlobalTheory_T_exists_global_model_of_local_models
import Theorems.hex_33.hex_64.Thm_GlobalTheory_T_exists_localModelSystem_ampleFrames_fullLevel
import Theorems.hex_34.hex_14.Thm_GlobalTheory_T_localModelSystem_transition_siegel_clauses
import Theorems.hex_46.hex_ae.Thm_GlobalTheory_T_localModel_oneModel_and_splitFibres
import Theorems.hex_df.hex_64.Thm_GlobalTheory_T_raised_model_finite_cover_ample_frames


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models GlobalTheory.ZM
open GlobalTheory GlobalTheory.Models
namespace GlobalTheory.Models
theorem _root_.solution :
    GlobalTheory.LN.HomExtSt → Out.Laws → Out.Laws2 → Out.Laws3 → TopAmpExists → N1 → GlobalTheory.LN.ModelsSt := by
  intro hext hL hL2 hL3 htop hN1 E _ _ _ H D hpq Xo
  obtain ⟨-, hN⟩ := hN1
  have hlev : ToroidalLevelCompatibility (H := H) (D := D) := (hN E H D hpq).1

  obtain ⟨S, hS⟩ := GlobalTheory.T.exists_localModelSystem_ampleFrames_fullLevel hext hL hL2 hL3 htop E H D Xo hpq hlev
  refine ⟨S.Y, fun p W hp hW => ⟨GlobalTheory.T.localModelSystem_transition_siegel_clauses hext hL hL2 hL3 E H D Xo hpq hlev S p W hp hW, fun i => ?_⟩,
    GlobalTheory.T.exists_global_model_of_local_models hext hL hL2 hL3 E H D Xo hpq hlev S⟩
  refine ⟨(GlobalTheory.T.localModel_oneModel_and_splitFibres hext hL hL2 hL3 E H D Xo hpq hlev S p W hp hW i).2, ?_⟩

  obtain ⟨l₀, h₀, hr⟩ := S.raises p W hp hW i
  obtain ⟨k, hk⟩ := hS (S.ch p)
  have hc := (GlobalTheory.CoeffRings.coeff_isDedFrac E H i.l i.c).2.2.2 p W hp hW
  have hcop : (S.n (S.ch p)).Coprime p := (Nat.coprime_primes (S.aux _).1 hp).2 (S.ch_ne p)
  exact GlobalTheory.T.raised_model_finite_cover_ample_frames hL hL2 hL3 E H D Xo (S.n (S.ch p)) (S.n (S.ch p) ^ S.J (S.ch p)) k (S.T (S.ch p)) hlev
    l₀ i.l (S.B (S.ch p) l₀ h₀.1) i.c _ (i.c.V W).subtype (S.Y p W hp hW i) (S.aux _).1 (S.aux _).2.1
    ⟨_, rfl⟩ (hc.2.1 _ hcop) ((GlobalTheory.Models.primeToPart_spec E H p hp).2.1 i.l l₀ h₀).1 hc.1 hr hk
end GlobalTheory.Models
