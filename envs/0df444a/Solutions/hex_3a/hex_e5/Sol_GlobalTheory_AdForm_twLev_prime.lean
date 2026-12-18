-- Prove2me | solution 1 for GlobalTheory.AdForm.twLev_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-17T23:21:30.510708+00:00
-- url     : https://prove2.me/submissions/76e67afc-f25d-4c0d-8f90-648e5bff4309

import Mathlib
import Definitions.hex_e3.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TwTransAlt
import Definitions.hex_67.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPointsLieOverDistinctPlacesStatement
import Definitions.hex_34.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StandardPairStabiliserMemChartLevelStatement
import Definitions.hex_de.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ChartCharacterTrivialOnStandardPairStabilizerStatement
import Definitions.hex_20.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ChartLevelComponentFixesStandardPairStatement
import Definitions.hex_3f.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryAdelicPointEqProdSplitComponentsMulOffStatement
import Definitions.hex_35.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TwistLevelStabiliserAtLevelPrimeProof
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_42.hex_0b.Thm_GlobalTheory_T_chartCharacter_trivial_on_standardPairStabilizer
import Theorems.hex_be.hex_1a.Thm_GlobalTheory_T_chartLevel_component_fixes_standardPair
import Theorems.hex_68.hex_e2.Thm_GlobalTheory_T_splitPoints_lie_over_distinct_places
import Theorems.hex_74.hex_58.Thm_GlobalTheory_T_standardPair_stabiliser_mem_chartLevel
import Theorems.hex_05.hex_56.Thm_GlobalTheory_T_unitaryAdelicPoint_eq_prod_splitComponents_mul_off
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.L2.Ker
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.SeeSaw GlobalTheory.LatPair GlobalTheory.SplitWeil
open GlobalTheory.Unf GlobalTheory.Grow GlobalTheory.FinPl ValuativeRel IsLocalRing
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.AdForm
theorem _root_.solution : GlobalTheory.AdForm.TwLev' := by
  intro B X I hOk hPins l Z u a Ch A hA k _ _ _ _ ι p β Q L hS J hJ hJall j hj b
  refine ⟨fun i g hg => ⟨GlobalTheory.T.standardPair_stabiliser_mem_chartLevel I hOk hPins l Z u a Ch A hA k ι p β Q L hS j hj b i g hg,
    GlobalTheory.T.chartCharacter_trivial_on_standardPairStabilizer I hOk hPins l Z u a Ch A hA k ι p β Q L hS j hj b i g hg _⟩, fun κ hκ => ?_⟩
  obtain ⟨g, hg1, κ', hκ', heq⟩ := GlobalTheory.T.unitaryAdelicPoint_eq_prod_splitComponents_mul_off (I.rec7 l Z) ((I.rec7 l Z).sp.X j) k ι p _ (β j)
    (GlobalTheory.T.splitPoints_lie_over_distinct_places I hOk hPins l Z u p β Q L hS) J hJ hJall κ
  exact ⟨g, fun i => GlobalTheory.T.chartLevel_component_fixes_standardPair I hOk hPins l Z u a Ch A hA k ι p β Q L hS j hj b κ hκ i (g i) (hg1 i), κ', hκ', heq⟩
end GlobalTheory.AdForm
