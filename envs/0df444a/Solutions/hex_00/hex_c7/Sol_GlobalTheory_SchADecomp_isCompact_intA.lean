-- Prove2me | solution 1 for GlobalTheory.SchADecomp.isCompact_intA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T10:55:58.10074+00:00
-- url     : https://prove2.me/submissions/66055b04-711a-4f41-9caf-2aba93faf121

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_6e.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqFinsetSumPureTensorCosetIndicator
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_ec.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzFinitePureTensors
import Theorems.hex_2f.hex_1f.Thm_GlobalTheory_SchADecomp_intA_eq_range
import Theorems.hex_14.hex_69.Thm_GlobalTheory_AdelicUnitaryTop_compactSpace_adicCompletionIntegers
import Theorems.hex_df.hex_fc.Thm_GlobalTheory_Doubling_IsRightSmooth_continuous
import Theorems.hex_96.hex_dd.Thm_GlobalTheory_Grow_RapidDec_continuous
import Theorems.hex_70.hex_62.Thm_GlobalTheory_Mass_IsFinProj_continuous
import Theorems.hex_72.hex_25.Thm_GlobalTheory_RealWeil_IsHeis_continuous
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.SchADecomp
open Topology Filter
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.SchADecomp
theorem _root_.solution : IsCompact ((intA F : AddSubgroup _) : Set (FiniteAdeleRing (𝓞 F) F)) := by
  haveI : CompactSpace (∀ v : Pl F, ((v.adicCompletionIntegers F : Set (v.adicCompletion F)))) :=
    @Pi.compactSpace _ _ _ (fun v => GlobalTheory.AdelicUnitaryTop.compactSpace_adicCompletionIntegers F v)
  rw [intA_eq_range]
  have hc := (RestrictedProduct.isOpenEmbedding_structureMap (R := fun v : Pl F => v.adicCompletion F)
    (A := fun v => (v.adicCompletionIntegers F : Set (v.adicCompletion F)))
    (fun v => Valued.isOpen_integer _)).continuous
  exact isCompact_range hc
end GlobalTheory.SchADecomp
