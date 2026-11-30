-- Prove2me | solution 1 for GlobalTheory.TamOne.IntLocComplete.extIdeal_map_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:01:34.337291+00:00
-- url     : https://prove2.me/submissions/c6532382-aceb-4c06-8e02-ab174f10fda4

import Mathlib
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
import Definitions.hex_b6.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_GaussRingCompletionRename
import Definitions.hex_91.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueAlgEquivOfCompatibleQuotient
import Definitions.hex_91.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdicCompleteLocalExtensionIdeal
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2e.hex_1b.Thm_GlobalTheory_GaussCompletion_map_asIdeal
import Theorems.hex_be.hex_b9.Thm_GlobalTheory_SelfDualGenus_locEmb_algebraMap
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdelicU GlobalTheory.TamOne
noncomputable section
open GlobalTheory GlobalTheory.TamOne GlobalTheory.TamOne.IntLocComplete
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
attribute [local instance] ovAlg
namespace GlobalTheory.TamOne.IntLocComplete
theorem _root_.solution (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))) :
    (extIdeal v).map (intLocIncl (E := E) v) =
      (IsLocalRing.maximalIdeal (v.adicCompletionIntegers (maximalRealSubfield E))).map
        (algebraMap (v.adicCompletionIntegers (maximalRealSubfield E)) (intLoc (maximalRealSubfield E) E v)) := by
  rw [← GlobalTheory.GaussCompletion.map_asIdeal, extIdeal, Ideal.map_map, Ideal.map_map]
  congr 1
  ext s
  change (1 : Fv (maximalRealSubfield E) v) ⊗ₜ[maximalRealSubfield E]
      ((algebraMap (𝓞 (maximalRealSubfield E)) (𝓞 E) s : 𝓞 E) : E) =
    ((algebraMap (𝓞 (maximalRealSubfield E)) (v.adicCompletionIntegers (maximalRealSubfield E)) s :
      v.adicCompletionIntegers (maximalRealSubfield E)) : Fv (maximalRealSubfield E) v) ⊗ₜ[maximalRealSubfield E] (1 : E)
  exact GlobalTheory.SelfDualGenus.locEmb_algebraMap v s
end GlobalTheory.TamOne.IntLocComplete
