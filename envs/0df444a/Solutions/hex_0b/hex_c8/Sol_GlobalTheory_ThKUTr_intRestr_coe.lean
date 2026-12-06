-- Prove2me | solution 1 for GlobalTheory.ThKUTr.intRestr_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:15:15.977009+00:00
-- url     : https://prove2.me/submissions/96589c53-a6fd-431a-bb25-43ed1d618f86

import Mathlib
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombineApply
import Definitions.hex_ae.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedCmData
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Matrix TensorProduct
open GlobalTheory GlobalTheory.ThKUTr
namespace GlobalTheory.ThKUTr
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (σ : E →ₐ[F] E) (x : 𝓞 E) :
    algebraMap (𝓞 E) E (intRestr σ x) = σ (algebraMap (𝓞 E) E x) := rfl
end GlobalTheory.ThKUTr
