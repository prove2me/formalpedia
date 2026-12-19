-- Prove2me | solution 1 for UpperTheory.Esk.ArchimedeanEmbeddingLemmas.ivL_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T15:51:20.994529+00:00
-- url     : https://prove2.me/submissions/4241588a-842c-49af-ac10-c07e48aad478

import Definitions.hex_06.hex_c6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_IsHolVOf
import Definitions.hex_76.hex_11.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_EmbeddedArchimedeanIdentityEqOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd UpperTheory.V.Sd.Wc Topology
open scoped Matrix
open UpperTheory UpperTheory.Esk UpperTheory.Esk.ArchimedeanEmbeddingLemmas
open UpperTheory.Esk
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
namespace UpperTheory.Esk.ArchimedeanEmbeddingLemmas
theorem _root_.solution (v : InfinitePlace F) (y : Fin 2 → Fin 2 → ℝ) : ivL v y = iv v y := rfl
end UpperTheory.Esk.ArchimedeanEmbeddingLemmas
