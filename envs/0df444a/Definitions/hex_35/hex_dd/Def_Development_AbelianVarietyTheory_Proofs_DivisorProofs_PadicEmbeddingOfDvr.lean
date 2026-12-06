-- Prove2me | Definitions.hex_35.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicEmbeddingOfDvr
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicEmbeddingOfDvr
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T00:52:37.330183+00:00
-- url     : https://prove2.me/theorems/35dd7b04-b9e3-5100-9cc1-69018deca6e1
-- title:
--   Padic Embedding Of Dvr
-- statement:
--   Definitions and structural lemmas for Padic Embedding Of Dvr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicEmbeddingOfDvr.lean

import Mathlib
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_a9.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEmbeddingPadicComplexInt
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
open NumberField IsDedekindDomain Formalism.L2.Pj
namespace GlobalTheory.EmbedReadsValuation
section Dvr
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
variable {C : Type} [NormedField C] (eF : FractionRing V →+* C)
end Dvr
end GlobalTheory.EmbedReadsValuation


