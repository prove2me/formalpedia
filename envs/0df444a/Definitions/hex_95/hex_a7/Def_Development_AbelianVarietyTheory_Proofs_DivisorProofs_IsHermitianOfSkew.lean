-- Prove2me | Definitions.hex_95.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHermitianOfSkew
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHermitianOfSkew
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T22:49:19.578375+00:00
-- url     : https://prove2.me/theorems/95a78864-39fe-5273-9fb7-1c5aba512b3e
-- title:
--   Is Hermitian Of Skew
-- statement:
--   Definitions and structural lemmas for Is Hermitian Of Skew, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHermitianOfSkew.lean

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_27.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_PosIndexMapEqCardOfCongrDiagonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
namespace GlobalTheory.ThK.HypSplit
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
end GlobalTheory.ThK.HypSplit


