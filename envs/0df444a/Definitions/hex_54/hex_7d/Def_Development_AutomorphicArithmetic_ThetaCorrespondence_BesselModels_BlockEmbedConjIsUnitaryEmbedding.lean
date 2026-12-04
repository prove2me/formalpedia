-- Prove2me | Definitions.hex_54.hex_7d.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_BlockEmbedConjIsUnitaryEmbedding
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_BlockEmbedConjIsUnitaryEmbedding
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T10:47:13.641972+00:00
-- url     : https://prove2.me/theorems/547d21f5-0c67-5bda-ac31-e2fb48b4acda
-- title:
--   Block Embed Conj Is Unitary Embedding
-- statement:
--   Definitions and structural lemmas for Block Embed Conj Is Unitary Embedding, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/BlockEmbedConjIsUnitaryEmbedding.lean

import Mathlib
import Definitions.hex_1c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFrameTranslatedPerpOfIsFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.RealBessel GlobalTheory.BesselMapOne Formalism.L2.Theta GlobalTheory.SmVec
noncomputable section
namespace UpperTheory.Lit.Bur.BlockEmb
open PI.UpqRep PI.HwUniqW
end UpperTheory.Lit.Bur.BlockEmb
open Matrix GlobalTheory.RealBessel GlobalTheory.BesselMapOne Formalism.L2.Theta GlobalTheory.SmVec


