-- Prove2me | Definitions.hex_ad.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameEigenvectorColumnForm
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameEigenvectorColumnForm
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T22:48:50.678738+00:00
-- url     : https://prove2.me/theorems/ada0783c-938b-591a-838a-f42fb2fc27bd
-- title:
--   Witt Frame Eigenvector Column Form
-- statement:
--   Definitions and structural lemmas for Witt Frame Eigenvector Column Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittFrameEigenvectorColumnForm.lean

import Mathlib
import Definitions.hex_9f.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIdTorusEltOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.StdPar GlobalTheory.IdTorus
open Formalism.UG (cT)
open GlobalTheory.Doubling (absE conjUnit)
open scoped TensorProduct
namespace GlobalTheory.TorusCentRow
end GlobalTheory.TorusCentRow


