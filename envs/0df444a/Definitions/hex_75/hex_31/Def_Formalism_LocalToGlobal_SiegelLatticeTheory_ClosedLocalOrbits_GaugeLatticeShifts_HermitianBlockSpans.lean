-- Prove2me | Definitions.hex_75.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_HermitianBlockSpans
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_HermitianBlockSpans
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T11:20:24.248368+00:00
-- url     : https://prove2.me/theorems/7531e00b-785b-5680-a2aa-c9ad198d4444
-- title:
--   Hermitian Block Spans
-- statement:
--   Definitions and structural lemmas for Hermitian Block Spans, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/HermitianBlockSpans.lean

import Mathlib
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open Matrix
namespace Formalism.L2.SG.RealObj.HermitianBlockSpans
open Formalism.L2.SG.HidaSetting
variable {n : ℕ} (ε : Fin n → Bool)
variable {r : ℕ}
def blk (e e' : Fin r → Fin n → ℂ) {a : ℕ} (ha : a ≤ r) : Matrix (Fin a) (Fin a) ℂ :=
  Matrix.of fun b c => hJ ε (e (Fin.castLE ha b)) (e' (Fin.castLE ha c))
end Formalism.L2.SG.RealObj.HermitianBlockSpans


