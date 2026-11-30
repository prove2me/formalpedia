-- Prove2me | Definitions.hex_a1.hex_e6.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_LtCNeZero
-- name    : Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_LtCNeZero
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T15:24:36.099468+00:00
-- url     : https://prove2.me/theorems/a1e6f983-80db-5a8d-b175-e44695d822b2
-- title:
--   Lt CNe Zero
-- statement:
--   Definitions and structural lemmas for Lt CNe Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/OrthogonalChartLevels/LtCNeZero.lean

import Definitions.hex_91.hex_aa.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CoeffOneLNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.PairingIndexBounds.F
open Formalism.L2.G.Pend Formalism.MainNotions.FormalGroupSystem
variable {p : ℕ} [Fact p.Prime]
def ltC (g : Formalism.MainNotions.GL3Theta.G1 p) (hLT : LTIso g) : ℂ_[p] := ((g.C.u : ℂ_[p]) * wToC p ((epOf hLT : (Formalism.L2.G.Pend.WW p)ˣ) : Formalism.L2.G.Pend.WW p))⁻¹
end Formalism.L2.PairingIndexBounds.F


