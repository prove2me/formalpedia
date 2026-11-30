-- Prove2me | Definitions.hex_2c.hex_c7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CircleEqOneOfRePos
-- name    : Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CircleEqOneOfRePos
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T20:02:53.366063+00:00
-- url     : https://prove2.me/theorems/2cc7a8a0-c896-43f5-b663-2f50ebe5c575
-- title:
--   Circle Eq One Of Re Pos
-- statement:
--   Definitions and structural lemmas for Circle Eq One Of Re Pos, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/CircleEqOneOfRePos.lean

import Definitions.hex_eb.hex_40.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ExistsSplitIdem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology
namespace Formalism.IndefR.Fin.U1
section Defs
variable {K : Type*} [Field K]
def nrm (Δ p r : K) : K := p * p - Δ * (r * r)
def cAq (Δ a b p r : K) : K := (a * (p * p + Δ * (r * r)) - Δ * b * (2 * p * r)) / nrm Δ p r
def cBq (Δ a b p r : K) : K := (b * (p * p + Δ * (r * r)) - a * (2 * p * r)) / nrm Δ p r
end Defs
section Loc
variable {K : Type*} [NormedField K]
end Loc
end Formalism.IndefR.Fin.U1
end


