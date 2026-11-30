-- Prove2me | Definitions.hex_00.hex_81.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassClEqSum
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassClEqSum
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T10:07:34.196739+00:00
-- url     : https://prove2.me/theorems/0081f090-67bc-4dbc-b6cc-a394acc30870
-- title:
--   Mass Cl Eq Sum
-- statement:
--   Definitions and structural lemmas for Mass Cl Eq Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/MassClEqSum.lean

import Mathlib
import Definitions.hex_30.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataInst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Formalism.L2.SG.RhoPf
open Formalism.L2.SG.TypedSets
section Abstract
variable {G : Type} [Group G]
end Abstract
section Transport
variable {G G' : Type} [Group G] [Group G']
end Transport
section Count
variable {G α : Type} [Group G]
end Count
end Formalism.L2.SG.RhoPf


