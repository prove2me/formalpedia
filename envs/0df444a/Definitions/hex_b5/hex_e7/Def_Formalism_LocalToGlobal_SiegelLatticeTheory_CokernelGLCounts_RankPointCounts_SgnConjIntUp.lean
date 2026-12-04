-- Prove2me | Definitions.hex_b5.hex_e7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SgnConjIntUp
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SgnConjIntUp
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T07:07:59.283479+00:00
-- url     : https://prove2.me/theorems/b5e7ad6a-cbae-52f4-9ed0-22a1da5c8650
-- title:
--   Sgn Conj Int Up
-- statement:
--   Definitions and structural lemmas for Sgn Conj Int Up, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SgnConjIntUp.lean

import Mathlib
import Definitions.hex_be.hex_99.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FrFacInvMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix
namespace Formalism.L2.SG.Pf.FibQ
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups PI.PairValDefs PI.NRCW IsDedekindDomain
  Formalism.L2.SG.TermLoc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section ModeL
variable {D : D7} (Z : LocDat D) (p : PlF D)
end ModeL
end Formalism.L2.SG.Pf.FibQ


