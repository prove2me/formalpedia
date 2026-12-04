-- Prove2me | Definitions.hex_06.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CplxNF
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CplxNF
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T16:11:56.287398+00:00
-- url     : https://prove2.me/theorems/06daf5bc-7c31-53b9-b338-3e76427c33ea
-- title:
--   Cplx NF
-- statement:
--   Definitions and structural lemmas for Cplx NF, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/CplxNF.lean

import Mathlib
import Definitions.hex_17.hex_b8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SpanAtMono
import Definitions.hex_80.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KappaEndpoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical InnerProductSpace
open MeasureTheory NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.MainNotions.KappaEndpoints Formalism.MainNotions.LatticeGluingRadicals Formalism.MainNotions.BridgeLemma
namespace PI.SchurPlaces
open Formalism.L2.SG.KappaOffDiagonal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end PI.SchurPlaces


