-- Prove2me | Definitions.hex_73.hex_8d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MkWEqOfSubMem
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MkWEqOfSubMem
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T15:23:49.267188+00:00
-- url     : https://prove2.me/theorems/738d6b98-7d3a-5d73-bf99-d49b0a88c393
-- title:
--   Mk WEq Of Sub Mem
-- statement:
--   Definitions and structural lemmas for Mk WEq Of Sub Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/MkWEqOfSubMem.lean

import Mathlib
import Definitions.hex_1d.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumACorr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Matrix
namespace Formalism.L2.SG.LsDatumA
open Formalism.MainNotions.S.Loc
section CorrProof
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
end CorrProof
end Formalism.L2.SG.LsDatumA


