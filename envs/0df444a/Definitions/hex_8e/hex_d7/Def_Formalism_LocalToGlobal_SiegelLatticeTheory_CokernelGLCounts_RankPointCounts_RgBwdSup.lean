-- Prove2me | Definitions.hex_8e.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RgBwdSup
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RgBwdSup
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T19:50:48.357592+00:00
-- url     : https://prove2.me/theorems/8ed77f9a-baa0-53a8-82f0-62f56ed2f771
-- title:
--   Rg Bwd Sup
-- statement:
--   Definitions and structural lemmas for Rg Bwd Sup, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RgBwdSup.lean

import Mathlib
import Definitions.hex_1a.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RGHyp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
namespace Formalism.L2.SG.LsDatumA
open Formalism.MainNotions.S.Loc
section RG7
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V) {r : ℕ}
end RG7
end Formalism.L2.SG.LsDatumA


