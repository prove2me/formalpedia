-- Prove2me | Definitions.hex_1d.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumACorr
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumACorr
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T15:14:20.583663+00:00
-- url     : https://prove2.me/theorems/1d6f2fea-ace2-564b-a8b1-3a3f2fb03739
-- title:
--   Ls Datum ACorr
-- statement:
--   Definitions and structural lemmas for Ls Datum ACorr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LsDatumACorr.lean

import Mathlib
import Definitions.hex_ca.hex_29.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumAInj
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
section CorrLemmas
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V) {r : ℕ}
end CorrLemmas
end Formalism.L2.SG.LsDatumA


