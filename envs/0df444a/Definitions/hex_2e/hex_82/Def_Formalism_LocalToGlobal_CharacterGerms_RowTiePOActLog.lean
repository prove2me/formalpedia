-- Prove2me | Definitions.hex_2e.hex_82.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOActLog
-- name    : Formalism_LocalToGlobal_CharacterGerms_RowTiePOActLog
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T10:59:04.752422+00:00
-- url     : https://prove2.me/theorems/2e82d2d0-c224-5129-bdda-b4200c16b5d1
-- title:
--   Row Tie POAct Log
-- statement:
--   Definitions and structural lemmas for Row Tie POAct Log, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePOActLog.lean

import Definitions.hex_54.hex_15.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLogSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
namespace Formalism.L2.FormalSeriesBounds
namespace OActLog
open PartialDerivEval LogEx
variable {C : Type} [Field C] [CharZero C] {d : ℕ}
def linM (φ : Pt C 1 d) (i j : Fin d) : C := coeff (Finsupp.single ((0 : Fin 1), j) 1) (φ i)
end OActLog
end Formalism.L2.FormalSeriesBounds


