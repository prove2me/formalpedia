-- Prove2me | Definitions.hex_01.hex_9c.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_FSatakeA
-- name    : Formalism_SatakeDualWeyl_AdelicIwasawaHecke_FSatakeA
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-22T17:25:16.287802+00:00
-- url     : https://prove2.me/theorems/019c1c19-44c6-4cba-ba9c-0f978a831d42
-- title:
--   FSatake A
-- statement:
--   Definitions and structural lemmas for FSatake A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SatakeDualWeyl/AdelicIwasawaHecke/FSatakeA.lean

import Definitions.hex_44.hex_d5.Def_Formalism_SatakeDualWeyl_StatementF
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.UG
noncomputable section
namespace Formalism.UG.P
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
end Formalism.UG.P


