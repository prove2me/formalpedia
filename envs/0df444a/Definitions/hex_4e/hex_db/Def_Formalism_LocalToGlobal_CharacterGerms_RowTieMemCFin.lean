-- Prove2me | Definitions.hex_4e.hex_db.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieMemCFin
-- name    : Formalism_LocalToGlobal_CharacterGerms_RowTieMemCFin
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T05:46:55.731804+00:00
-- url     : https://prove2.me/theorems/4edbe510-0823-4435-8153-2c7e285f7a39
-- title:
--   Row Tie Mem CFin
-- statement:
--   Definitions and structural lemmas for Row Tie Mem CFin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTieMemCFin.lean

import Definitions.hex_e1.hex_10.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieMemCHarm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds.RF
open Formalism.IncomingBounds Formalism.L2.Pj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l} [StarRing (𝓞 E)]
variable {C : Type} [Field C] [CharZero C] {V : VF C}
variable {T : CDVR} {io : c.F →+* T.Fr} {y : IntFr Xo c T io} {Orb : Type} [Fintype Orb]
end Formalism.L2.FormalSeriesBounds.RF


