-- Prove2me | Definitions.hex_36.hex_24.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroSecondCoordinate
-- name    : Formalism_LocalToGlobal_CharacterGerms_ConstantZeroSecondCoordinate
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T22:34:43.384878+00:00
-- url     : https://prove2.me/theorems/362450e5-3b00-4e2d-b034-f02d512b88b0
-- title:
--   Constant Zero Second Coordinate
-- statement:
--   Definitions and structural lemmas for Constant Zero Second Coordinate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroSecondCoordinate.lean

import Definitions.hex_9f.hex_d5.Def_Formalism_LocalToGlobal_CharacterGerms_UnitSeriesFrobenius
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_59.hex_96.Def_Formalism_DropLevelBounds_ConstantCoeffVanishing_UbintConstantCoeffEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
namespace Formalism.L2.FormalSeriesBounds
namespace UnitSeriesProduct
open PartialDerivEval
section Inv
variable {C : Type} [Field C] {V : VF C}
end Inv
section Exp
variable {C : Type} [Field C] [CharZero C] {dd : ℕ}
end Exp
section Geo
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
  (Y : FBChart C V O dd)
abbrev NN (k : ℕ) : Pt C 2 dd := comp1 (Y.nmul k) (pt C dd 1)
abbrev AA (k : ℕ) : Fin 3 → Pt C 2 dd := ![pt C dd 0, NN Y k, pt C dd 1]
abbrev HH (P : Pt C 2 dd) : PS C 2 dd := ev ![pt C dd 0, P] Y.h
end Geo
end UnitSeriesProduct
end Formalism.L2.FormalSeriesBounds


