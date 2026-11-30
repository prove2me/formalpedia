-- Prove2me | Definitions.hex_59.hex_6d.Def_Formalism_LocalToGlobal_CharacterGerms_CoordinatePointConstantCoeff
-- name    : Formalism_LocalToGlobal_CharacterGerms_CoordinatePointConstantCoeff
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T15:24:50.474706+00:00
-- url     : https://prove2.me/theorems/596d95a0-8c68-4618-adbd-ff294500cd71
-- title:
--   Coordinate Point Constant Coeff
-- statement:
--   Definitions and structural lemmas for Coordinate Point Constant Coeff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/CoordinatePointConstantCoeff.lean

import Definitions.hex_9f.hex_d5.Def_Formalism_LocalToGlobal_CharacterGerms_UnitSeriesFrobenius
import Definitions.hex_7e.hex_8a.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffPowCharFrobenius
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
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
open Classical
namespace Formalism.L2.FormalSeriesBounds
namespace LMulP
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries PartialDerivEval
section Law
variable {C : Type} [Field C] [CharZero C] {d : ℕ} (G : FGLaw C d)
def Mm (j k : Fin d) : PS C 1 d := ev (n := 1) ![pt C d 0, 0] (pderiv C ((1 : Fin 2), k) (G.F j))
end Law
section Alg
variable {C : Type} [Field C] {V : VF C}
end Alg
section Rec
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {d : ℕ}
  (Y : FBChart C V O d)
end Rec
end LMulP
end Formalism.L2.FormalSeriesBounds


