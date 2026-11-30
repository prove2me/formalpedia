-- Prove2me | Definitions.hex_6c.hex_3b.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroMultiplicationEval
-- name    : Formalism_LocalToGlobal_CharacterGerms_ConstantZeroMultiplicationEval
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T22:54:19.207987+00:00
-- url     : https://prove2.me/theorems/6c3b91e5-5767-448d-b6e1-a357c20db8cb
-- title:
--   Constant Zero Multiplication Eval
-- statement:
--   Definitions and structural lemmas for Constant Zero Multiplication Eval, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroMultiplicationEval.lean

import Definitions.hex_59.hex_6d.Def_Formalism_LocalToGlobal_CharacterGerms_CoordinatePointConstantCoeff
import Definitions.hex_36.hex_24.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroSecondCoordinate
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
namespace UnitSeriesFrobeniusLemmas
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries PartialDerivEval LMulP
section Gen
variable {C : Type} [Field C] {V : VF C}
end Gen
section Main
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {d : ℕ}
  (Y : FBChart C V O d)
def Lz : Pt C 2 d := comp1 (Y.nmul V.l) (pt C d 1)
def EL : Fin 2 → Pt C 2 d := ![pt C d 0, Lz Y]
def Mz (j k : Fin d) : PS C 2 d := ev (n := 2) ![pt C d 1, 0] (pderiv C ((1 : Fin 2), k) (Y.B.G.F j))
def Gk (k : Fin d) : PS C 2 d :=
  (∑ j, Mz Y j k * pderiv C ((1 : Fin 2), j) Y.h) + ev (n := 2) ![pt C d 0] (Y.sgP (Pi.single k 1))
def HH : PS C 2 d := ev (EL Y) Y.h - MvPowerSeries.C (V.l : C) * Y.h
end Main
end UnitSeriesFrobeniusLemmas
end Formalism.L2.FormalSeriesBounds


