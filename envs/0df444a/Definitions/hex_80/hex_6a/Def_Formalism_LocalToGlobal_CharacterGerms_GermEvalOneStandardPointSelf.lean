-- Prove2me | Definitions.hex_80.hex_6a.Def_Formalism_LocalToGlobal_CharacterGerms_GermEvalOneStandardPointSelf
-- name    : Formalism_LocalToGlobal_CharacterGerms_GermEvalOneStandardPointSelf
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T08:34:27.819673+00:00
-- url     : https://prove2.me/theorems/806a72e3-b4a4-4d96-8b6d-33cb89e5d7f8
-- title:
--   Germ Eval One Standard Point Self
-- statement:
--   Definitions and structural lemmas for Germ Eval One Standard Point Self, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/GermEvalOneStandardPointSelf.lean

import Definitions.hex_b5.hex_ae.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroDoubleMultiplicationPair
import Definitions.hex_34.hex_e7.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGmExLem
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
namespace Formalism.L2.FormalSeriesBounds.MulLFrob
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C] [CharZero C] {dd : ℕ}
def JF (G : FGLaw C dd) : Matrix (Fin dd) (Fin dd) (PS C 1 dd) :=
  fun k i => ev (n := 1) ![pt C dd 0, 0] (pderiv C ((1 : Fin 2), i) (G.F k))
def Jac (P : Pt C 1 dd) : Matrix (Fin dd) (Fin dd) (PS C 1 dd) :=
  fun k i => pderiv C ((0 : Fin 1), i) (P k)
def cmp (P : Pt C 1 dd) (A : Matrix (Fin dd) (Fin dd) (PS C 1 dd)) : Matrix (Fin dd) (Fin dd) (PS C 1 dd) :=
  fun k i => ev ![P] (A k i)
end Formalism.L2.FormalSeriesBounds.MulLFrob
namespace Formalism.L2.FormalSeriesBounds
open MulLFrob MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
end Formalism.L2.FormalSeriesBounds


