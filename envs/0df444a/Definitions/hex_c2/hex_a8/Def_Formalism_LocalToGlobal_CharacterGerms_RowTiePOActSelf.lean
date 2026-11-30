-- Prove2me | Definitions.hex_c2.hex_a8.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOActSelf
-- name    : Formalism_LocalToGlobal_CharacterGerms_RowTiePOActSelf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T11:22:22.830378+00:00
-- url     : https://prove2.me/theorems/c2a8a483-6235-5d42-8c38-6cc0fec8a95b
-- title:
--   Row Tie POAct Self
-- statement:
--   Definitions and structural lemmas for Row Tie POAct Self, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePOActSelf.lean

import Definitions.hex_05.hex_aa.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOAct
import Definitions.hex_a9.hex_6f.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTSelf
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
namespace OActSelf
open PartialDerivEval LogEx OActLog OActSg OAct
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
def actCv (Y : FBChart C V O dd) (β : O) (γ : Fin dd → PowerSeries C) : Fin dd → PowerSeries C :=
  fun j => alongCv γ (un1 (Y.B.A.act β j))
section Col
variable (Y : FBChart C V O dd) (β : O) {γ : Fin dd → PowerSeries C} (hγ : IsCv V γ)
include hγ
end Col
section Chars
variable {Y : FBChart C V O dd} {d : ℕ} {I0 : Type} [Fintype I0]
end Chars
end OActSelf
end Formalism.L2.FormalSeriesBounds


