-- Prove2me | Definitions.hex_9a.hex_7b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdCellOffCHoldsOfVol
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdCellOffCHoldsOfVol
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T11:57:47.667676+00:00
-- url     : https://prove2.me/theorems/9a7becf6-aef1-509a-bf59-cf779b7daf8c
-- title:
--   Id Cell Off CHolds Of Vol
-- statement:
--   Definitions and structural lemmas for Id Cell Off CHolds Of Vol, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/IdCellOffCHoldsOfVol.lean

import Definitions.hex_58.hex_0e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_DistinctWordsDistinctParameters
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_2d.hex_41.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagClassConstancy_FlagOfInSFRight
import Definitions.hex_b9.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SubOneMulVecFix
import Definitions.hex_cb.hex_5e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeviTens
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.L2.SG.HidaSetting
namespace Formalism.L2.SG.Pf.IdBlocks2.Conj
variable {n r : ℕ} (ε : Fin n → Bool)
variable (gg : ℕ) (E F : Fin r → Fin n → ℂ) (Z Z' : Fin n → ℂ) (g gi : Matrix (Fin n) (Fin n) ℂ)
end Formalism.L2.SG.Pf.IdBlocks2.Conj
open scoped Classical
open MeasureTheory NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
namespace Formalism.L2.SG.Pf.IdBlocks2.Conj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Rat
variable {D : D7} (X : HidaSetting D)
def Xl (b : ℕ) : Submodule D.host.E (VS D).V := Submodule.span D.host.E (X.eX '' {c | c.1 < b})
variable {X} {u u' : D.what₂.Word} {what₂ rows' : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
end Rat
section Real
variable {D : D7} (X : HidaSetting D) (v : InfinitePlace X.B.I.F)
end Real
end Formalism.L2.SG.Pf.IdBlocks2.Conj
open scoped Classical
open MeasureTheory NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
  Formalism.L2.SG.PoincareInHH.PoincareSetting
namespace Formalism.L2.SG.Pf.IdBlocks2.Lift
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PI.SchurPlaces.Geo
end Formalism.L2.SG.Pf.IdBlocks2.Lift
namespace Formalism.L2.SG.Pf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped Classical
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.IdBlocks Formalism.L2.SG.Full
end Formalism.L2.SG.Pf


