-- Prove2me | Definitions.hex_7c.hex_02.Def_AdaptiveRefresh_Main_Reduction_SchedulerReplayFrameBatch
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerReplayFrameBatch
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-16T14:26:37.993702+00:00
-- url     : https://prove2.me/theorems/7c0245fc-ce32-52a5-9aaf-fbbdba4383c4
-- title:
--   Ledger updates and coordinator invariants for scheduler frame replay
-- statement:
--   Define the ledger row updates, administrative frame, and protected coordinator addresses.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_f5.hex_f2.Def_AdaptiveRefresh_Main_Reduction_SchedulerLedgerInvariant
import Definitions.hex_37.hex_51.Def_AdaptiveRefresh_Main_Reduction_SchedulerPackedRows
import Definitions.hex_b6.hex_af.Def_AdaptiveRefresh_Main_Reduction_SchedulerCalibration
import Definitions.hex_d4.hex_64.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameNormalization
import Definitions.hex_3c.hex_f2.Def_AdaptiveRefresh_Main_Reduction_SchedulerPassInvariant
import Definitions.hex_af.hex_d8.Def_AdaptiveRefresh_Main_Reduction_SchedulerDrawLaw

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

private def ledgerEraseRow (row : ℕ → ℕ → Option Edge) (slot index : ℕ) : ℕ → ℕ → Option Edge :=
  Function.update row slot (Function.update (row slot) index none)

private def ledgerInsertRow (row : ℕ → ℕ → Option Edge) (slot index : ℕ) (edge : Edge) : ℕ → ℕ → Option Edge :=
  Function.update row slot (Function.update (row slot) index (some edge))

end AdaptiveRefresh.Main.Reduction
end

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1150000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

open private wasRemoved isRemoval from Definitions.hex_d4.hex_64.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameNormalization

structure SchedulerAdministrativeFrame (s t : ArithmeticState) : Prop where
  width : t.nr 2 = s.nr 2
  offset : t.nr 56 = s.nr 56
  allocation : t.nr 59 = s.nr 59
  metadata : t.nr 57 = s.nr 57
  logStride : t.nr 41 = s.nr 41
  initializeTag : t.nr 63 = s.nr 63
  inputCursor : t.nr 58 = s.nr 58
  banks : ∀ ctx < 2^s.nr 2, 0 < ctx → ∀ i,
    contextBankView t.nm (s.nr 56) (s.nr 2) ctx i = contextBankView s.nm (s.nr 56) (s.nr 2) ctx i ∧
    contextBankView t.rm (s.nr 56) (s.nr 2) ctx i = contextBankView s.rm (s.nr 56) (s.nr 2) ctx i
  arrays : ∀ i, 3*s.nm 0 < i → i < s.nr 56 → t.nm i = s.nm i ∧ t.rm i = s.rm i
  calibration : SchedulerCalibrationFrame s t

def SchedulerLiveLedger.retirementRows {regs : List (Bool × ℕ)} {batches : List PieceBatch}
    {s : ArithmeticState} (ledger : SchedulerLiveLedger regs batches s) (edits : List PieceEdit) : ℕ :=
  ((batches.filter fun b => wasRemoved edits b.start.key).map fun b => (ledger.nodes (ledger.slot b.start.key)).length).sum

end AdaptiveRefresh.Main.Reduction
end

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

structure BernsteinCoordinatorProtection
    (addresses : List ℕ) (scanStart scanLength retireStart retireLength replayStart replayLength : ℕ) : Prop where
  scan : ∀ pc ∈ addresses, pc < scanStart ∨ scanStart+scanLength ≤ pc
  retire : ∀ pc ∈ addresses, pc < retireStart ∨ retireStart+retireLength ≤ pc
  replay : ∀ pc ∈ addresses, pc < replayStart ∨ replayStart+replayLength ≤ pc

end AdaptiveRefresh.Main.Reduction
end


