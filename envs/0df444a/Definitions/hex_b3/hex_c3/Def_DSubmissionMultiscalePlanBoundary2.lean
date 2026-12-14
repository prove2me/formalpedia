-- Prove2me | Definitions.hex_b3.hex_c3.Def_DSubmissionMultiscalePlanBoundary2
-- name    : DSubmissionMultiscalePlanBoundary2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T13:02:35.844244+00:00
-- url     : https://prove2.me/theorems/b3c3076f-17d7-5e28-b72c-2296a91fd993
-- title:
--   D module Submission.Multiscale.PlanBoundary
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_49.hex_c9.Def_DSubmissionMultiscalePlanRects2
import Definitions.hex_b6.hex_31.Def_DSubmissionMultiscaleBoundaryRAM
import Definitions.hex_e1.hex_7e.Def_DSubmissionMultiscaleTransport
import Definitions.hex_1a.hex_f6.Def_DSubmissionEngineMoves
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility

set_option autoImplicit false

/-! # The complete multiscale boundary plan of one grade pair -/

namespace Multiscale.Shape
open OAI.PowerSaving OAI.PowerSaving.Binary Finset
open Multiscale.Transport
noncomputable section

variable (S : Shape) (B : S.Banks) (m f t src dst : ℕ) (hL : Odd S.L)

/-- The aux chirp of one column. -/
def auxChirpCol (p : Pair m S.auxDim) : F := ∑ i : Fin S.auxDim, p.1 (.inr i) * p.2 (.inr i)

def chirpChart : S.PChart m f := ColumnChart.chart (Equiv.refl _) (S.auxChirpCol m ∘ colSplit)

/-- A chirp phase on `W` labels with `R` rows: a signed diagonal, no bundle axes. -/
def chirpPhase (R : ℕ) : Multiscale.BoundaryRAM.Phase.T :=
  ((AdaptiveDFT.FreeRectangleEndpointsRAM.config (m + S.auxDim) m 0 f 1, R),
    Tape.tab (2 ^ S.labelBits) fun l => (l, (S.chirpChart m f).tape))

def boundaryPlan : Multiscale.BoundaryRAM.Plan.T :=
  let Rs := (2 * t).choose src
  let Rd := (2 * t).choose dst
  let V := 2 ^ (f * (2 * (m + S.auxDim)))
  (((S.chirpPhase m f Rs, Tape.tab S.d fun i => ((f, Rs), S.ingressLevel B m i)),
    (S.freePrepared B m f t src dst,
      (Tape.tab S.d fun i =>
        (((f, Rd), S.egressLevel B m (S.d - 1 - i)), ((Rd, V), S.egressFold B (S.d - 1 - i))),
       S.chirpPhase m f Rd))),
    S.chargedPrepared m f t src dst hL)

/-- All boundary plans, indexed by source and destination grade. -/
def boundaryPlans : Tape (Tape Multiscale.BoundaryRAM.Plan.T) :=
  Tape.tab (t + 1) fun s => Tape.tab (t + 1) fun d => S.boundaryPlan B m f t s d hL

end
end Multiscale.Shape


