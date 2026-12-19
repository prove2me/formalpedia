-- Prove2me | Definitions.hex_ea.hex_9b.Def_Mavis_Probe_MathlibPaths_10
-- name    : Mavis_Probe_MathlibPaths_10
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T20:43:51.420944+00:00
-- url     : https://prove2.me/theorems/ea9bda88-a036-5805-ae29-aa0865863c63
-- title:
--   Probe: 10 Mathlib paths
-- statement:
--   Direct platform probe of 10 Mathlib module paths. Published => each path resolves; failed => at least one does not (empty-environment signature).

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus

/-- Probe: the import list is the whole experiment; the body is trivial.
    If every path resolves, the card publishes, and every path in the batch is attested by a published header. -/
def mavisProbeMathlibPaths : Prop := True


