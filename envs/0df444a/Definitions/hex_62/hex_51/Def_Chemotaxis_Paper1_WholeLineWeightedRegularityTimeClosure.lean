-- Prove2me | Definitions.hex_62.hex_51.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityTimeClosure
-- name    : Chemotaxis_Paper1_WholeLineWeightedRegularityTimeClosure
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:09:41.337628+00:00
-- url     : https://prove2.me/theorems/62515d91-419b-51f6-bc39-4008037e69fc
-- title:
--   Total whole-line square-integrable realization
-- statement:
--   For a real field $f$ on $\mathbb R$, define its total realization in the real Lebesgue space $L^2(\mathbb R)$ by
--   $$
--   \mathcal L(f)=\begin{cases}[f],&f\text{ is square integrable},\\0,&\text{otherwise}.\end{cases}
--   $$
--   Here $[f]$ denotes its almost-everywhere equivalence class.
--
--   The definition gives a single Hilbert-space trajectory for a time-dependent field even when square integrability is available only on a local time interval.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityTimeClosure.lean, lines 21-29, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_f6.hex_ec.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityDuhamel
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter MeasureTheory Topology
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- The canonical whole-line `L²` lift when a real field is square integrable,
and zero otherwise.  This totalization lets a local-in-time regularity theorem
refer to one fixed Hilbert-valued trajectory. -/
def wholeLineRealL2Total (f : ℝ → ℝ) : WholeLineRealL2 := by
  classical
  exact if h : AEStronglyMeasurable f volume ∧
      Integrable (fun x : ℝ => f x ^ 2) volume then
    wholeLineRealL2OfSqIntegrable f h.1 h.2
  else 0
end Chemotaxis.Paper1
end
end


