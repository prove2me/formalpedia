-- Prove2me | Definitions.hex_6d.hex_4c.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityForcingPowerHolderNatural
-- name    : Chemotaxis_Paper1_WholeLineWeightedRegularityForcingPowerHolderNatural
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:00:29.502101+00:00
-- url     : https://prove2.me/theorems/6d4c354c-52d2-5068-82fd-3509ffcfcbd3
-- title:
--   Temporal Hölder exponent of the physical forcing
-- statement:
--   The time exponent associated with the least regular sensitivity coefficient is defined by
--   $$
--   \theta(m)=\begin{cases}
--   \dfrac12 & \text{if }m=1,\\
--   \dfrac{\min\{1,m-1\}}2 & \text{if }m\ne1.
--   \end{cases}
--   $$
--
--   This definition selects the exponent used in the temporal Hölder modulus of the physical forcing and treats the constant-sensitivity case separately.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityForcingPowerHolderNatural.lean, lines 221-223, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_ae.hex_7d.Def_Chemotaxis_Paper1_TravelingWaveDefinitions
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter MeasureTheory Real Set Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- Time exponent forced by the least regular sensitivity coefficient. -/
def forcingTimeExponent (p : CMParams) : ℝ :=
  if p.m = 1 then 1 / 2 else min 1 (p.m - 1) / 2
end Chemotaxis.Paper1
end
end


