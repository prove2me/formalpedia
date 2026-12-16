-- Prove2me | Definitions.hex_bb.hex_61.Def_Chemotaxis_Paper3_GeneralMScalarDiniExact
-- name    : Chemotaxis_Paper3_GeneralMScalarDiniExact
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:03:45.243742+00:00
-- url     : https://prove2.me/theorems/bb6149cc-af47-56b6-afda-bb17f90b7c6a
-- title:
--   Scalar loss exponent and threshold for general mobility
-- statement:
--   Let $L_{\mathrm{chem}}$ denote the chemotactic loss coefficient. The effective exponent $\delta$, total loss coefficient $L$, and scalar threshold $s_*$ are defined by
--   $$
--   \delta=\min\{m-1,\alpha\},\qquad L=b+L_{\mathrm{chem}},\qquad s_*=\left(\min\left\{1,\frac{a}{L}\right\}\right)^{1/\delta}.
--   $$
--
--   These definitions provide the exponent, combined loss coefficient, and threshold for the scalar Dini comparison. They do not themselves assert a differential inequality.
-- source:
--   Chemotaxis/Paper3/GeneralMScalarDiniExact.lean, lines 10-17, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_53.hex_1a.Def_Chemotaxis_Paper3_IntervalDomainPersistenceGeneralMMinPoint
import Mathlib

set_option maxSynthPendingDepth 3

section
open Filter Topology
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
noncomputable section
def generalMScalarDelta (p : CM2Params) : ℝ := min (p.m - 1) p.α
def generalMScalarLossCoeff (p : CM2Params) : ℝ :=
  p.b + generalMChemLoss p
def generalMScalarThreshold (p : CM2Params) : ℝ :=
  (min 1 (p.a / generalMScalarLossCoeff p)) ^
    (1 / generalMScalarDelta p)
end
end Chemotaxis.Paper3
end


