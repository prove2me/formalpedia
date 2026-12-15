-- Prove2me | Definitions.hex_01.hex_8b.Def_NormalizedBlockGate_Defs
-- name    : NormalizedBlockGate_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T10:17:06.18736+00:00
-- url     : https://prove2.me/theorems/018bacdc-e446-5b00-a184-6e863af7cd11
-- title:
--   Explicit normalized RG block coefficients
-- statement:
--   The explicit coefficients $D=2$, contraction ratio $r=1/5$, physical step $s=1/10$, requested rate $\Delta=1/100$, and prefactor $C=5$ of the concrete normalized toy block. No mesh- or volume-uniform Wilson estimate is part of these data.
-- source:
--   Direct development, results/yang-mills-spectral/NormalizedBlockGate.lean (source SHA-256 6cd968358e3cf2fcbdb7c1790fb36798ac22d044fdfd8e820dacf4c066143186); scoped finite matrix and real-analytic calculations, with no Wilson/OS construction claimed.

import Definitions.hex_23.hex_eb.Def_NormalizedFiniteTransfer_Defs

namespace YangMills.WilsonTransfer

open scoped BigOperators
open Filter Topology Set

/-- Coefficient data for the explicit normalized toy block. -/
noncomputable abbrev blockD : ℝ := 2
noncomputable abbrev blockRatio : ℝ := 1 / 5
noncomputable abbrev blockStep : ℝ := 1 / 10
noncomputable abbrev blockDelta : ℝ := 1 / 100
noncomputable abbrev blockMajorant : ℝ := 5












end YangMills.WilsonTransfer


