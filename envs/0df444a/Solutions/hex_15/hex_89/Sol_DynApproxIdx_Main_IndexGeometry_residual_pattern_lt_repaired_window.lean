-- Prove2me | solution 1 for DynApproxIdx.Main.IndexGeometry.residual_pattern_lt_repaired_window
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T23:33:03.837078+00:00
-- url     : https://prove2.me/submissions/015e11a2-c9d5-4a69-841b-c1904b16c065

import Definitions.hex_64.hex_36.Def_DynApproxIdx_Main_DirectQueryRAM
import Definitions.hex_8c.hex_46.Def_DynApproxIdx_Main_Index
import Theorems.hex_30.hex_14.Thm_DynApproxIdx_Main_IndexGeometry_residual_query_geometry

open DynApproxIdx.Main

theorem solution {k t m : ℕ} {κ : QKind} {bound : ℕ} (ht : t ≤ bound)
    (h : directCount k t m κ = none) : m < bound + k + 1 := by
  have h2 : m ≤ t + k :=
    (DynApproxIdx.Main.IndexGeometry.residual_query_geometry k t m κ h).2
  omega
