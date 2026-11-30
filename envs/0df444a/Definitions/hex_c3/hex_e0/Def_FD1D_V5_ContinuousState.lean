-- Prove2me | Definitions.hex_c3.hex_e0.Def_FD1D_V5_ContinuousState
-- name    : FD1D_V5_ContinuousState
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T16:20:13.381155+00:00
-- url     : https://prove2.me/theorems/c3e06382-2e38-5228-828f-1d2bca4a7ee7
-- title:
--   Continuous State
-- statement:
--   Definitions and structural lemmas for Continuous State, from Yash Kanoria (ykanoria/FD1d-Lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Tight upper bound for fully dynamic matching on the line development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousState.lean

import Definitions.hex_3b.hex_72.Def_FD1D_V5_Process
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Theorems.hex_36.hex_b0.Thm_FD1D_DyadicMass_uniformArrival_mem_dyadicCell
import Theorems.hex_62.hex_40.Thm_FD1D_dyadicCellWidth_pos
import Theorems.hex_c0.hex_65.Thm_FD1D_dyadicCell_subset_unit

set_option autoImplicit true
namespace FD1D
noncomputable section
open Set MeasureTheory
namespace V5
abbrev SpatialState (m : ℕ) := Fin m → unitInterval
def spatialLeaves (L : ℕ) (s : SpatialState m) : Fin m → DyadicNode L :=
  fun j => DyadicMass.uniformArrivalLeaf L (s j : ℝ)
def toConfiguration (L : ℕ) (s : SpatialState m) :
    SupplyConfiguration L m where
  location j := s j
  leaf := spatialLeaves L s
  location_mem_unit j := (s j).property
  location_mem_cell j :=
    DyadicMass.uniformArrival_mem_dyadicCell L (s j).property
def spatialCount (L : ℕ) (s : SpatialState m) :
    InventoryState (DyadicNode L) m :=
  (toConfiguration L s).countState
def configurationOfLeaves (L : ℕ)
    (leaves : Fin m → DyadicNode L) : SupplyConfiguration L m where
  location j := dyadicCellLeft (leaves j)
  leaf := leaves
  location_mem_unit j :=
    dyadicCell_subset_unit (leaves j)
      ⟨le_rfl, le_add_of_nonneg_right (dyadicCellWidth_pos L).le⟩
  location_mem_cell _j :=
    ⟨le_rfl, le_add_of_nonneg_right (dyadicCellWidth_pos L).le⟩
def spatialSelectedLabel (L : ℕ) (a : ℝ) (fallback : Fin m)
    (s : SpatialState m) (u : unitInterval) : Fin m :=
  Dynamics.selectedSupplyLabel
    a (toConfiguration L s) fallback (u : ℝ)
def spatialStep (L : ℕ) (a : ℝ) (fallback : Fin m)
    (s : SpatialState m) (z : unitInterval × unitInterval) :
    SpatialState m :=
  Function.update s (spatialSelectedLabel L a fallback s z.1) z.2
end V5
end
end FD1D


