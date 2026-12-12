-- Prove2me | solution 2 for SP4Compression.cellCompressible_sphereMap_nullhomotopic
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-12T15:30:22.940615+00:00
-- url     : https://prove2.me/submissions/db25c631-e51f-405c-aefc-710efff3db73
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Topology.Homotopy.HomotopyGroup
import Definitions.hex_1d.hex_86.Def_SP4Compression
import Definitions.hex_60.hex_38.Def_OAIQWUFI001
import Theorems.hex_17.hex_fc.Thm_SP4Compression_cellCompressible_pathConnected
import Theorems.hex_3f.hex_e7.Thm_SP4Compression_cellCompressible_all_basepoints
import Theorems.hex_b1.hex_96.Thm_SP4Compression_sphereMap_nullhomotopic_all_nonempty

set_option autoImplicit false

universe v

-- Corrected sketch: the parent already carries a base point y : Y, so Y is nonempty.
-- Replaces the deprecated child sphereMap_nullhomotopic_of_cellCompressible_all
-- by the corrected sphereMap_nullhomotopic_all_nonempty (adds the Nonempty Y hypothesis).
theorem solution (Y : Type v) [TopologicalSpace Y] (y : Y)
    (hcell : SP4Compression.CellCompressible Y y) :
    ∀ n (a : C(OAI.UniversalFInfinity.Cellular.Sphere n, Y)),
      ∃ z : Y, Nonempty (a.Homotopic (ContinuousMap.const _ z)) := by
  -- hcell's 0-dimensional part gives path-connectedness (proved).
  have hpath : PathConnectedSpace Y :=
    SP4Compression.cellCompressible_pathConnected Y y hcell
  -- Change of base point: compressibility propagates from y to all points (open child).
  have hall : ∀ y' : Y, SP4Compression.CellCompressible Y y' :=
    SP4Compression.cellCompressible_all_basepoints Y y hcell hpath
  -- Everywhere compressible ⇒ sphere maps null-homotopic (corrected child, Nonempty Y supplied by y).
  exact SP4Compression.sphereMap_nullhomotopic_all_nonempty Y ⟨y⟩ hall
