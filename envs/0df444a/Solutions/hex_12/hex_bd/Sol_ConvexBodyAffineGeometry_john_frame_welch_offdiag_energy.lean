-- Prove2me | solution 1 for ConvexBodyAffineGeometry.john_frame_welch_offdiag_energy
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:45:14.279802+00:00
-- url     : https://prove2.me/submissions/06f5b301-0c1f-4539-a635-2d35a30b2bae

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C
import Theorems.hex_df.hex_64.Thm_ConvexBodyAffineGeometry_list_cauchy_schwarz

open ConvexBodyAffineGeometry

theorem solution (cs : List Int) :
    let d := sumL cs
    let S2 := sumSqL cs
    let m : Int := (cs.length : Int)
    d ^ 2 ≤ m * S2 ∧ m * (d - S2) ≤ d * (m - d) := by
  intro d S2 m
  have hCS : d ^ 2 ≤ m * S2 := list_cauchy_schwarz cs
  have hid : d * (m - d) - m * (d - S2) = m * S2 - d ^ 2 := by grind
  exact ⟨hCS, by omega⟩
