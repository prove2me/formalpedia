-- Prove2me | solution 2 for HurewiczSketchV2.cellular_hurewicz_isomorphism_v2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @mathandai2026
-- created : 2026-12-09T19:50:18.869706+00:00
-- url     : https://prove2.me/submissions/042684ea-f079-4701-9d77-66742acf1562
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Category.TopCat.Basic
import Definitions.hex_dc.hex_98.Def_HurewiczSketchV2
import Definitions.hex_f0.hex_6e.Def_SP4Homology
import Theorems.hex_58.hex_f5.Thm_HurewiczSketchV2_exists_collapsed_cw_model
import Theorems.hex_16.hex_25.Thm_HurewiczSketchV2_hurewicz_of_collapsed_cw

/-!
# Cellular Hurewicz isomorphism (sketch)

1. Replace `Y` by a CW complex `Z` with a single `0`-cell and no cells in dimensions
   `1, …, n+1`, keeping `π_{n+2}` and `H_{n+2}` (`exists_collapsed_cw_model`).
2. Apply the Hurewicz theorem for such collapsed complexes (`hurewicz_of_collapsed_cw`).
-/

set_option autoImplicit false

theorem solution (n : ℕ) (Y : TopCat) (y : Y)
    (hY : HurewiczSketchV2.ReducedCWModel (n + 2) Y)
    (hH : ∀ i : ℕ, 0 < i → i < n + 2 → CategoryTheory.Limits.IsZero (SP4Homology.H i Y)) :
    Nonempty (Additive (HomotopyGroup.Pi (n + 2) Y y) ≃+ SP4Homology.H (n + 2) Y) := by
  obtain ⟨Z, z, hT2, hC, h0, hlow, ⟨eπ⟩, ⟨eH⟩⟩ :=
    HurewiczSketchV2.exists_collapsed_cw_model n Y y
      (fun k hk y' => hY.2 k (by omega) y')
  obtain ⟨e⟩ := @HurewiczSketchV2.hurewicz_of_collapsed_cw n Z z hT2 hC h0 hlow
  exact ⟨eπ.symm.trans (e.trans eH)⟩
