-- Prove2me | solution 1 for GlobalTheory.SplitCells.exists_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:36:19.104718+00:00
-- url     : https://prove2.me/submissions/43148b89-fa1c-4150-a850-462402b77102

import Mathlib
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_0a.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AffineChartOfLeftInverseMatrix
import Theorems.hex_1b.hex_4e.Thm_GlobalTheory_SplitCells_exists_pt
import Theorems.hex_7e.hex_ea.Thm_GlobalTheory_SplitCells_pt_mem_field
import Theorems.hex_b9.hex_9a.Thm_GlobalTheory_SplitCells_fix_of_not_mem
import Theorems.hex_73.hex_6f.Thm_GlobalTheory_ProjSpace_span_range_eq_top_iff_ne_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Geo.Tor
open MvPolynomial GlobalTheory.ProjSpace
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.SplitCells
variable {R : Type} [CommRing R] {N r : ℕ}
variable {Q : Matrix (Fin (N + 1)) (Fin (r + 1)) R} {Q' : Matrix (Fin (r + 1)) (Fin (N + 1)) R} (h : Q' * Q = 1)
include h
omit h
namespace GlobalTheory.SplitCells
theorem _root_.solution (x : PSpace R N) (H : ∀ k, x ∉ Proj.basicOpen (grading R N) (lin (res Q Q' k))) :
    ∃ c, x ∈ Proj.basicOpen (grading R N) (lin (Q' c)) := by
  obtain ⟨K, _, b, w, hw, y, rfl⟩ := exists_pt x
  have h3 := fix_of_not_mem b w hw y H
  by_contra! hc
  have : (Q'.map b).mulVec w = 0 := funext fun k => by
    have := hc k
    rwa [pt_mem_field, not_not] at this
  rw [this, Matrix.mulVec_zero] at h3
  exact span_range_eq_top_iff_ne_zero.1 hw h3.symm
end GlobalTheory.SplitCells
