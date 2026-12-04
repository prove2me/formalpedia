-- Prove2me | solution 1 for GlobalTheory.SplitCells.pt_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:41:24.414467+00:00
-- url     : https://prove2.me/submissions/6b0dac0c-7e1d-4747-b233-9a6f93001970

import Mathlib
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_0a.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AffineChartOfLeftInverseMatrix
import Theorems.hex_4b.hex_31.Thm_GlobalTheory_SplitCells_lin_hom
import Theorems.hex_e6.hex_2c.Thm_P2M_GlobalTheory_SplitCells_eval__lin_58ddbb5c161c
import Theorems.hex_b2.hex_ff.Thm_GlobalTheory_ProjSpace_mem_spOpen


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
theorem _root_.solution {m A : Type} [CommRing A] (c : R →+* A) (w : Fin (N + 1) → A) (hw) (y : Sp A)
    (M : Matrix m (Fin (N + 1)) R) (k : m) :
    pt c w hw y ∈ Proj.basicOpen (grading R N) (lin (M k)) ↔ (M.map c).mulVec w k ∉ y.asIdeal := by
  rw [← mem_spOpen, ← eval₂_lin, ← pt_preimage_basicOpen c w hw one_pos (lin_hom _)]
  rfl
end GlobalTheory.SplitCells
