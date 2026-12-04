-- Prove2me | solution 1 for GlobalTheory.SplitCells.exists_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:28:31.859904+00:00
-- url     : https://prove2.me/submissions/95c3ee89-408a-4211-b510-d057697227bc

import Mathlib
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_0a.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AffineChartOfLeftInverseMatrix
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
theorem _root_.solution (x : PSpace R N) : ∃ (K : Type) (_ : Field K) (c : R →+* K) (w : Fin (N + 1) → K) (hw : _)
    (y : Sp K), pt c w hw y = x := by
  let φ := (PSpace R N).fromSpecResidueField x
  let K : Type := (PSpace R N).residueField x
  obtain ⟨w, hw, e⟩ := exists_eq_pt (A := K) (Spec.preimage (φ ≫ PSpace.str R N)).hom φ (Spec.map_preimage _).symm
  exact ⟨K, inferInstance, _, w, hw, IsLocalRing.closedPoint _, by rw [← e]; exact Scheme.fromSpecResidueField_apply x _⟩
end GlobalTheory.SplitCells
