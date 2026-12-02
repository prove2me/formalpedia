-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.StabilizerDisintegration.A.UT_row_last
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-01T23:26:20.864055+00:00
-- url     : https://prove2.me/submissions/141509d0-a7b2-45ce-882b-231273ffd7a2

import Definitions.hex_b3.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsHaarStabilizer
import Definitions.hex_ae.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MatExtMulVec
import Definitions.hex_9b.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZhatSectionExists
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StabilizerDisintegration Formalism.FourierDecayAlt.P.StabilizerDisintegration.A
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.Dx2.DF
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ}
theorem _root_.solution {u : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ} (hu : u ∈ C2.UTset (r + 1)) :
    Pi.single (Fin.last r) 1 ᵥ* u.adjugate = Pi.single (Fin.last r) 1  := by
  classical
  obtain ⟨h1, h2⟩ := hu
  have hr : u (Fin.last r) = Pi.single (Fin.last r) 1 := by
    funext j
    by_cases hj : j = Fin.last r
    · subst hj; simp [h2]
    · rw [Pi.single_eq_of_ne hj, h1 _ _ (lt_of_le_of_ne (Fin.le_last j) hj)]
  have hdet : u.det = 1 := by
    rw [Matrix.det_of_upperTriangular (by intro i j hij; exact h1 i j hij)]
    simp [h2]
  ext j
  simp only [Matrix.vecMul, single_dotProduct, one_mul]
  rw [Matrix.adjugate_apply]
  by_cases hj : j = Fin.last r
  · subst hj
    have e : u.updateRow (Fin.last r) (Pi.single (Fin.last r) 1) = u := by
      rw [← hr]; exact Matrix.updateRow_eq_self u (Fin.last r)
    rw [e, hdet]; simp
  · rw [Matrix.det_zero_of_row_eq (i := Fin.last r) (j := j) (Ne.symm hj), Pi.single_eq_of_ne hj]
    rw [Matrix.updateRow_ne (Ne.symm hj), Matrix.updateRow_self, hr]

