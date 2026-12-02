-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFRadRedL.cinv_inj
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-01T23:17:58.387342+00:00
-- url     : https://prove2.me/submissions/254604cf-2659-45e1-803d-c28cdfdc748b

import Definitions.hex_0e.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedL
import Definitions.hex_8a.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedR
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
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFRadRedL
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.QrD
variable {k r : ℕ}
theorem _root_.solution {g₁ g₂ : Q.Mx k r} (h₁ : IsUnit (g₁ + 1).det) (h₂ : IsUnit (g₂ + 1).det)
    (he : cinv g₁ = cinv g₂) : g₁ = g₂  := by
  have key : ∀ g : Q.Mx k r, IsUnit (g + 1).det → cinv g = 1 - (2:ℂ) • (g + 1)⁻¹ := by
    intro g hg
    unfold cinv
    have h2 : g - 1 = (g + 1) - (2:ℂ) • (1 : Q.Mx k r) := by rw [two_smul]; abel
    rw [h2, Matrix.mul_sub, Matrix.nonsing_inv_mul _ hg, Matrix.mul_smul, Matrix.mul_one]
  rw [key g₁ h₁, key g₂ h₂] at he
  have h3 : (2:ℂ) • (g₁ + 1)⁻¹ = (2:ℂ) • (g₂ + 1)⁻¹ := by
    have := sub_right_injective he
    exact this
  have h4 : (g₁ + 1)⁻¹ = (g₂ + 1)⁻¹ := by
    have := congrArg (fun M => (1/2 : ℂ) • M) h3
    simpa [smul_smul] using this
  have h5 := congrArg (fun M => M⁻¹) h4
  simp only [Matrix.nonsing_inv_nonsing_inv _ h₁, Matrix.nonsing_inv_nonsing_inv _ h₂] at h5
  have := add_right_cancel h5
  exact this

