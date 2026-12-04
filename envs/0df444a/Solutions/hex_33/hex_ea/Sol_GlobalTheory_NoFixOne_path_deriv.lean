-- Prove2me | solution 1 for GlobalTheory.NoFixOne.path_deriv
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:21:11.654934+00:00
-- url     : https://prove2.me/submissions/8c64762e-756a-416b-bcfe-e58559d7a9d1

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_73.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionVanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.NoFixOne
open MvPolynomial Formalism.BasicNotions.TH
variable {P Q R S : ℕ}
theorem solution (pt : Ix P Q × Ix R S → ℂ) (v : Fin Q → ℂ) (w : Fin R → ℂ) (l : Ix P Q × Ix R S) :
    Polynomial.derivative (path pt v w l) = Polynomial.C (dl v w l) := by
  simp [path, Polynomial.derivative_mul]
