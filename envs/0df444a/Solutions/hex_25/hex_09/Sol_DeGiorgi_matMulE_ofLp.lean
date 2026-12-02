-- Prove2me | solution 1 for DeGiorgi.matMulE_ofLp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:36:54.059816+00:00
-- url     : https://prove2.me/submissions/c8d6c3d9-5782-49d1-be4d-8690f0c8dfdc

import Definitions.hex_11.hex_84.Def_DeGiorgi_Foundations
import Definitions.hex_40.hex_94.Def_DeGiorgi_EllipticCoefficients

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
open DeGiorgi
namespace DeGiorgi
theorem _root_.solution {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (ξ : AmbientSpace d) :
    (matMulE M ξ).ofLp = Matrix.mulVec M ξ.ofLp :=
  rfl
end DeGiorgi
