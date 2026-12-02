-- Prove2me | solution 1 for DeGiorgi.EllipticCoeff.lam_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:36:55.895327+00:00
-- url     : https://prove2.me/submissions/2b10023a-a76e-4fca-a920-7ba1b10dcf56

import Definitions.hex_11.hex_84.Def_DeGiorgi_Foundations
import Definitions.hex_40.hex_94.Def_DeGiorgi_EllipticCoefficients

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
open DeGiorgi
open DeGiorgi.EllipticCoeff
variable {d : ℕ} [NeZero d] {Ω : Set (AmbientSpace d)} (A : EllipticCoeff d Ω)
namespace DeGiorgi.EllipticCoeff
theorem _root_.solution : 0 ≤ A.lam :=
  le_of_lt A.hlam
end DeGiorgi.EllipticCoeff
