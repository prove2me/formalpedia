-- Prove2me | solution 1 for DeGiorgi.IsSolution.congr_ae
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:32:39.185325+00:00
-- url     : https://prove2.me/submissions/70ae7f8b-bccd-465d-acc5-f9d70f3c1a44

import Definitions.hex_57.hex_90.Def_DeGiorgi_BallScaling
import Definitions.hex_ce.hex_77.Def_DeGiorgi_BallExtension
import Definitions.hex_9f.hex_67.Def_DeGiorgi_PositivePart
import Definitions.hex_19.hex_f3.Def_DeGiorgi_Localization
import Theorems.hex_d6.hex_c3.Thm_DeGiorgi_IsSubsolution_congr_ae
import Theorems.hex_07.hex_31.Thm_DeGiorgi_IsSupersolution_congr_ae

set_option autoImplicit false
noncomputable section
open MeasureTheory
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
namespace IsSolution
theorem _root_.solution
    {Ω : Set E} {A : EllipticCoeff d Ω} {u v : E → ℝ}
    (huv : u =ᵐ[volume.restrict Ω] v)
    (hsol : IsSolution A u) :
    IsSolution A v := by
  exact ⟨hsol.1.congr_ae huv, hsol.2.congr_ae huv⟩
end IsSolution
end DeGiorgi
