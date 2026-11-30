-- Prove2me | solution 1 for KStar.Selmer.specLength_eq_addVal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:23:48.946814+00:00
-- url     : https://prove2.me/submissions/0d26027d-bd1a-4a48-b97e-5ed767b20248

import Definitions.hex_bb.hex_21.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_SelmerDuality_HasSmithOfOne
import Definitions.hex_10.hex_c3.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_SelmerDuality_LengthDet
import Theorems.hex_1a.hex_1f.Thm_KStar_Selmer_length_cokernel_eq_addVal_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar KStar.Selmer
open Matrix Module
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {n : Type*} [Fintype n] [DecidableEq n]
namespace KStar.Selmer
theorem _root_.solution {Λ : Type*} [CommRing Λ] (ψ : Λ →+* O) (Φ : Matrix n n Λ) :
    specLength ψ Φ = IsDiscreteValuationRing.addVal O (ψ Φ.det) := by
  rw [specLength, length_cokernel_eq_addVal_det, RingHom.map_det]
  rfl
end KStar.Selmer
