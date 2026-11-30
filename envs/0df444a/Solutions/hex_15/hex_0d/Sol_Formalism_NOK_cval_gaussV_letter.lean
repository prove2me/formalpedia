-- Prove2me | solution 1 for Formalism.NOK.cval_gaussV_letter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T19:11:13.879242+00:00
-- url     : https://prove2.me/submissions/d58f439d-bfb1-4993-8985-b6a264ab7e3d

import Definitions.hex_2e.hex_6e.Def_Formalism_GaussValuationBounds_GaussUnit
import Definitions.hex_08.hex_bb.Def_Formalism_GaussValuationBounds_GaussValueContraction_LemmaCVal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.NOK
open scoped ENNReal
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.NOK
theorem _root_.solution (hM : GaussMul) (hU : GaussUnit) (hE : GaussEis) {ϖ : O}
    (hϖ : Irreducible ϖ) {x : ℝ} (hx : 0 < x) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (E : Polynomial O)
    (u : PowerSeries O) (s : ℕ) (hEis : E.IsEisensteinAt (Ideal.span {ϖ}))
    (hdeg : E.natDegree = ℓ ^ s) (hu : IsUnit u) :
    gaussV x (u * (E : PowerSeries O)) = ENNReal.ofReal (min 1 (x * (ℓ : ℝ) ^ s)) := by
  have h1 : 1 ≤ ℓ ^ s := Nat.one_le_pow _ _ (by omega)
  rw [hM O x hx, hU O x hx.le u hu, zero_add, hE O ϖ hϖ x hx.le E (ℓ ^ s) h1 hEis hdeg,
    Nat.cast_pow]
end Formalism.NOK
