-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.pderiv_mul_free
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T12:20:31.146413+00:00
-- url     : https://prove2.me/submissions/84dc76bb-94d5-4556-be8c-cd5f5aadd812

import Definitions.hex_31.hex_81.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_PhisBSelfAdj
import Definitions.hex_62.hex_ff.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_PhiInt
import Definitions.hex_e3.hex_9d.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_CommuteEPderiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset
variable {p : ℕ} [Fact p.Prime] {σ : Type} {r : ℕ}
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution (v : σ) (g f : MvPolynomial σ ℚ_[p]) (hg : pderiv v g = 0) :
    pderiv v (g * f) = g * pderiv v f := by
  rw [Derivation.leibniz, hg, smul_zero, add_zero, smul_eq_mul]
end Formalism.MainNotions.G.SymmetricFormBlocks
