-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.polynomial_isotypic_span_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:17:44.156142+00:00
-- url     : https://prove2.me/submissions/53a18b77-7dfc-4046-a66a-3bdd569fccb7

import Definitions.hex_63.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_StableSubspaceCompleteReducibility
import Definitions.hex_68.hex_f5.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectionCommutesOperators
import Theorems.hex_c4.hex_d7.Thm_Formalism_MainNotions_G_GLWeightTheory_isotypicPartIn_le
import Theorems.hex_ab.hex_e5.Thm_Formalism_MainNotions_G_GLWeightTheory_weightSpaces_span_polynomials

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {R : Type} [Field R] [CharZero R] {ι : Type} [Fintype ι] (LL : Letters ι) {n : ℕ} (S : Set ι)
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (hCR : StableSubspaceCompleteReducibility) (hRel : PolynomialOperatorsGLRelations) (hWt : MonomialsAreWeightVectors) (hFin : PolynomialLocallyFinite) :
    (⨆ mu, isoSub (glOps R n LL S) mu) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨T, hT1, hxT, hT2⟩ := hFin R ι LL n S x
  have h := hCR R _ n (glOps R n LL S) (hRel R ι LL n S) T hT1 hT2 (by rw [weightSpaces_span_polynomials LL S hWt]; exact le_top) hxT
  exact (iSup_mono fun mu => isotypicPartIn_le _ T mu) h
end Formalism.MainNotions.G.GLWeightTheory
