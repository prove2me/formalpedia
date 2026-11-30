-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.T_mem_laurentFiltration
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:35:22.140054+00:00
-- url     : https://prove2.me/submissions/e33101f5-8642-422e-8d49-1a8bce88c5bc

import Definitions.hex_a4.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_CovariantDegrees
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Theorems.hex_cd.hex_73.Thm_Formalism_MainNotions_G_GLWeightTheory_flt_L_mem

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
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution {A : Type*} [CommRing A] (e k : ℤ) : (LaurentPolynomial.T k : LaurentPolynomial A) ∈ (flt_L A e).F (e * k) := by
  rw [flt_L_mem]
  intro m hm
  rw [LaurentPolynomial.T_apply] at hm
  split_ifs at hm with h
  · rw [h]
  · exact absurd rfl hm
end Formalism.MainNotions.G.GLWeightTheory
