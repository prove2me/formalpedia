-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.pj_tr_inner_pure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:18:19.285136+00:00
-- url     : https://prove2.me/submissions/31cb3202-507f-43cb-8e48-6bf39401d5d4

import Definitions.hex_b0.hex_11.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_PjFdegAllPos
import Definitions.hex_e3.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_PjTrInnerPure
import Theorems.hex_c6.hex_7b.Thm_Formalism_MainNotions_LeviCoordinates_pj_tr_U
import Theorems.hex_cb.hex_10.Thm_Formalism_MainNotions_BridgeLemma_homOf_norm
import Theorems.hex_04.hex_de.Thm_Formalism_MainNotions_BridgeLemma_unitary_rep_inner_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
variable (X : CData) {n₀ : ℕ} {A : ℝ} (hX : X.HypB n₀ A)
include hX
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (g : X.I.Ginf) (x y : ∀ v, X.H v) :
    ⟪X.σs g (X.tens x), X.σs g (X.tens y)⟫_ℂ = ⟪X.tens x, X.tens y⟫_ℂ := by
  have hT := hX.2.1.2.2.1
  rw [hT.2.1, hT.2.1, hT.1, hT.1]
  refine Finset.prod_congr rfl fun v _ => ?_
  exact unitary_rep_inner_map (homOf (X.σ v) (pj_tr_U X hX v)) (homOf_norm (X.σ v) (pj_tr_U X hX v)) (g v) (x v) (y v)
end Formalism.MainNotions.LeviCoordinates
