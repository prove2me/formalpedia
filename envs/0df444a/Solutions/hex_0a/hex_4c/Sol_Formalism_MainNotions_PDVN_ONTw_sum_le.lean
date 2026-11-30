-- Prove2me | solution 1 for Formalism.MainNotions.PDVN.ONTw.sum_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:41:01.099138+00:00
-- url     : https://prove2.me/submissions/de6f6e9d-e40d-4ac3-9662-da140fc514e4

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_a9.hex_8f.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsIdealDenominator
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_41.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocsCoverTw
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_76.hex_69.Def_Formalism_SharpRestriction_Divisibility_CartierLocalBounds
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open scoped TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.PDVN
variable (D : Formalism.BasicNotions.D7)
attribute [instance] PtTie.acgHA PtTie.modHA PtTie.acgLA PtTie.modLA
variable {D}
namespace Formalism.MainNotions.PDVN
namespace ONTw
theorem _root_.solution {L : SizeData₂ D} {C : ℝ} (h : ONTw D L C) (T : Finset D.what₂.places.Pl)
    (hT : ∀ w ∈ T, D.what₂.muAt w ≠ D.what₂.mu0) :
    ∑ w ∈ T, SizeData₂.lwP w * DV.ur D w (onL D L (D.what₂.muAt w) w) ≤ onBound D L C := by
  obtain ⟨fl, r, _, _, hle, hsum⟩ := h
  refine le_trans (Finset.sum_le_sum fun w hw => ?_) (hsum T)
  have h0 : 0 ≤ SizeData₂.lwP w := by
    unfold SizeData₂.lwP Formalism.BasicNotions.lw
    exact div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ h0
  unfold DV.ur
  exact mul_le_mul_of_nonneg_left (hle w (hT w hw)) (Nat.cast_nonneg _)
end ONTw
end Formalism.MainNotions.PDVN
