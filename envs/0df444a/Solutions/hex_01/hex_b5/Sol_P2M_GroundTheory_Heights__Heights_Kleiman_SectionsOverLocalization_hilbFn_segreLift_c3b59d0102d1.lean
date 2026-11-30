-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_hilbFn_segreLift_c3b59d0102d1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:38:58.993334+00:00
-- url     : https://prove2.me/submissions/19e7db6c-63dd-427c-a5d6-99cc8020119d

import Mathlib
import Definitions.hex_14.hex_68.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SegreLiftVal
import Definitions.hex_98.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsWeightedHomogeneousAevalOfHom
import Theorems.hex_a8.hex_50.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_finrank_gradedPiece_segreLift_ffac764de452

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing blockWeight gradedPiece hilbFn)
noncomputable section
variable {K : Type} [Fintype K] [DecidableEq K] (ι : K → Type)
variable (F : Type*) [Field F]
variable {ι}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution (W : Ideal (MRing ι F)) (M : Unit ⊕ K → ℤ) (hM : ∀ j, 0 ≤ M j) :
    hilbFn (segreLift ι F W) M = hilbFn W (fun k => M (Sum.inr k) + M (Sum.inl ())) := by
  have h1 : (fun j => (M j).toNat) =
      Sum.elim (fun _ => (M (Sum.inl ())).toNat) (fun k => (M (Sum.inr k)).toNat) := by
    funext j
    rcases j with _ | k <;> rfl
  have h2 : (fun k => (M (Sum.inr k) + M (Sum.inl ())).toNat) =
      (fun k => (M (Sum.inr k)).toNat) + fun _ => (M (Sum.inl ())).toNat := by
    funext k
    exact Int.toNat_add (hM _) (hM _)
  unfold hilbFn
  rw [if_pos hM, if_pos (fun k => add_nonneg (hM _) (hM _)), h1, h2, finrank_gradedPiece_segreLift]
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
