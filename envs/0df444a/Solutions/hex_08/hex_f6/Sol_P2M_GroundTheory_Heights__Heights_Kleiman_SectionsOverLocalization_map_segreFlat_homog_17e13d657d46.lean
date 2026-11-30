-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_map_segreFlat_homog_17e13d657d46
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:12:59.433078+00:00
-- url     : https://prove2.me/submissions/4c31e8a7-3516-4f33-b73b-47c57fcc94e1

import Mathlib
import Definitions.hex_14.hex_68.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SegreLiftVal
import Definitions.hex_98.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsWeightedHomogeneousAevalOfHom
import Theorems.hex_55.hex_23.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isWeightedHomogeneous_segreFlat_ef4a10e06c5f
import Theorems.hex_83.hex_fe.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_segreFlat_eq_monomial_c48ccae80b37
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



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
theorem _root_.solution (m₀ : ℕ) (m : K → ℕ) :
    (weightedHomogeneousSubmodule F (blockWeight (segreIdx ι)) (Sum.elim (fun _ => m₀) m)).map
        (segreFlat ι F).toLinearMap =
      weightedHomogeneousSubmodule F (blockWeight ι) (m + fun _ => m₀) := by
  apply le_antisymm
  · rintro _ ⟨g, hg, rfl⟩
    have hd : m + (fun _ => m₀) = segreDegMap (Sum.elim (fun _ => m₀) m) := by
      funext k
      simp [segreDegMap]
    rw [mem_weightedHomogeneousSubmodule, hd]
    exact isWeightedHomogeneous_segreFlat hg
  · intro f hf
    rw [f.as_sum]
    refine Submodule.sum_mem _ fun e he => ?_
    obtain ⟨g, hg, hge⟩ := exists_segreFlat_eq_monomial (R := F) m₀ m e (hf (mem_support_iff.mp he))
    refine ⟨coeff e f • g, Submodule.smul_mem _ _ hg, ?_⟩
    simp [hge, smul_monomial]
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
