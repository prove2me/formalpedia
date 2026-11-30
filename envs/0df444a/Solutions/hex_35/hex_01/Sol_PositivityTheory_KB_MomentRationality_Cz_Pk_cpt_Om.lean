-- Prove2me | solution 1 for PositivityTheory.KB.MomentRationality.Cz.Pk.cpt_Om
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:32:56.876041+00:00
-- url     : https://prove2.me/submissions/02451726-508d-4d60-b5c7-5f9e0c90c8a3

import Definitions.hex_a2.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_UnitaryConeEstimates_OmG
import Definitions.hex_9b.hex_fb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_UnitaryConeEstimates_ContVal
import Theorems.hex_9e.hex_ff.Thm_PositivityTheory_KB_MomentRationality_Cz_Pk_cpt_Z
import Theorems.hex_a9.hex_2e.Thm_PositivityTheory_KB_MomentRationality_Cz_Pk_cont_mt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped ENNReal
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.MomentRationality PositivityTheory.KB.MomentRationality.Cz PositivityTheory.KB.MomentRationality.Cz.Pk
variable {ι : Type} {N : ℕ}
namespace PositivityTheory.KB.MomentRationality.Cz.Pk
theorem _root_.solution [Fintype ι] (M : ℝ) : IsCompact (OmG (ι := ι) (N := N) M) := by
  refine (cpt_Z (ι := ι) (N := N) M).of_isClosed_subset ?_ ?_
  · have : OmG (ι := ι) (N := N) M =
        {p : G ι N | ∀ w i j, j < i → mt p w i j = 0} ∩ {p | ∀ w i j, ‖mt p w i j‖ ≤ M} ∩
          {p | ∀ w i, M⁻¹ ≤ ‖mt p w i i‖} ∩ {p | ∀ i, ∏ w, ‖mt p w i i‖ = 1} := by
      ext p
      constructor
      · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨⟨fun w i j hij => h1 w hij, h2⟩, h3⟩, h4⟩
      · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨fun w i j hij => h1 w i j hij, h2, h3, h4⟩
    rw [this]
    simp only [Set.setOf_forall]
    refine ((IsClosed.inter ?_ ?_).inter ?_).inter ?_
    · exact isClosed_iInter fun w => isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_eq (cont_mt w i j) continuous_const
    · exact isClosed_iInter fun w => isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_le (cont_mt w i j).norm continuous_const
    · exact isClosed_iInter fun w => isClosed_iInter fun i =>
        isClosed_le continuous_const (cont_mt w i i).norm
    · exact isClosed_iInter fun i =>
        isClosed_eq (continuous_finset_prod _ fun w _ => (cont_mt w i i).norm) continuous_const
  · intro p hp
    exact hp.2.1
end PositivityTheory.KB.MomentRationality.Cz.Pk
