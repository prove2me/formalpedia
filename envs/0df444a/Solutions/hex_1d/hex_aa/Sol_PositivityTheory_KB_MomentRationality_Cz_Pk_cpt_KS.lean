-- Prove2me | solution 1 for PositivityTheory.KB.MomentRationality.Cz.Pk.cpt_KS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:37:21.757217+00:00
-- url     : https://prove2.me/submissions/77fd3dac-c275-42c2-a7e1-045555db6430

import Definitions.hex_a2.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_UnitaryConeEstimates_OmG
import Definitions.hex_9b.hex_fb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_UnitaryConeEstimates_ContVal
import Theorems.hex_b2.hex_45.Thm_PositivityTheory_KB_MomentRationality_Cz_Pk_cpt_U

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
theorem _root_.solution : IsCompact (KS (ι := ι) (N := N)) := by
  have : KS (ι := ι) (N := N) = Set.univ.pi (fun _ =>
      {A : SpecialLinearGroup (Fin N) ℂ | (A : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ}) := by
    ext z; simp [KS]
  rw [this]
  exact isCompact_univ_pi fun _ => cpt_U
end PositivityTheory.KB.MomentRationality.Cz.Pk
