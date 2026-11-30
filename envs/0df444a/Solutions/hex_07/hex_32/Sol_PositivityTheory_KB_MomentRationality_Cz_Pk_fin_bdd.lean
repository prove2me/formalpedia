-- Prove2me | solution 1 for PositivityTheory.KB.MomentRationality.Cz.Pk.fin_bdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:24:49.170982+00:00
-- url     : https://prove2.me/submissions/3cf05de8-db26-493f-8976-fdefbd388a3e

import Definitions.hex_a2.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_UnitaryConeEstimates_OmG
import Definitions.hex_60.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_UnitaryConeEstimates_UmatUpper
import Theorems.hex_9c.hex_71.Thm_PositivityTheory_KB_MomentRationality_Cz_Pk_gauss_fin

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
theorem _root_.solution (R0 : ℝ) : ∃ R : ℕ, ∀ F : Finset (SpecialLinearGroup (Fin N) GaussianInt),
    (∀ c ∈ F, ∀ c' ∈ F, ∀ i j,
      ‖((((c⁻¹ * c' : SpecialLinearGroup (Fin N) GaussianInt) : Matrix (Fin N) (Fin N) GaussianInt) i j :
        GaussianInt) : ℂ)‖ ≤ R0) → F.card ≤ R := by
  classical
  have h1 : (Set.univ.pi fun _ : Fin N => Set.univ.pi fun _ : Fin N =>
      {z : GaussianInt | ‖(z : ℂ)‖ ≤ R0}).Finite :=
    Set.Finite.pi fun _ => Set.Finite.pi fun _ => gauss_fin R0
  refine ⟨h1.toFinset.card, fun F hF => ?_⟩
  rcases F.eq_empty_or_nonempty with rfl | ⟨c0, hc0⟩
  · simp
  refine Finset.card_le_card_of_injOn
    (fun c : SpecialLinearGroup (Fin N) GaussianInt =>
      (((c0⁻¹ * c : SpecialLinearGroup (Fin N) GaussianInt) : Matrix (Fin N) (Fin N) GaussianInt) :
        Fin N → Fin N → GaussianInt)) ?_ ?_
  · intro c hc
    refine Finset.mem_coe.mpr (h1.mem_toFinset.mpr ?_)
    intro i _ j _
    exact hF c0 hc0 c hc i j
  · intro c _ c' _ h
    have h' : c0⁻¹ * c = c0⁻¹ * c' := Subtype.ext h
    exact mul_left_cancel h'
end PositivityTheory.KB.MomentRationality.Cz.Pk
