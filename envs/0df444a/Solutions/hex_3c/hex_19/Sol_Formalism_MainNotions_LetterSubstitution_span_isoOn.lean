-- Prove2me | solution 1 for Formalism.MainNotions.LetterSubstitution.span_isoOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T06:07:09.690211+00:00
-- url     : https://prove2.me/submissions/bf61a2dc-7bb2-442d-b3b8-4f3754035ba5

import Definitions.hex_aa.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_NoOpStep
import Definitions.hex_fd.hex_c0.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_TwistedMonomialFiltration_MaxTwistDegreePderivLeAddOne
import Definitions.hex_bd.hex_8a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialSupport_SupportSubNuSet
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.LetterSubstitution
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.PairMembershipBlocks
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {ι : Type*} [Fintype ι] [DecidableEq ι]
  (E : ι → GLOps n K V) (ee : ι → (Fin n → ℤ) → Module.End K V)
namespace Formalism.MainNotions.LetterSubstitution
theorem _root_.solution (hee : ∀ i mu, IsIsoProj (E i) mu (ee i mu))
    (hcomm : ∀ i i' mu mu', ee i mu * ee i' mu' = ee i' mu' * ee i mu)
    (hdec : ∀ i (G : V), ∃ T : Finset (Fin n → ℤ), G = ∑ mu ∈ T, ee i mu G ∧ ∀ mu, ee i mu G ∈ isoSub (E i) mu)
    (I : Finset ι) : ∀ y : V, y ∈ Submodule.span K (isoOn E I) := by
  induction I using Finset.induction_on with
  | empty =>
    intro y
    exact Submodule.subset_span ⟨fun _ => 0, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert i0 I hi0 ih =>
    have key : ∀ x ∈ isoOn E I, x ∈ Submodule.span K (isoOn E (insert i0 I)) := by
      rintro x ⟨ka, hka⟩
      obtain ⟨T, hT, hmem⟩ := hdec i0 x
      rw [hT]
      refine Submodule.sum_mem _ fun mu _ => Submodule.subset_span ⟨Function.update ka i0 mu, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi'
      · rw [Function.update_self]; exact hmem mu
      · have hne : i ≠ i0 := fun h => hi0 (h ▸ hi')
        rw [Function.update_of_ne hne]
        have hfix : ee i (ka i) x = x := (hee i (ka i)).1 x (hka i hi')
        have : ee i0 mu x = ee i (ka i) (ee i0 mu x) := by
          conv_lhs => rw [← hfix]
          rw [← Module.End.mul_apply, hcomm i0 i mu (ka i), Module.End.mul_apply]
        rw [this]
        obtain ⟨_, _, h3⟩ := hdec i (ee i0 mu x)
        exact h3 (ka i)
    intro y
    exact (Submodule.span_le.2 key) (ih y)
end Formalism.MainNotions.LetterSubstitution
