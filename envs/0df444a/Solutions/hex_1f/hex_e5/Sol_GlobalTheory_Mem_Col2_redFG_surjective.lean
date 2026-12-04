-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.redFG_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:44:22.375093+00:00
-- url     : https://prove2.me/submissions/5964c51a-3ba1-4876-bb92-46fbbaba19df

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_6a.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDecorationExtensionAtPrimes
import Definitions.hex_5f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSmulOfDecoEq
import Definitions.hex_c8.hex_19.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CardStabilizerForgetFr
import Theorems.hex_6d.hex_b5.Thm_GlobalTheory_Mem_Col2_redGL_surjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.TopStep
variable {X : Fields} {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 X.E))}
  (Λ : LevFam X.E X.K n SG) (Θ : LevFam X.E X.K n Q)
namespace GlobalTheory.Mem.Col2
theorem _root_.solution : Function.Surjective (redFG Λ Θ) := by
  classical
  rintro ⟨γ, a, ha⟩
  have h1 : ∀ P : Q, ∃ c : GLint X.E n P.1, c ∈ (levRedFam Θ P).H ∧ (P.1 ∉ SG → redGL n P.1 c = a (inRight SG P)) := by
    intro P
    by_cases h : P.1 ∈ SG
    · exact ⟨1, one_mem _, fun h' => absurd h h'⟩
    · obtain ⟨c, hc⟩ := redGL_surjective P.1 (a (inRight SG P))
      refine ⟨c, ?_, fun _ => hc⟩
      have h2 : a (inRight SG P) ∈ (Λ.glue Θ (inRight SG P)).H := ha (inRight SG P) (Set.mem_univ _)
      rw [LevFam.glue_of_not _ _ _ h] at h2
      show redGL n P.1 c ∈ (Θ P).H
      rw [hc]
      exact h2
  choose c hc1 hc2 using h1
  have h3 : ∀ w : SG, a (inLeft Q w) ∈ (Λ w).H := fun w => by
    have h2 : a (inLeft Q w) ∈ (Λ.glue Θ (inLeft Q w)).H := ha (inLeft Q w) (Set.mem_univ _)
    rwa [LevFam.glue_of_mem _ _ _ w.2] at h2
  refine ⟨(γ, ⟨fun w => a (inLeft Q w), fun w _ => h3 w⟩, ⟨c, fun P _ => hc1 P⟩), Prod.ext rfl (Subtype.ext ?_)⟩
  funext w
  by_cases h : w.1 ∈ SG
  · exact redGQ_of_mem _ w h
  · exact (redGQ_of_not _ w h).trans (hc2 (rightOf w h) h)
end GlobalTheory.Mem.Col2
