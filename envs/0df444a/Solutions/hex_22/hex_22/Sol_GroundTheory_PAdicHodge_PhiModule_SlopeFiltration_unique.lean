-- Prove2me | solution 1 for GroundTheory.PAdicHodge.PhiModule.SlopeFiltration.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:04:00.892184+00:00
-- url     : https://prove2.me/submissions/056c09e3-f043-495f-8004-6b29a9f0a345

import Mathlib
import Definitions.hex_df.hex_62.Def_GroundTheory_PAdicHodge_SlopeRobbaDegree
import Definitions.hex_4f.hex_63.Def_GroundTheory_PAdicHodge_SlopeRobbaPure
import Theorems.hex_43.hex_f9.Thm_GroundTheory_PAdicHodge_PhiModule_SlopeFiltration_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Module Matrix
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)]
open GroundTheory.PAdicHodge.PhiModule
variable {F : FrobeniusLift K}
variable {A B : Type*} [AddCommGroup A] [Module (Robba K) A] [Module.Free (Robba K) A]
  [Module.Finite (Robba K) A] [AddCommGroup B] [Module (Robba K) B] [Module.Free (Robba K) B]
  [Module.Finite (Robba K) B]
variable {M : Type*} [AddCommGroup M] [Module (Robba K) M] [Module.Free (Robba K) M]
  [Module.Finite (Robba K) M]
open GroundTheory.PAdicHodge.PhiModule.SlopeFiltration
variable {Φ : M →ₛₗ[F.phi] M}
namespace GroundTheory.PAdicHodge.PhiModule.SlopeFiltration
theorem _root_.solution (S₁ S₂ : SlopeFiltration F Φ) :
    S₁.length = S₂.length ∧ S₁.N = S₂.N ∧ ∀ i < S₁.length, S₁.slope i = S₂.slope i := by

  have hN : ∀ i, S₁.N i = S₂.N i := by
    intro i
    induction i with
    | zero => rw [S₁.N_zero, S₂.N_zero]
    | succ i ih =>
      by_cases h₁ : i < S₁.length
      · by_cases h₂ : i < S₂.length
        · rcases le_total (S₁.slope i) (S₂.slope i) with hs | hs
          · obtain ⟨hle, hs'⟩ := step S₁ S₂ h₁ h₂ ih hs
            exact le_antisymm hle (step S₂ S₁ h₂ h₁ ih.symm hs').1
          · obtain ⟨hle, hs'⟩ := step S₂ S₁ h₂ h₁ ih.symm hs
            exact le_antisymm (step S₁ S₂ h₁ h₂ ih hs').1 hle
        · exfalso
          have h2 := S₂.N_of_le i (not_lt.1 h₂)
          have := S₁.lt_succ i h₁
          rw [ih, h2] at this
          exact (this.trans_le le_top).false
      · have h1 := S₁.N_of_le i (not_lt.1 h₁)
        by_cases h₂ : i < S₂.length
        · exfalso
          have := S₂.lt_succ i h₂
          rw [← ih, h1] at this
          exact (this.trans_le le_top).false
        · rw [S₁.N_of_le (i + 1) (by omega), S₂.N_of_le (i + 1) (by omega)]

  have hlen : S₁.length = S₂.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := S₂.lt_succ S₁.length h
      rw [← hN, ← hN, S₁.N_of_le _ le_rfl, S₁.N_of_le _ (by omega)] at this
      exact this.false
    · have := S₁.lt_succ S₂.length h
      rw [hN, hN, S₂.N_of_le _ le_rfl, S₂.N_of_le _ (by omega)] at this
      exact this.false
  refine ⟨hlen, funext hN, fun i hi => ?_⟩
  have hi₂ : i < S₂.length := hlen ▸ hi
  rcases le_total (S₁.slope i) (S₂.slope i) with hs | hs
  · exact le_antisymm hs (step S₁ S₂ hi hi₂ (hN i) hs).2
  · exact le_antisymm (step S₂ S₁ hi₂ hi (hN i).symm hs).2 hs
end GroundTheory.PAdicHodge.PhiModule.SlopeFiltration
