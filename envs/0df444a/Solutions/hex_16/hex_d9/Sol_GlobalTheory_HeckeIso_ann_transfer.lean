-- Prove2me | solution 1 for GlobalTheory.HeckeIso.ann_transfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:07:47.078544+00:00
-- url     : https://prove2.me/submissions/09c7ea03-bf7e-4955-8ad8-f76d21604009

import Mathlib
import Definitions.hex_e8.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GraphOfFixedGraph
import Theorems.hex_e7.hex_0d.Thm_GlobalTheory_HeckeIso_kill
import Theorems.hex_ba.hex_ba.Thm_GlobalTheory_HeckeIso_locAlg_mem
import Theorems.hex_72.hex_72.Thm_GlobalTheory_HeckeIso_avg_mem_locAlg
import Theorems.hex_37.hex_95.Thm_GlobalTheory_HeckeIso_avg_fixed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeckeIso
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
variable {ρ : G →* Module.End ℂ V}
variable {ι : Type} (ρ : G →* Module.End ℂ V) (Gv Gc : ι → Subgroup G) (J : Subgroup G)
variable {ρ Gv Gc J}
namespace GlobalTheory.HeckeIso
theorem _root_.solution {A B : Subgroup G} (hc : ∀ x ∈ A, ∀ y ∈ B, x * y = y * x)
    (hd : ∀ g, ∃ x ∈ A, ∃ y ∈ B, g = x * y)
    (hJ : ∀ k ∈ J, ∃ x ∈ A ⊓ J, ∃ y ∈ B ⊓ J, k = x * y) {P Q : Module.End ℂ V} (hP : IsAvg ρ (A ⊓ J) P)
    (hQ : IsAvg ρ (B ⊓ J) Q) {S₁ S₂ : Submodule ℂ V} (h₁ : Irr ρ S₁) (h₂ : Irr ρ S₂) (n₁ : fixIn ρ J S₁ ≠ ⊥)
    {X : Submodule ℂ (V × V)} (hX : IsGraph ρ A S₁ S₂ X) {c : Module.End ℂ V} (hcm : c ∈ locAlg ρ A B)
    (h0 : ∀ x ∈ fixIn ρ J S₁, c x = 0) : ∀ x ∈ fixIn ρ J S₂, c x = 0 := by
  have hd' : c * P ∈ locAlg ρ A B := mul_mem hcm (avg_mem_locAlg hc inf_le_left hP)
  have hQ' : Q ∈ locAlg ρ B A := avg_mem_locAlg (fun x hx y hy => (hc y hy x hx).symm) inf_le_left hQ
  have k1 : ∀ s ∈ S₁, (c * P) s = 0 := by
    refine kill hc hd h₁ _ hd'.1 (S₁.map Q) ?_ ?_ ?_ ?_
    · rintro _ ⟨s, hs, rfl⟩
      exact locAlg_mem hQ' h₁.stab hs
    · obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot n₁
      exact (Submodule.ne_bot_iff _).2 ⟨f, ⟨f, hf.1, hQ.self f fun k hk => hf.2 k hk.2⟩, hf0⟩
    · rintro x hx _ ⟨s, hs, rfl⟩
      exact ⟨ρ x s, h₁.stab x s hs, hQ'.1 x hx s⟩
    · rintro _ ⟨s, hs, rfl⟩
      exact h0 _ ⟨locAlg_mem (avg_mem_locAlg hc inf_le_left hP) h₁.stab (locAlg_mem hQ' h₁.stab hs),
        avg_fixed hc hJ hP (hQ.fix s)⟩
  have k2 : ∀ s ∈ S₂, (c * P) s = 0 := by
    refine kill hc hd h₂ _ hd'.1 (X.map (LinearMap.snd ℂ V V)) ?_ ?_ ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact (hX.mem z hz).2
    · obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hX.ne
      refine (Submodule.ne_bot_iff _).2 ⟨z.2, ⟨z, hz, rfl⟩, fun e => hz0 ?_⟩
      have : z.1 = 0 := hX.inj₂ _ (by rw [← e]; exact hz)
      exact Prod.ext this e
    · rintro x hx _ ⟨z, hz, rfl⟩
      exact ⟨_, hX.stab x hx z hz, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      have := hd'.2 X hX.stab z hz
      rw [k1 _ (hX.mem z hz).1] at this
      exact hX.inj₁ _ this
  intro x hx
  have := k2 x hx.1
  rwa [Module.End.mul_apply, hP.self x fun k hk => hx.2 k hk.2] at this
end GlobalTheory.HeckeIso
