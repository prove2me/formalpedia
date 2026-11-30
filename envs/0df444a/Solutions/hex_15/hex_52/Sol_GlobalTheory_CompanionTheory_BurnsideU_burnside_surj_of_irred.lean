-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BurnsideU.burnside_surj_of_irred
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:03:07.854933+00:00
-- url     : https://prove2.me/submissions/716eef75-518d-40b0-b5f8-59939f4a41d4

import Mathlib
import Definitions.hex_06.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOfIrred
import Theorems.hex_d7.hex_d9.Thm_GlobalTheory_CompanionTheory_BurnsideU_mem_of_irred

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u v
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BurnsideU
namespace GlobalTheory.CompanionTheory.BurnsideU
theorem _root_.solution {A : Type u} {V : Type v} [Ring A] [Algebra ℂ A] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : A →ₐ[ℂ] Module.End ℂ V)
    (hirr : ∀ W : Submodule ℂ V, (∀ h, ∀ w ∈ W, ρ h w ∈ W) → W = ⊥ ∨ W = ⊤) :
    Function.Surjective ρ :=
    by
    intro f
    have hf : f ∈ ρ.range :=
      mem_of_irred ρ.range (fun W hW => hirr W fun h w hw => hW (ρ h) ⟨h, rfl⟩ w hw) f
    obtain ⟨h, rfl⟩ := (AlgHom.mem_range ρ).mp hf
    exact ⟨h, rfl⟩
end GlobalTheory.CompanionTheory.BurnsideU
