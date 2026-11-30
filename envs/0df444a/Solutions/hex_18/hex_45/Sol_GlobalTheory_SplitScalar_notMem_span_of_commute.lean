-- Prove2me | solution 1 for GlobalTheory.SplitScalar.notMem_span_of_commute
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:21:59.57172+00:00
-- url     : https://prove2.me/submissions/e65e0a79-7158-4bae-9f6b-ccdc62595468

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_0e.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_NotMemSpanOfCommute
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitScalar
open scoped ComplexOrder
namespace GlobalTheory.SplitScalar
theorem _root_.solution {V : Type} [AddCommGroup V] [Module ℂ V] (G : Set (Module.End ℂ V))
    (hc : ∀ a ∈ G, ∀ b ∈ G, Commute a b) (s : Set V) (hs : ∀ x ∈ s, ∃ g ∈ G, g x = 0) (f : V)
    (hf : ∀ B ∈ Submonoid.closure G, B f ≠ 0) : f ∉ Submodule.span ℂ s := by
  have h1 : ∀ a ∈ G, ∀ B ∈ Submonoid.closure G, Commute a B := by
    intro a ha B hB
    induction hB using Submonoid.closure_induction with
    | mem b hb => exact hc a ha b hb
    | one => exact Commute.one_right _
    | mul x y _ _ hx hy => exact hx.mul_right hy
  have h2 : ∀ A ∈ Submonoid.closure G, ∀ B ∈ Submonoid.closure G, Commute A B := by
    intro A hA B hB
    induction hA using Submonoid.closure_induction with
    | mem a ha => exact h1 a ha B hB
    | one => exact Commute.one_left _
    | mul x y _ _ hx hy => exact hx.mul_left hy
  have key : ∀ x ∈ Submodule.span ℂ s, ∃ B ∈ Submonoid.closure G, B x = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, hg, h⟩ := hs x hx
      exact ⟨g, Submonoid.subset_closure hg, h⟩
    | zero => exact ⟨1, one_mem _, rfl⟩
    | add x y _ _ hx hy =>
      obtain ⟨A, hA, ha⟩ := hx
      obtain ⟨B, hB, hb⟩ := hy
      refine ⟨A * B, mul_mem hA hB, ?_⟩
      rw [map_add]
      nth_rewrite 1 [(h2 A hA B hB).eq]
      rw [Module.End.mul_apply, Module.End.mul_apply, ha, hb, map_zero, map_zero, add_zero]
    | smul c x _ hx =>
      obtain ⟨A, hA, ha⟩ := hx
      exact ⟨A, hA, by rw [map_smul, ha, smul_zero]⟩
  intro h
  obtain ⟨B, hB, hb⟩ := key f h
  exact hf B hB hb
end GlobalTheory.SplitScalar
