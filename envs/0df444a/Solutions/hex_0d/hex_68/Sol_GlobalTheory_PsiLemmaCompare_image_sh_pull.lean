-- Prove2me | solution 1 for GlobalTheory.PsiLemmaCompare.image_sh_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:01:00.333111+00:00
-- url     : https://prove2.me/submissions/0402a437-871d-4257-b599-410aa5589eb1

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_5e.hex_44.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_KernelCharacterDelta
import Definitions.hex_37.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicExistsIff
import Theorems.hex_45.hex_4b.Thm_GlobalTheory_PsiLemmaCompare_coe_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PsiLemmaCompare
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam GlobalTheory.IndefiniteRowSideFullHecke
variable {k : Type} [Field k] {V : Type} [AddCommGroup V] [Module k⸨X⸩ V] [Module k⟦X⟧ V] [Module k V]
  [IsScalarTower k⟦X⟧ k⸨X⸩ V] [IsScalarTower k k⸨X⸩ V] [IsScalarTower k k⟦X⟧ V]
namespace GlobalTheory.PsiLemmaCompare
theorem _root_.solution (ψ : k⸨X⸩ →ₗ[k] k⸨X⸩) (f Ψ : V →ₗ[k] V) (a : ℤ)
    (h3 : ψ '' {x | ∃ b : k⟦X⟧, x = vv k ^ a * (b : k⸨X⸩)} = Set.range (fun b : k⟦X⟧ => (b : k⸨X⸩)))
    (h1 : ∀ (a : k⸨X⸩) (x : V), Ψ (a • f x) = ψ a • x) (M₀ : Submodule k⟦X⟧ V) :
    Ψ '' (sh a (pull f M₀) : Set V) = (M₀ : Set V) := by
  ext m
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    have key : ∀ b : k⟦X⟧, Ψ (vv k ^ a • b • y) ∈ M₀ := by
      induction hy using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨m, hm, rfl⟩ := hx
        intro b
        have : ψ (vv k ^ a * (b : k⸨X⸩)) ∈ Set.range (fun b : k⟦X⟧ => (b : k⸨X⸩)) :=
          h3 ▸ ⟨_, ⟨b, rfl⟩, rfl⟩
        obtain ⟨c, hc⟩ := this
        rw [← coe_smul, ← mul_smul, h1, ← hc, coe_smul]
        exact M₀.smul_mem c hm
      | zero => intro b; simp
      | add x y _ _ hx hy => intro b; rw [smul_add, smul_add, map_add]; exact M₀.add_mem (hx b) (hy b)
      | smul c x _ hx => intro b; rw [← mul_smul b]; exact hx _
    simpa using key 1
  · intro hm
    have : (1 : k⸨X⸩) ∈ Set.range (fun b : k⟦X⟧ => (b : k⸨X⸩)) := ⟨1, map_one _⟩
    rw [← h3] at this
    obtain ⟨_, ⟨b, rfl⟩, hb⟩ := this
    refine ⟨_, ⟨b • f m, Submodule.smul_mem _ b (Submodule.subset_span ⟨m, hm, rfl⟩), rfl⟩, ?_⟩
    change Ψ (vv k ^ a • b • f m) = m
    rw [← coe_smul, ← mul_smul, h1, hb, one_smul]
end GlobalTheory.PsiLemmaCompare
