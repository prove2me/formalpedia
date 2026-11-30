-- Prove2me | solution 1 for PositivityTheory.HtPt.Gb.generatesDiff_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:40:04.156386+00:00
-- url     : https://prove2.me/submissions/0a662f1b-847c-4ecc-88d4-934fee86f39c

import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
import Definitions.hex_7f.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DifferentGeneratorDualIntegral
import Definitions.hex_ea.hex_d2.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GeneratesDiffMap
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Gb
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT TensorProduct
variable {A K : Type} [CommRing A] [Field K] [Algebra A K] {E : Type} [Field E] [NumberField E]
  {c : E ≃+* E} {p R N : ℕ}
  {Ω : Type} [AddCommGroup Ω] [Module K Ω] [Module A Ω] [IsScalarTower A K Ω]
  {D : HTChart A K c p R N Ω}
  {C O : Type} [Field C] [CommRing O] [Algebra O C] {κ' : O}
  {V Ω' : Type} [AddCommGroup V] [Module C V] [Module O V] [IsScalarTower O C V]
  [AddCommGroup Ω'] [Module C Ω'] [Module O Ω'] [IsScalarTower O C Ω']
  {φ : A →+* O} {P : HTPoint C O c κ' N V Ω'} {ι : D.om →ₛₗ[φ] Ω'}
namespace PositivityTheory.HtPt.Gb
theorem _root_.solution (hAK : Function.Injective (algebraMap A K)) {σ : E →+* K}
    {σ' : E →+* C} (hσ : ∀ a : 𝓞 E, σ (a : E) ∈ (algebraMap A K).range)
    (hφ : ∀ (a : 𝓞 E) (a' : A), algebraMap A K a' = σ (a : E) → algebraMap O C (φ a') = σ' (a : E))
    {d : A} (hd : GeneratesDiff σ d) : GeneratesDiff σ' (φ d) := by
  apply le_antisymm
  · have key : ∀ y ∈ Submodule.span A {y : K | ∃ x ∈ differentIdeal ℤ (𝓞 E), y = σ (x : E)},
        ∃ a', algebraMap A K a' = y ∧ algebraMap O C (φ a') ∈
          Submodule.span O {y : C | ∃ x ∈ differentIdeal ℤ (𝓞 E), y = σ' (x : E)} := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y h =>
        obtain ⟨x, hx, rfl⟩ := h
        obtain ⟨a', ha'⟩ := hσ x
        exact ⟨a', ha', Submodule.subset_span ⟨x, hx, hφ x a' ha'⟩⟩
      | zero => exact ⟨0, map_zero _, by simp⟩
      | add y z _ _ hy hz =>
        obtain ⟨a, ha, ha'⟩ := hy
        obtain ⟨b, hb, hb'⟩ := hz
        exact ⟨a + b, by rw [map_add, ha, hb], by
          rw [map_add, map_add]; exact Submodule.add_mem _ ha' hb'⟩
      | smul r y _ hy =>
        obtain ⟨a, ha, ha'⟩ := hy
        exact ⟨r * a, by rw [map_mul, ha, Algebra.smul_def], by
          rw [map_mul, map_mul, ← Algebra.smul_def]; exact Submodule.smul_mem _ _ ha'⟩
    obtain ⟨a', ha, ha'⟩ := key _ (hd.le (Submodule.mem_span_singleton_self _))
    rw [hAK ha] at ha'
    exact (Submodule.span_singleton_le_iff_mem _ _).2 ha'
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hd.ge (Submodule.subset_span ⟨x, hx, rfl⟩))
    refine Submodule.mem_span_singleton.2 ⟨φ a, ?_⟩
    rw [← hφ x (a * d) (by rw [map_mul, ← ha, Algebra.smul_def]), map_mul, map_mul,
      Algebra.smul_def]
end PositivityTheory.HtPt.Gb
