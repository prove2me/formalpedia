-- Prove2me | solution 1 for GlobalTheory.TorFin.WordSpan.adjoin_le_span
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:10:30.750795+00:00
-- url     : https://prove2.me/submissions/9db5f1db-0915-4336-99e8-fefd885eb183

import Mathlib
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_4f.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EnvelopingAlgebraLineWords
import Theorems.hex_bc.hex_63.Thm_GlobalTheory_TorFin_WordSpan_skew_decomp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.TorFin
open scoped ContDiff
open GlobalTheory GlobalTheory.TorFin GlobalTheory.TorFin.WordSpan
variable {n : ℕ} {G : Type} [Group G]
theorem solution {J : Matrix (Fin n) (Fin n) ℂ} (hJ : Jᴴ = J) (hdet : IsUnit J.det)
    {s : Matrix (Fin n) (Fin n) ℂ → G} (ρ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Module.End ℂ (smLoc J s)) :
    ∀ T ∈ Algebra.adjoin ℂ (Set.range ρ), T ∈ Submodule.span ℂ (words J s ρ) := by
  have hone : (1 : Module.End ℂ (smLoc J s)) ∈ Submodule.span ℂ (words J s ρ) :=
    Submodule.subset_span ⟨[], by simp, by simp⟩
  have hmul : ∀ x y, x ∈ Submodule.span ℂ (words J s ρ) → y ∈ Submodule.span ℂ (words J s ρ) →
      x * y ∈ Submodule.span ℂ (words J s ρ) := by
    intro x y hx hy
    have hxy := Submodule.mul_mem_mul hx hy
    rw [Submodule.span_mul_span] at hxy
    refine Submodule.span_le.mpr ?_ hxy
    rintro _ ⟨a, ⟨L, hL, rfl⟩, b, ⟨L', hL', rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨L ++ L', ?_, by simp [List.prod_append]⟩
    intro Z hZ
    rcases List.mem_append.mp hZ with h | h
    · exact hL Z h
    · exact hL' Z h
  let S : Subalgebra ℂ (Module.End ℂ (smLoc J s)) :=
    (Submodule.span ℂ (words J s ρ)).toSubalgebra hone hmul
  have hle : Algebra.adjoin ℂ (Set.range ρ) ≤ S := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨Y, rfl⟩
    obtain ⟨Z₁, Z₂, h₁, h₂, rfl⟩ := skew_decomp hJ hdet Y
    show ρ (Z₁ + Complex.I • Z₂) ∈ Submodule.span ℂ (words J s ρ)
    rw [map_add, map_smul]
    refine Submodule.add_mem _ (Submodule.subset_span ⟨[Z₁], by simpa using h₁, by simp⟩)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨[Z₂], by simpa using h₂, by simp⟩))
  intro T hT
  exact hle hT
