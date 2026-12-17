-- Prove2me | solution 1 for ShendeQSD.Synthesis.qsd
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-17T17:49:50.906168+00:00
-- url     : https://prove2.me/submissions/81ad43f7-c7f2-4003-81f9-009ecd7951de

import Definitions.hex_a0.hex_3a.Def_ShendeQSD_Synthesis_muxRot
import Definitions.hex_d5.hex_1b.Def_ShendeQSD_Synthesis_rz
import Definitions.hex_cc.hex_c4.Def_ShendeQSD_Synthesis_ry
import Theorems.hex_c1.hex_8d.Thm_ShendeQSD_Synthesis_csd
import Theorems.hex_22.hex_fa.Thm_ShendeQSD_Synthesis_demultiplex

open scoped Kronecker
open ShendeQSD.Synthesis

theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (∀ U ∈ Matrix.unitaryGroup (Bool × ι) ℂ,
      ∃ V₁ ∈ Matrix.unitaryGroup ι ℂ, ∃ V₂ ∈ Matrix.unitaryGroup ι ℂ,
      ∃ V₃ ∈ Matrix.unitaryGroup ι ℂ, ∃ V₄ ∈ Matrix.unitaryGroup ι ℂ,
      ∃ α β γ : ι → ℝ,
        U = ((1 : Matrix Bool Bool ℂ) ⊗ₖ V₄) * muxRot rz γ * ((1 : Matrix Bool Bool ℂ) ⊗ₖ V₃) *
          muxRot ry β * ((1 : Matrix Bool Bool ℂ) ⊗ₖ V₂) * muxRot rz α *
          ((1 : Matrix Bool Bool ℂ) ⊗ₖ V₁)) ∧
    (∀ V₁ ∈ Matrix.unitaryGroup ι ℂ, ∀ V₂ ∈ Matrix.unitaryGroup ι ℂ,
      ∀ V₃ ∈ Matrix.unitaryGroup ι ℂ, ∀ V₄ ∈ Matrix.unitaryGroup ι ℂ,
      ∀ α β γ : ι → ℝ,
        ((1 : Matrix Bool Bool ℂ) ⊗ₖ V₄) * muxRot rz γ * ((1 : Matrix Bool Bool ℂ) ⊗ₖ V₃) *
          muxRot ry β * ((1 : Matrix Bool Bool ℂ) ⊗ₖ V₂) * muxRot rz α *
          ((1 : Matrix Bool Bool ℂ) ⊗ₖ V₁) ∈ Matrix.unitaryGroup (Bool × ι) ℂ) := by
  refine ⟨?_, ?_⟩
  · intro U hU
    obtain ⟨A₁, hA₁, B₁, hB₁, A₂, hA₂, B₂, hB₂, C, S, hCS, hUeq⟩ := csd.1 U hU
    obtain ⟨β, hβ⟩ := csd.2.2 C S hCS
    obtain ⟨V₄, hV₄, V₃, hV₃, γ, hγ⟩ := demultiplex.1 A₁ hA₁ B₁ hB₁
    obtain ⟨V₂, hV₂, V₁, hV₁, α, hα⟩ := demultiplex.1 A₂ hA₂ B₂ hB₂
    refine ⟨V₁, hV₁, V₂, hV₂, V₃, hV₃, V₄, hV₄, α, β, γ, ?_⟩
    rw [hUeq, hβ, hγ, hα]
    simp only [Matrix.mul_assoc]
  · intro V₁ hV₁ V₂ hV₂ V₃ hV₃ V₄ hV₄ α β γ
    obtain ⟨A₁, hA₁, B₁, hB₁, h1⟩ := demultiplex.2.1 V₄ hV₄ V₃ hV₃ γ
    obtain ⟨A₂, hA₂, B₂, hB₂, h2⟩ := demultiplex.2.1 V₂ hV₂ V₁ hV₁ α
    let C : ι → ℝ := fun i => Real.cos (β i / 2)
    let S : ι → ℝ := fun i => -Real.sin (β i / 2)
    have hCS : ∀ i, C i ^ 2 + S i ^ 2 = 1 := by
      intro i
      dsimp only [C, S]
      rw [neg_sq]
      exact Real.cos_sq_add_sin_sq (β i / 2)
    have hry : muxRot ry β = csMat C S := by
      ext ⟨a, i⟩ ⟨b, j⟩
      by_cases hij : i = j
      · subst hij
        cases a <;> cases b <;> simp [muxRot, ry, csMat, C, S]
      · simp [muxRot, csMat, hij]
    have hprod :
        ((1 : Matrix Bool Bool ℂ) ⊗ₖ V₄) * muxRot rz γ * ((1 : Matrix Bool Bool ℂ) ⊗ₖ V₃) *
          muxRot ry β * ((1 : Matrix Bool Bool ℂ) ⊗ₖ V₂) * muxRot rz α *
          ((1 : Matrix Bool Bool ℂ) ⊗ₖ V₁) =
        mux2 A₁ B₁ * csMat C S * mux2 A₂ B₂ := by
      rw [← h1, ← h2, ← hry]
      simp only [Matrix.mul_assoc]
    rw [hprod]
    exact csd.2.1 A₁ hA₁ B₁ hB₁ A₂ hA₂ B₂ hB₂ C S hCS
