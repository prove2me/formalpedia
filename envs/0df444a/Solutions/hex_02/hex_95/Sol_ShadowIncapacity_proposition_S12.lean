-- Prove2me | solution 1 for ShadowIncapacity.proposition_S12
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:38:08.377617+00:00
-- url     : https://prove2.me/submissions/ff3d23b0-8a03-4fa8-9967-3f3824a98915

import Mathlib
import Definitions.hex_01.hex_53.Def_ShadowIncapacity_Orders
import Definitions.hex_62.hex_72.Def_ShadowIncapacity_Qutrit

open ShadowIncapacity
open Matrix
open scoped ComplexOrder Kronecker BigOperators
open BenyOreshkov.AQEC (stinespringMap stinespringComp)

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

@[simp] private lemma b4_00 (α : ℂ) (u v : Fin 3 → ℂ) (Cm : Op (Fin 3)) : block4 α u v Cm 0 0 = α := rfl
@[simp] private lemma b4_01 (α : ℂ) (u v : Fin 3 → ℂ) (Cm : Op (Fin 3)) : block4 α u v Cm 0 1 = u 0 := rfl
@[simp] private lemma b4_02 (α : ℂ) (u v : Fin 3 → ℂ) (Cm : Op (Fin 3)) : block4 α u v Cm 0 2 = u 1 := rfl
@[simp] private lemma b4_03 (α : ℂ) (u v : Fin 3 → ℂ) (Cm : Op (Fin 3)) : block4 α u v Cm 0 3 = u 2 := rfl
@[simp] private lemma b4_10 (α : ℂ) (u v : Fin 3 → ℂ) (Cm : Op (Fin 3)) : block4 α u v Cm 1 0 = v 0 := rfl
@[simp] private lemma b4_11 (α : ℂ) (u v : Fin 3 → ℂ) (Cm : Op (Fin 3)) : block4 α u v Cm 1 1 = Cm 0 0 := rfl
@[simp] private lemma b4_12 (α : ℂ) (u v : Fin 3 → ℂ) (Cm : Op (Fin 3)) : block4 α u v Cm 1 2 = Cm 0 1 := rfl
@[simp] private lemma b4_13 (α : ℂ) (u v : Fin 3 → ℂ) (Cm : Op (Fin 3)) : block4 α u v Cm 1 3 = Cm 0 2 := rfl
@[simp] private lemma b4_20 (α : ℂ) (u v : Fin 3 → ℂ) (Cm : Op (Fin 3)) : block4 α u v Cm 2 0 = v 1 := rfl
@[simp] private lemma b4_21 (α : ℂ) (u v : Fin 3 → ℂ) (Cm : Op (Fin 3)) : block4 α u v Cm 2 1 = Cm 1 0 := rfl
@[simp] private lemma b4_22 (α : ℂ) (u v : Fin 3 → ℂ) (Cm : Op (Fin 3)) : block4 α u v Cm 2 2 = Cm 1 1 := rfl
@[simp] private lemma b4_23 (α : ℂ) (u v : Fin 3 → ℂ) (Cm : Op (Fin 3)) : block4 α u v Cm 2 3 = Cm 1 2 := rfl
@[simp] private lemma b4_30 (α : ℂ) (u v : Fin 3 → ℂ) (Cm : Op (Fin 3)) : block4 α u v Cm 3 0 = v 2 := rfl
@[simp] private lemma b4_31 (α : ℂ) (u v : Fin 3 → ℂ) (Cm : Op (Fin 3)) : block4 α u v Cm 3 1 = Cm 2 0 := rfl
@[simp] private lemma b4_32 (α : ℂ) (u v : Fin 3 → ℂ) (Cm : Op (Fin 3)) : block4 α u v Cm 3 2 = Cm 2 1 := rfl
@[simp] private lemma b4_33 (α : ℂ) (u v : Fin 3 → ℂ) (Cm : Op (Fin 3)) : block4 α u v Cm 3 3 = Cm 2 2 := rfl
@[simp] private lemma kr0 : krausΛ 0 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (1 : Op (Fin 3)) := rfl
@[simp] private lemma kr1 : krausΛ 1 = (1 / 2 : ℂ) • epsOp 0 := rfl
@[simp] private lemma kr2 : krausΛ 2 = (1 / 2 : ℂ) • epsOp 1 := rfl
@[simp] private lemma kr3 : krausΛ 3 = (1 / 2 : ℂ) • epsOp 2 := rfl


private lemma tr_single (K L : Op (Fin 3)) (a a' : Fin 3) :
    (K * Matrix.single a a' 1 * Lᴴ).trace = ∑ i, K i a * star (L i a') := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', mul_comm]

private lemma hsAdj_Λc (Z : Op (Fin 4)) (a a' : Fin 3) :
    hsAdj Λc Z a a' = ∑ b : Fin 4, ∑ b' : Fin 4, ∑ i : Fin 3,
      star (krausΛ b i a) * krausΛ b' i a' * Z b b' := by
  simp only [hsAdj, Λc, Matrix.of_apply, tr_single]
  simp [Finset.sum_mul, star_sum, mul_comm, Finset.mul_sum]

private lemma kr0' : krausΛ 0 = (((Real.sqrt 2 : ℝ) : ℂ) / 2) • (1 : Op (Fin 3)) := by
  rw [kr0]
  congr 1
  have h : Real.sqrt 2 ≠ 0 := by positivity
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  push_cast
  field_simp
  exact_mod_cast h2.symm


private lemma Λc_block (τ : Op (Fin 3)) : Λc τ =
    block4 (τ.trace / 2) (fun μ => (((Real.sqrt 2 : ℝ) : ℂ) / 4) * avec τ μ)
      (fun μ => -((((Real.sqrt 2 : ℝ) : ℂ) / 4) * avec τ μ))
      ((1 / 4 : ℂ) • (τ.trace • (1 : Op (Fin 3)) - τᵀ)) := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow]; simp
  ext b c
  fin_cases b <;> fin_cases c <;>
  simp [-kr0, kr0', -nsmul_eq_mul, two_nsmul, map_ofNat, Fin.sum_univ_three,
    Matrix.one_apply, epsOp, levi, avec, Λc, Matrix.trace, Matrix.mul_apply] <;> ring_nf <;> simp [hs] <;> ring_nf

private lemma hsAdj_Jsh (W : Op (Fin 4)) (j k : Fin 3) :
    hsAdj Jsh W j k = (1 / 3 : ℂ) * ((if j = k then W 0 0 + 2 * (W 1 1 + W 2 2 + W 3 3) else 0) +
      ((Real.sqrt 2 : ℝ) : ℂ) * (levi 0 j k * (W 0 1 - W 1 0) + levi 1 j k * (W 0 2 - W 2 0) +
        levi 2 j k * (W 0 3 - W 3 0)) - W j.succ k.succ - 2 * W k.succ j.succ) := by
  simp only [hsAdj, Matrix.of_apply, Fin.sum_univ_four]
  fin_cases j <;> fin_cases k <;>
  simp [-nsmul_eq_mul, two_nsmul, map_ofNat, Matrix.one_apply, Jsh, avec, Matrix.trace,
    Matrix.single_apply, Fin.sum_univ_three, levi] <;> ring_nf

set_option maxHeartbeats 16000000 in
private lemma s12_eq (τ : Op (Fin 3)) :
    outerDefect Λ Λc Jsh τ = (2 / 9 : ℂ) • ∑ μ : Fin 3, Gμ μ * τ * (Gμ μ)ᴴ := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow]; simp
  unfold outerDefect
  rw [Λc_block]
  ext ⟨j, k⟩ ⟨p, q⟩
  simp only [Matrix.of_apply, Matrix.sub_apply, hsAdj_Jsh, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.add_apply, Fin.sum_univ_four, Fin.sum_univ_three, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Gμ]
  fin_cases j <;> fin_cases k <;> fin_cases p <;> fin_cases q <;>
  simp [-nsmul_eq_mul, two_nsmul, map_ofNat, Matrix.one_apply, Jsh, avec, Λ, Matrix.trace,
    Matrix.single_apply, Fin.sum_univ_three, levi] <;> ring_nf <;> simp [hs] <;> ring_nf

private lemma sum_ite_fst {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] (a : α)
    (f : α → β → ℂ) : ∑ x : α, ∑ y : β, (if a = x then f x y else 0) = ∑ y, f a y := by
  rw [Finset.sum_comm]; simp

private lemma s12_cp : IsCP (outerDefect Λ Λc Jsh) := by
  have hfun : outerDefect Λ Λc Jsh = fun τ => (2 / 9 : ℂ) • ∑ μ : Fin 3, Gμ μ * τ * (Gμ μ)ᴴ :=
    funext s12_eq
  rw [hfun]
  intro r X hX
  let L : Fin 3 → Matrix (Fin r × (Fin 3 × Fin 3)) (Fin r × Fin 3) ℂ :=
    fun μ => Matrix.of fun x z => if x.1 = z.1 then Gμ μ x.2 z.2 else 0
  have hst : ∀ (p : Prop) [Decidable p] (a : ℂ), star (if p then a else 0) = if p then star a else 0 := by
    intro p _ a; split_ifs <;> simp
  have key : ampR (R := Fin r)
      (fun τ : Op (Fin 3) => (2 / 9 : ℂ) • ∑ μ : Fin 3, Gμ μ * τ * (Gμ μ)ᴴ) X =
      (2 / 9 : ℂ) • ∑ μ : Fin 3, L μ * X * (L μ)ᴴ := by
    ext x y
    simp only [ampR, Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, L, hst]
    congr 1
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp only [Fintype.sum_prod_type, ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, Finset.sum_mul]
    simp only [sum_ite_fst]
  rw [key]
  have h29 : (0 : ℂ) ≤ 2 / 9 := by
    rw [show (2 / 9 : ℂ) = ((2 / 9 : ℝ) : ℂ) by push_cast; ring]
    exact Complex.zero_le_real.2 (by norm_num)
  exact (Matrix.posSemidef_sum _ fun μ _ => hX.mul_mul_conjTranspose_same (L μ)).smul h29


/-- **Proposition S12** (Exact CP defect; arXiv:2607.24693v3, p. S16). For every `τ_A ∈ L(H_A)`,
`Δ(τ_A) = (2/9) Σ_{μ=0}^{2} G_μ τ_A G_μ†` (S81), where `Δ(τ) = L_{Λ(τ)} − J† ∘ L_{Λ^c(τ)} ∘ J` (S79)
is written as a matrix on `H_B ⊗ H_{B'}` via `E_{jk} ↔ |j⟩|k⟩`. Hence `Δ : L(H_A) → L(L(H_B))` is
completely positive. -/
theorem solution :
    (∀ τ : Op (Fin 3), outerDefect Λ Λc Jsh τ = (2 / 9 : ℂ) • ∑ μ : Fin 3, Gμ μ * τ * (Gμ μ)ᴴ) ∧
    IsCP (outerDefect Λ Λc Jsh) :=
  ⟨s12_eq, s12_cp⟩
