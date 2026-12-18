-- Prove2me | solution 1 for InfoPotentialQIC.lemma_4_3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:41:29.610257+00:00
-- url     : https://prove2.me/submissions/01c47838-030a-4c17-a6a4-6f7dcd52b93b
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_57.hex_1e.Def_InfoPotentialQIC_AND
import Theorems.hex_80.hex_29.Thm_InfoPotentialQIC_lemma_6_2
import Theorems.hex_12.hex_48.Thm_InfoPotentialQIC_lemma_6_3
import Theorems.hex_f2.hex_f9.Thm_InfoPotentialQIC_lemma_6_4
import Theorems.hex_99.hex_a9.Thm_InfoPotentialQIC_lemma_6_5

open Matrix ComplexConjugate
open scoped ComplexOrder Kronecker

namespace InfoPotentialQIC.Aux33

open InfoPotentialQIC Polynomial

/-- The indicator of the nonzero reals, whose functional calculus is the support projection. -/
noncomputable def sF : ℝ → ℝ := fun x => if x = 0 then 0 else 1

theorem suppProj_def {ι : Type} [Fintype ι] [DecidableEq ι] (σ : Matrix ι ι ℂ) :
    suppProj σ = cfc sF σ := rfl

theorem contOn {ι : Type} [Fintype ι] [DecidableEq ι] (σ : Matrix ι ι ℂ) (f : ℝ → ℝ) :
    ContinuousOn f (spectrum ℝ σ) :=
  (Matrix.finite_real_spectrum (A := σ)).continuousOn f

/-- Properties of the support projection of a Hermitian matrix. -/
theorem suppProj_props {ι : Type} [Fintype ι] [DecidableEq ι] (σ : Matrix ι ι ℂ)
    (hσ : σ.IsHermitian) :
    (suppProj σ)ᴴ = suppProj σ ∧ suppProj σ * suppProj σ = suppProj σ ∧
      (∃ G : Matrix ι ι ℂ, suppProj σ = σ * G) ∧ suppProj σ * σ = σ := by
  have hsa : IsSelfAdjoint σ := hσ
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := cfc_predicate sF σ
    exact h
  · rw [suppProj_def, ← cfc_mul sF sF σ (contOn σ _) (contOn σ _)]
    apply cfc_congr
    intro x _
    simp only [sF]
    split_ifs <;> simp
  · refine ⟨cfc (fun x : ℝ => if x = 0 then 0 else x⁻¹) σ, ?_⟩
    have hmul := cfc_mul (fun x : ℝ => x) (fun x : ℝ => if x = 0 then 0 else x⁻¹) σ
      (contOn σ _) (contOn σ _)
    rw [cfc_id' ℝ σ] at hmul
    rw [suppProj_def, ← hmul]
    apply cfc_congr
    intro x _
    simp only [sF]
    split_ifs with h
    · simp [h]
    · field_simp
  · have hmul := cfc_mul sF (fun x : ℝ => x) σ (contOn σ _) (contOn σ _)
    rw [cfc_id' ℝ σ] at hmul
    rw [suppProj_def, ← hmul]
    conv_rhs => rw [← cfc_id' ℝ σ]
    apply cfc_congr
    intro x _
    simp only [sF]
    split_ifs with h
    · simp [h]
    · simp

/-- Intertwining of polynomial calculus with an isometric conjugation. -/
theorem aeval_intertwine {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (V : Matrix κ ι ℂ) (hV : Vᴴ * V = 1) (σ : Matrix ι ι ℂ) (q : ℝ[X]) :
    aeval (V * σ * Vᴴ) q * V = V * aeval σ q := by
  induction q using Polynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  | add p q hp hq =>
    rw [map_add, map_add, Matrix.add_mul, Matrix.mul_add, hp, hq]
  | monomial n a h =>
    have e1 : (C a * X ^ (n + 1) : ℝ[X]) = C a * X ^ n * X := by ring
    have hL : aeval (V * σ * Vᴴ) (C a * X ^ n * X) =
        aeval (V * σ * Vᴴ) (C a * X ^ n) * (V * σ * Vᴴ) := by
      rw [map_mul, aeval_X]
    have hR : aeval σ (C a * X ^ n * X) = aeval σ (C a * X ^ n) * σ := by
      rw [map_mul, aeval_X]
    rw [e1, hL, hR]
    calc aeval (V * σ * Vᴴ) (C a * X ^ n) * (V * σ * Vᴴ) * V
        = aeval (V * σ * Vᴴ) (C a * X ^ n) * V * σ * (Vᴴ * V) := by
          simp only [Matrix.mul_assoc]
      _ = V * aeval σ (C a * X ^ n) * σ := by rw [hV, Matrix.mul_one, h]
      _ = V * (aeval σ (C a * X ^ n) * σ) := by rw [Matrix.mul_assoc]

/-- The functional calculus (with `f 0 = 0`) commutes with an isometric conjugation. -/
theorem cfc_conj_isometry {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (V : Matrix κ ι ℂ) (hV : Vᴴ * V = 1) (σ : Matrix ι ι ℂ) (hσ : σ.IsHermitian)
    (f : ℝ → ℝ) (hf : f 0 = 0) :
    cfc f (V * σ * Vᴴ) = V * cfc f σ * Vᴴ := by
  classical
  have hsa : IsSelfAdjoint σ := hσ
  have hsa' : IsSelfAdjoint (V * σ * Vᴴ) := by
    show (V * σ * Vᴴ)ᴴ = V * σ * Vᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hσ.eq, Matrix.mul_assoc]
  set S : Finset ℝ := ((Matrix.finite_real_spectrum (A := σ)).union
    ((Matrix.finite_real_spectrum (A := V * σ * Vᴴ)).union (Set.finite_singleton 0))).toFinset
    with hS
  set p : ℝ[X] := Lagrange.interpolate S id f with hp
  have hpS : ∀ x ∈ S, p.eval x = f x := by
    intro x hx
    have := Lagrange.eval_interpolate_at_node (s := S) (v := id) f
      (Set.injOn_id _) hx
    exact this
  have h0S : (0 : ℝ) ∈ S := by simp [hS]
  have h1 : cfc f σ = aeval σ p := by
    rw [← cfc_polynomial p σ]
    apply cfc_congr
    intro x hx
    exact (hpS x (by simp [hS, hx])).symm
  have h2 : cfc f (V * σ * Vᴴ) = aeval (V * σ * Vᴴ) p := by
    rw [← cfc_polynomial p (V * σ * Vᴴ)]
    apply cfc_congr
    intro x hx
    exact (hpS x (by simp [hS, hx])).symm
  have hp0 : p.eval 0 = 0 := by rw [hpS 0 h0S, hf]
  obtain ⟨q, hq⟩ : X ∣ p := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
    exact hp0
  rw [h1, h2, hq, mul_comm, map_mul, map_mul, aeval_X, aeval_X]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, aeval_intertwine V hV σ q]
  simp only [Matrix.mul_assoc]

/-- The homogeneous equation has only the trivial solution on `supp σ`. -/
theorem homog_zero {ι : Type} [Fintype ι] [DecidableEq ι] (u : ℝ) (hu : 0 < u)
    (ρ σ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (N : Matrix ι ι ℂ)
    (hNP : N = suppProj σ * N * suppProj σ)
    (hE : suppProj σ * (ρ * N + (u : ℂ) • (N * σ)) * suppProj σ = 0) : N = 0 := by
  obtain ⟨hPh, hPP, ⟨G, hPG⟩, hPσ⟩ := suppProj_props σ hσ.1
  set P := suppProj σ with hP
  have hNH : Nᴴ = P * Nᴴ * P := by
    conv_lhs => rw [hNP]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPh, Matrix.mul_assoc]
  have htr : (Nᴴ * ρ * N).trace + (u : ℂ) * (N * σ * Nᴴ).trace = 0 := by
    have e1 : (Nᴴ * (P * (ρ * N + (u : ℂ) • (N * σ)) * P)).trace =
        (Nᴴ * (ρ * N + (u : ℂ) • (N * σ))).trace := by
      rw [show Nᴴ * (P * (ρ * N + (u : ℂ) • (N * σ)) * P) =
          (Nᴴ * P * (ρ * N + (u : ℂ) • (N * σ))) * P by simp only [Matrix.mul_assoc]]
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hNH]
    rw [hE, Matrix.mul_zero, Matrix.trace_zero] at e1
    rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at e1
    have e2 : (Nᴴ * (N * σ)).trace = (N * σ * Nᴴ).trace := Matrix.trace_mul_comm _ _
    rw [e2, ← Matrix.mul_assoc] at e1
    exact e1.symm
  have hA1 : 0 ≤ (Nᴴ * ρ * N).trace := (hρ.conjTranspose_mul_mul_same N).trace_nonneg
  have hA2 : 0 ≤ (N * σ * Nᴴ).trace := (hσ.mul_mul_conjTranspose_same N).trace_nonneg
  have hT2 : (N * σ * Nᴴ).trace = 0 := by
    have r1 := congrArg Complex.re htr
    have i2 := (Complex.nonneg_iff.mp hA2).2
    have r1' := (Complex.nonneg_iff.mp hA1).1
    have r2' := (Complex.nonneg_iff.mp hA2).1
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.zero_re] at r1
    apply Complex.ext
    · simp only [Complex.zero_re]
      nlinarith
    · simp only [Complex.zero_im]
      exact i2.symm
  have hNσN : N * σ * Nᴴ = 0 := ((hσ.mul_mul_conjTranspose_same N).trace_eq_zero_iff).mp hT2
  have hσN : σ * Nᴴ = 0 := by
    have hv : ∀ x : ι → ℂ, σ *ᵥ (Nᴴ *ᵥ x) = 0 := by
      intro x
      apply (hσ.dotProduct_mulVec_zero_iff (Nᴴ *ᵥ x)).mp
      have : star x ⬝ᵥ (N * σ * Nᴴ) *ᵥ x = 0 := by rw [hNσN, Matrix.zero_mulVec, dotProduct_zero]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec] at this
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
      exact this
    ext i j
    have := congrFun (hv (Pi.single j 1)) i
    rw [Matrix.mulVec_mulVec] at this
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
  have hNσ : N * σ = 0 := by
    have := congrArg Matrix.conjTranspose hσN
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hσ.1.eq,
      Matrix.conjTranspose_zero] at this
    exact this
  rw [hNP, Matrix.mul_assoc, hPG, ← Matrix.mul_assoc N σ G, hNσ, Matrix.zero_mul,
    Matrix.mul_zero]

/-- Uniqueness of the solution of eq. (1) on `supp σ`. -/
theorem fuSolution_unique {ι : Type} [Fintype ι] [DecidableEq ι] (u : ℝ) (hu : 0 < u)
    (ρ σ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (M₁ M₂ : Matrix ι ι ℂ)
    (h₁ : IsFuSolution u ρ σ M₁) (h₂ : IsFuSolution u ρ σ M₂) : M₁ = M₂ := by
  have h := homog_zero u hu ρ σ hρ hσ (M₁ - M₂) (by
      rw [Matrix.mul_sub, Matrix.sub_mul, ← h₁.1, ← h₂.1]) (by
      have e : suppProj σ * (ρ * (M₁ - M₂) + (u : ℂ) • ((M₁ - M₂) * σ)) * suppProj σ =
          suppProj σ * (ρ * M₁ + (u : ℂ) • (M₁ * σ)) * suppProj σ -
            suppProj σ * (ρ * M₂ + (u : ℂ) • (M₂ * σ)) * suppProj σ := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, smul_sub, Matrix.mul_add, Matrix.add_mul]
        abel
      rw [e, h₁.2, h₂.2, sub_self])
  exact sub_eq_zero.mp h

/-- Existence of the solution of eq. (1) on `supp σ` (finite dimension: injective implies
surjective). -/
theorem fuSolution_exists {ι : Type} [Fintype ι] [DecidableEq ι] (u : ℝ) (hu : 0 < u)
    (ρ σ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    ∃ M, IsFuSolution u ρ σ M := by
  obtain ⟨hPh, hPP, ⟨G, hPG⟩, hPσ⟩ := suppProj_props σ hσ.1
  set P := suppProj σ with hP
  let Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
    { toFun := fun M => P * (ρ * (P * M * P) + (u : ℂ) • ((P * M * P) * σ)) * P + (M - P * M * P)
      map_add' := fun A B => by
        simp only [Matrix.mul_add, Matrix.add_mul, smul_add]
        abel
      map_smul' := fun c A => by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          RingHom.id_apply]
        module }
  have hPXP : ∀ X : Matrix ι ι ℂ, P * (P * X * P) * P = P * X * P := by
    intro X
    calc P * (P * X * P) * P = (P * P) * X * (P * P) := by simp only [Matrix.mul_assoc]
      _ = P * X * P := by rw [hPP]
  have hproj : ∀ M, P * Φ M * P = P * (ρ * (P * M * P) + (u : ℂ) • ((P * M * P) * σ)) * P := by
    intro M
    show P * (P * (ρ * (P * M * P) + (u : ℂ) • ((P * M * P) * σ)) * P + (M - P * M * P)) * P = _
    rw [Matrix.mul_add, Matrix.add_mul, hPXP, Matrix.mul_sub, Matrix.sub_mul, hPXP, sub_self,
      add_zero]
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro M hM
    have h1 := hproj M
    rw [hM, Matrix.mul_zero, Matrix.zero_mul] at h1
    have hN : P * M * P = 0 := by
      apply homog_zero u hu ρ σ hρ hσ (P * M * P) (hPXP M).symm h1.symm
    have h2 : M - P * M * P = 0 := by
      have : Φ M = P * (ρ * (P * M * P) + (u : ℂ) • ((P * M * P) * σ)) * P + (M - P * M * P) :=
        rfl
      rw [hM, ← h1, zero_add] at this
      exact this.symm
    rw [hN, sub_zero] at h2
    exact h2
  have hsurj : Function.Surjective Φ := LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨M, hM⟩ := hsurj (P * (ρ - σ) * P)
  have h1 := hproj M
  rw [hM, hPXP] at h1
  have h2 : M = P * M * P := by
    have : Φ M = P * (ρ * (P * M * P) + (u : ℂ) • ((P * M * P) * σ)) * P + (M - P * M * P) := rfl
    rw [hM, ← h1] at this
    have h3 : M - P * M * P = 0 := by
      have := congrArg (fun X => X - P * (ρ - σ) * P) this
      simp only [sub_self, add_sub_cancel_left] at this
      exact this.symm
    exact (sub_eq_zero.mp h3)
  refine ⟨M, h2, ?_⟩
  rw [← h2] at h1
  exact h1.symm

/-- `N σ N† = 0`-type vanishing on `supp σ`: if `N = P N P` and `Tr(N σ N†) = 0` then `N = 0`. -/
theorem zero_of_trace {ι : Type} [Fintype ι] [DecidableEq ι] (σ : Matrix ι ι ℂ)
    (hσ : σ.PosSemidef) (N : Matrix ι ι ℂ) (hNP : N = suppProj σ * N * suppProj σ)
    (hT2 : (N * σ * Nᴴ).trace = 0) : N = 0 := by
  obtain ⟨hPh, hPP, ⟨G, hPG⟩, hPσ⟩ := suppProj_props σ hσ.1
  have hNσN : N * σ * Nᴴ = 0 := ((hσ.mul_mul_conjTranspose_same N).trace_eq_zero_iff).mp hT2
  have hσN : σ * Nᴴ = 0 := by
    have hv : ∀ x : ι → ℂ, σ *ᵥ (Nᴴ *ᵥ x) = 0 := by
      intro x
      apply (hσ.dotProduct_mulVec_zero_iff (Nᴴ *ᵥ x)).mp
      have : star x ⬝ᵥ (N * σ * Nᴴ) *ᵥ x = 0 := by rw [hNσN, Matrix.zero_mulVec, dotProduct_zero]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec] at this
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
      exact this
    ext i j
    have := congrFun (hv (Pi.single j 1)) i
    rw [Matrix.mulVec_mulVec] at this
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
  have hNσ : N * σ = 0 := by
    have := congrArg Matrix.conjTranspose hσN
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hσ.1.eq,
      Matrix.conjTranspose_zero] at this
    exact this
  rw [hNP, Matrix.mul_assoc, hPG, ← Matrix.mul_assoc N σ G, hNσ, Matrix.zero_mul,
    Matrix.mul_zero]

/-- The real bilinear form `⟨X, Y⟩ = Re Tr(X† Y)`. -/
noncomputable def Bf {ι : Type} [Fintype ι] (X Y : Matrix ι ι ℂ) : ℝ := (Xᴴ * Y).trace.re

/-- The operator `M ↦ ρ M + u M σ` of eq. (1). -/
noncomputable def Af {ι : Type} [Fintype ι] (u : ℝ) (ρ σ M : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ρ * M + (u : ℂ) • (M * σ)

section BfLemmas

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem Bf_symm (X Y : Matrix ι ι ℂ) : Bf X Y = Bf Y X := by
  unfold Bf
  have h : (Yᴴ * X) = (Xᴴ * Y)ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [h, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]

theorem Bf_add_left (X Y Z : Matrix ι ι ℂ) : Bf (X + Y) Z = Bf X Z + Bf Y Z := by
  unfold Bf
  rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add, Complex.add_re]

theorem Bf_add_right (X Y Z : Matrix ι ι ℂ) : Bf X (Y + Z) = Bf X Y + Bf X Z := by
  unfold Bf
  rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]

theorem Af_add (u : ℝ) (ρ σ X Y : Matrix ι ι ℂ) : Af u ρ σ (X + Y) = Af u ρ σ X + Af u ρ σ Y := by
  unfold Af
  rw [Matrix.mul_add, Matrix.add_mul, smul_add]
  abel

theorem Bf_Af (u : ℝ) (ρ σ X Y : Matrix ι ι ℂ) (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    Bf X (Af u ρ σ Y) = Bf (Af u ρ σ X) Y := by
  unfold Bf Af
  rw [Matrix.mul_add, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add,
    Matrix.trace_add, Complex.add_re, Complex.add_re]
  congr 1
  · rw [Matrix.conjTranspose_mul, hρ.eq, Matrix.mul_assoc]
  · rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hσ.eq, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul, Complex.star_def,
      Complex.conj_ofReal]
    congr 2
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]

theorem Lvar_eq (u : ℝ) (ρ σ M : Matrix ι ι ℂ) :
    Lvar u ρ σ M = 2 * Bf M (ρ - σ) - Bf M (Af u ρ σ M) := by
  unfold Lvar Bf Af
  rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul, Complex.re_ofReal_mul]
  have h1 : (ρ * M * Mᴴ).trace = (Mᴴ * (ρ * M)).trace := by
    rw [Matrix.trace_mul_comm]
  have h2 : (σ * Mᴴ * M).trace = (Mᴴ * (M * σ)).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [h1, h2]
  ring

theorem Bf_Af_self (u : ℝ) (ρ σ D : Matrix ι ι ℂ) :
    Bf D (Af u ρ σ D) = (Dᴴ * ρ * D).trace.re + u * (D * σ * Dᴴ).trace.re := by
  unfold Bf Af
  rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul, Complex.re_ofReal_mul, ← Matrix.mul_assoc]
  congr 2
  rw [Matrix.trace_mul_comm, Matrix.mul_assoc]

theorem Lvar_expand (u : ℝ) (ρ σ M₀ D : Matrix ι ι ℂ) (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (hM₀ : Af u ρ σ M₀ = ρ - σ) :
    Lvar u ρ σ (M₀ + D) = Lvar u ρ σ M₀ - Bf D (Af u ρ σ D) := by
  rw [Lvar_eq, Lvar_eq, Af_add, hM₀, Bf_add_left, Bf_add_left, Bf_add_right, Bf_add_right]
  have e1 : Bf M₀ (Af u ρ σ D) = Bf D (ρ - σ) := by
    rw [Bf_Af u ρ σ M₀ D hρ hσ, hM₀, Bf_symm]
  rw [e1]
  ring

end BfLemmas

/-- Part 1 of Lemma 3.2. -/
theorem part1 {ι : Type} [Fintype ι] [DecidableEq ι] (u : ℝ) (hu : 0 < u)
    (ρ σ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hsupp : SuppLE ρ σ) :
    (IsGreatest {L : ℝ | ∃ M : Matrix ι ι ℂ, M = suppProj σ * M * suppProj σ ∧ L = Lvar u ρ σ M}
        (Fu u ρ σ) ∧
      fuSolution u ρ σ = suppProj σ * fuSolution u ρ σ * suppProj σ ∧
      ρ * fuSolution u ρ σ + (u : ℂ) • (fuSolution u ρ σ * σ) = ρ - σ ∧
      Lvar u ρ σ (fuSolution u ρ σ) = Fu u ρ σ ∧
      ∀ M : Matrix ι ι ℂ, M = suppProj σ * M * suppProj σ → Lvar u ρ σ M = Fu u ρ σ →
        M = fuSolution u ρ σ) := by
  obtain ⟨hPh, hPP, ⟨G, hPG⟩, hPσ⟩ := suppProj_props σ hσ.1
  have hex := fuSolution_exists u hu ρ σ hρ hσ
  have hsol : IsFuSolution u ρ σ (fuSolution u ρ σ) := by
    unfold fuSolution
    rw [dif_pos hex]
    exact hex.choose_spec
  set P := suppProj σ with hP
  set M₀ := fuSolution u ρ σ with hM₀def
  -- `P ρ = ρ` from the support condition
  have hPρ : P * ρ = ρ := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro x
    obtain ⟨y, hy⟩ := hsupp (LinearMap.mem_range_self (Matrix.toLin' ρ) x)
    simp only [Matrix.toLin'_apply] at hy ⊢
    rw [← Matrix.mulVec_mulVec, ← hy, Matrix.mulVec_mulVec, hPσ]
  have hρP : ρ * P = ρ := by
    have := congrArg Matrix.conjTranspose hPρ
    rw [Matrix.conjTranspose_mul, hρ.1.eq, hPh] at this
    exact this
  have hσP : σ * P = σ := by
    have := congrArg Matrix.conjTranspose hPσ
    rw [Matrix.conjTranspose_mul, hσ.1.eq, hPh] at this
    exact this
  have hM₀P : M₀ * P = M₀ := by
    conv_lhs => rw [hsol.1]
    rw [Matrix.mul_assoc, hPP]
    exact hsol.1.symm
  have hPM₀ : P * M₀ = M₀ := by
    conv_lhs => rw [hsol.1]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPP]
    exact hsol.1.symm
  -- the exact equation
  have heq : ρ * M₀ + (u : ℂ) • (M₀ * σ) = ρ - σ := by
    have h2 := hsol.2
    have eL : P * (ρ * M₀ + (u : ℂ) • (M₀ * σ)) * P = ρ * M₀ + (u : ℂ) • (M₀ * σ) := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      rw [← Matrix.mul_assoc, hPρ, Matrix.mul_assoc, hM₀P, ← Matrix.mul_assoc P M₀ σ, hPM₀,
        Matrix.mul_assoc, hσP]
    have eR : P * (ρ - σ) * P = ρ - σ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, hPρ, hPσ, hρP, hσP]
    rw [eL, eR] at h2
    exact h2
  have hAf : Af u ρ σ M₀ = ρ - σ := heq
  -- `L(M₀) = F_u`
  have hLF : Lvar u ρ σ M₀ = Fu u ρ σ := by
    rw [Lvar_eq, hAf]
    unfold Fu
    rw [← hM₀def]
    have : (((ρ - σ)ᴴ * M₀).trace).re = Bf M₀ (ρ - σ) := by
      rw [Bf_symm]; rfl
    rw [this]
    ring
  -- the quadratic gap
  have hgap : ∀ M : Matrix ι ι ℂ, Lvar u ρ σ M = Fu u ρ σ - Bf (M - M₀) (Af u ρ σ (M - M₀)) := by
    intro M
    have := Lvar_expand u ρ σ M₀ (M - M₀) hρ.1 hσ.1 hAf
    rw [add_sub_cancel] at this
    rw [this, hLF]
  have hnn : ∀ D : Matrix ι ι ℂ, 0 ≤ Bf D (Af u ρ σ D) := by
    intro D
    rw [Bf_Af_self]
    have h1 := (Complex.nonneg_iff.mp (hρ.conjTranspose_mul_mul_same D).trace_nonneg).1
    have h2 := (Complex.nonneg_iff.mp (hσ.mul_mul_conjTranspose_same D).trace_nonneg).1
    positivity
  refine ⟨⟨⟨M₀, hsol.1, hLF.symm⟩, ?_⟩, hsol.1, heq, hLF, ?_⟩
  · rintro L ⟨M, hM, rfl⟩
    rw [hgap M]
    linarith [hnn (M - M₀)]
  · intro M hM hLM
    have h0 : Bf (M - M₀) (Af u ρ σ (M - M₀)) = 0 := by
      rw [hgap M] at hLM
      linarith
    rw [Bf_Af_self] at h0
    set D := M - M₀ with hD
    have h1 := Complex.nonneg_iff.mp (hρ.conjTranspose_mul_mul_same D).trace_nonneg
    have h2 := Complex.nonneg_iff.mp (hσ.mul_mul_conjTranspose_same D).trace_nonneg
    have hT : (D * σ * Dᴴ).trace = 0 := by
      apply Complex.ext
      · simp only [Complex.zero_re]
        nlinarith
      · simp only [Complex.zero_im]
        exact h2.2.symm
    have hDP : D = P * D * P := by
      rw [hD, Matrix.mul_sub, Matrix.sub_mul, ← hM, ← hsol.1]
    have := zero_of_trace σ hσ D hDP hT
    exact (sub_eq_zero.mp this)

/-- The partial trace as a sum of compressions. -/
theorem ptraceL_eq_sum {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) :
    ptraceL ρ = ∑ a : A,
      (Matrix.of fun (x : A × B) (b : B) => if x = (a, b) then (1 : ℂ) else 0)ᴴ * ρ *
        (Matrix.of fun (x : A × B) (b : B) => if x = (a, b) then (1 : ℂ) else 0) := by
  ext b b'
  simp only [ptraceL, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro a _
  simp [apply_ite star, ite_mul, mul_ite, Finset.sum_ite_eq']

theorem ptraceL_posSemidef {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : ρ.PosSemidef) : (ptraceL ρ).PosSemidef := by
  rw [ptraceL_eq_sum]
  exact Matrix.posSemidef_sum _ (fun a _ => hρ.conjTranspose_mul_mul_same _)

theorem ptraceL_conj {T K K' : Type} [Fintype T] [DecidableEq T] [Fintype K] [DecidableEq K]
    [Fintype K'] [DecidableEq K'] (UK : Matrix K' K ℂ) (ρ : Matrix (T × K) (T × K) ℂ) :
    ptraceL (((1 : Matrix T T ℂ) ⊗ₖ UK) * ρ * ((1 : Matrix T T ℂ) ⊗ₖ UK)ᴴ) =
      UK * ptraceL ρ * UKᴴ := by
  have hE : ∀ a : T, ((1 : Matrix T T ℂ) ⊗ₖ UK)ᴴ *
      (Matrix.of fun (x : T × K') (b : K') => if x = (a, b) then (1 : ℂ) else 0) =
      (Matrix.of fun (x : T × K) (b : K) => if x = (a, b) then (1 : ℂ) else 0) * UKᴴ := by
    intro a
    ext ⟨s, j⟩ k
    simp only [Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.conjTranspose_apply,
      Matrix.kronecker_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]
    simp only [Prod.mk.injEq]
    by_cases hs : s = a
    · subst hs
      simp
    · simp [hs, Ne.symm hs]
  rw [ptraceL_eq_sum, ptraceL_eq_sum, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  set E' : Matrix (T × K') K' ℂ :=
    Matrix.of fun (x : T × K') (b : K') => if x = (a, b) then (1 : ℂ) else 0 with hE'
  set E : Matrix (T × K) K ℂ :=
    Matrix.of fun (x : T × K) (b : K) => if x = (a, b) then (1 : ℂ) else 0 with hEdef
  calc E'ᴴ * (((1 : Matrix T T ℂ) ⊗ₖ UK) * ρ * ((1 : Matrix T T ℂ) ⊗ₖ UK)ᴴ) * E'
      = (((1 : Matrix T T ℂ) ⊗ₖ UK)ᴴ * E')ᴴ * ρ * (((1 : Matrix T T ℂ) ⊗ₖ UK)ᴴ * E') := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        simp only [Matrix.mul_assoc]
    _ = (E * UKᴴ)ᴴ * ρ * (E * UKᴴ) := by rw [hE a]
    _ = UK * (Eᴴ * ρ * E) * UKᴴ := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        simp only [Matrix.mul_assoc]

/-- From `N σ N† = 0` with `σ ≥ 0` deduce `σ N† = 0`. -/
theorem mul_conjTranspose_eq_zero {ι : Type} [Fintype ι] [DecidableEq ι] (σ N : Matrix ι ι ℂ)
    (hσ : σ.PosSemidef) (hNσN : N * σ * Nᴴ = 0) : σ * Nᴴ = 0 := by
  have hv : ∀ x : ι → ℂ, σ *ᵥ (Nᴴ *ᵥ x) = 0 := by
    intro x
    apply (hσ.dotProduct_mulVec_zero_iff (Nᴴ *ᵥ x)).mp
    have : star x ⬝ᵥ (N * σ * Nᴴ) *ᵥ x = 0 := by rw [hNσN, Matrix.zero_mulVec, dotProduct_zero]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec] at this
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    exact this
  ext i j
  have := congrFun (hv (Pi.single j 1)) i
  rw [Matrix.mulVec_mulVec] at this
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this

/-- Characterization of the support projection. -/
theorem suppProj_eq_of {ι : Type} [Fintype ι] [DecidableEq ι] (σ Q : Matrix ι ι ℂ)
    (hσ : σ.IsHermitian) (hQh : Qᴴ = Q) (hQσ : Q * σ = σ) (hQG : ∃ G' : Matrix ι ι ℂ, Q = σ * G') :
    suppProj σ = Q := by
  obtain ⟨hPh, hPP, ⟨G, hPG⟩, hPσ⟩ := suppProj_props σ hσ
  obtain ⟨G', hG'⟩ := hQG
  have h1 : suppProj σ = Q * suppProj σ := by
    calc suppProj σ = σ * G := hPG
      _ = (Q * σ) * G := by rw [hQσ]
      _ = Q * (σ * G) := Matrix.mul_assoc _ _ _
      _ = Q * suppProj σ := by rw [← hPG]
  have h2 : Q = suppProj σ * Q := by
    calc Q = σ * G' := hG'
      _ = (suppProj σ * σ) * G' := by rw [hPσ]
      _ = suppProj σ * (σ * G') := Matrix.mul_assoc _ _ _
      _ = suppProj σ * Q := by rw [← hG']
  have h3 := congrArg Matrix.conjTranspose h1
  rw [Matrix.conjTranspose_mul, hPh, hQh] at h3
  rw [h3, ← h2]

theorem trace_ptraceL {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (Z : Matrix (A × B) (A × B) ℂ) : (ptraceL Z).trace = Z.trace := by
  simp only [Matrix.trace, Matrix.diag, ptraceL, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

/-- Part 2 of Lemma 3.2: the information potential as an integral of suprema. -/
theorem part2 (T K : Type) [Fintype T] [DecidableEq T] [Fintype K] [DecidableEq K]
    (α : Matrix T T ℂ) (hα : IsPosDefDensity α) (ω : Matrix (T × K) (T × K) ℂ)
    (hω : IsDensity ω) :
    infoPotential α ω =
      ∫ v in (1 : ℝ)..2, sSup {L : ℝ | ∃ M : Matrix (T × K) (T × K) ℂ,
        M = ((1 : Matrix T T ℂ) ⊗ₖ suppProj (ptraceL ω)) * M *
          ((1 : Matrix T T ℂ) ⊗ₖ suppProj (ptraceL ω)) ∧
        L = Lvar v ω (α ⊗ₖ ptraceL ω) M} := by
  set X := ptraceL ω with hX
  have hXpsd : X.PosSemidef := ptraceL_posSemidef ω hω.1
  obtain ⟨hSh, hSS, ⟨GX, hSG⟩, hSX⟩ := suppProj_props X hXpsd.1
  set S := suppProj X with hS
  have hαpsd : α.PosSemidef := hα.1.posSemidef
  have hσ : (α ⊗ₖ X).PosSemidef := Matrix.PosSemidef.kronecker hαpsd hXpsd
  have hαunit : IsUnit α.det := (Matrix.isUnit_iff_isUnit_det α).mp hα.1.isUnit
  -- the support projection of `α ⊗ X`
  have hsupp_eq : suppProj (α ⊗ₖ X) = (1 : Matrix T T ℂ) ⊗ₖ S := by
    apply suppProj_eq_of _ _ hσ.1
    · rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hSh]
    · rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hSX]
    · refine ⟨α⁻¹ ⊗ₖ GX, ?_⟩
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_nonsing_inv α hαunit, ← hSG]
  -- the support condition
  have hQω : ((1 : Matrix T T ℂ) ⊗ₖ S) * ω = ω := by
    set W : Matrix (T × K) (T × K) ℂ := (1 : Matrix T T ℂ) ⊗ₖ (1 - S) with hW
    have hWh : Wᴴ = W := by
      rw [hW, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_one, hSh]
    have hRX : (1 - S) * X = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hSX, sub_self]
    have hZ : W * ω * Wᴴ = 0 := by
      have hZpsd : (W * ω * Wᴴ).PosSemidef := hω.1.mul_mul_conjTranspose_same W
      apply hZpsd.trace_eq_zero_iff.mp
      rw [← trace_ptraceL, hW, ptraceL_conj, ← hX, hRX, Matrix.zero_mul, Matrix.trace_zero]
    have hωW : ω * Wᴴ = 0 := mul_conjTranspose_eq_zero ω W hω.1 hZ
    rw [hWh] at hωW
    have hsplit : ω = ω * ((1 : Matrix T T ℂ) ⊗ₖ S) + ω * W := by
      rw [← Matrix.mul_add, hW, ← Matrix.kronecker_add, add_sub_cancel, Matrix.one_kronecker_one,
        Matrix.mul_one]
    rw [hωW, add_zero] at hsplit
    have := congrArg Matrix.conjTranspose hsplit
    rw [Matrix.conjTranspose_mul, hω.1.1.eq, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, hSh] at this
    exact this.symm
  have hsuppLE : SuppLE ω (α ⊗ₖ X) := by
    intro y hy
    obtain ⟨x, rfl⟩ := hy
    refine ⟨(α⁻¹ ⊗ₖ GX) *ᵥ (ω *ᵥ x), ?_⟩
    simp only [Matrix.toLin'_apply]
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.mul_nonsing_inv α hαunit, ← hSG]
    conv_rhs => rw [← hQω]
    rw [Matrix.mulVec_mulVec]
  -- conclude pointwise in `v`
  unfold infoPotential
  apply intervalIntegral.integral_congr
  intro v hv
  have hv1 : 1 ≤ v := by
    rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hv
    exact hv.1
  have h1 := (part1 v (by linarith) ω (α ⊗ₖ X) hω.1 hσ hsuppLE).1
  rw [hsupp_eq] at h1
  exact (h1.csSup_eq).symm

section ConjSec

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (V : Matrix κ ι ℂ) (hV : Vᴴ * V = 1)
include hV

theorem cm (A B : Matrix ι ι ℂ) : V * A * Vᴴ * (V * B * Vᴴ) = V * (A * B) * Vᴴ := by
  calc V * A * Vᴴ * (V * B * Vᴴ) = V * A * (Vᴴ * V) * B * Vᴴ := by simp only [Matrix.mul_assoc]
    _ = V * (A * B) * Vᴴ := by rw [hV, Matrix.mul_one]; simp only [Matrix.mul_assoc]

theorem unconj (A : Matrix ι ι ℂ) : Vᴴ * (V * A * Vᴴ) * V = A := by
  calc Vᴴ * (V * A * Vᴴ) * V = (Vᴴ * V) * A * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
    _ = A := by rw [hV, Matrix.one_mul, Matrix.mul_one]

omit hV in
theorem ca (A B : Matrix ι ι ℂ) : V * A * Vᴴ + V * B * Vᴴ = V * (A + B) * Vᴴ := by
  rw [Matrix.mul_add, Matrix.add_mul]

omit hV in
theorem cs (A B : Matrix ι ι ℂ) : V * A * Vᴴ - V * B * Vᴴ = V * (A - B) * Vᴴ := by
  rw [Matrix.mul_sub, Matrix.sub_mul]

omit hV in
theorem csm (c : ℂ) (A : Matrix ι ι ℂ) : c • (V * A * Vᴴ) = V * (c • A) * Vᴴ := by
  rw [Matrix.mul_smul, Matrix.smul_mul]

theorem trace_conj (A : Matrix ι ι ℂ) : (V * A * Vᴴ).trace = A.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul]

omit hV in
theorem conjT (A : Matrix ι ι ℂ) : (V * A * Vᴴ)ᴴ = V * Aᴴ * Vᴴ := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

end ConjSec

/-- `F_u` is invariant under an isometric conjugation of both arguments. -/
theorem Fu_conj {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (V : Matrix κ ι ℂ) (hV : Vᴴ * V = 1) (u : ℝ) (hu : 0 < u)
    (ρ σ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    Fu u (V * ρ * Vᴴ) (V * σ * Vᴴ) = Fu u ρ σ := by
  have hρ' : (V * ρ * Vᴴ).PosSemidef := hρ.mul_mul_conjTranspose_same V
  have hσ' : (V * σ * Vᴴ).PosSemidef := hσ.mul_mul_conjTranspose_same V
  have hP' : suppProj (V * σ * Vᴴ) = V * suppProj σ * Vᴴ := by
    rw [suppProj_def, suppProj_def]
    exact cfc_conj_isometry V hV σ hσ.1 sF (by simp [sF])
  set P := suppProj σ with hP
  have hfwd : ∀ M, IsFuSolution u ρ σ M →
      IsFuSolution u (V * ρ * Vᴴ) (V * σ * Vᴴ) (V * M * Vᴴ) := by
    intro M hM
    refine ⟨?_, ?_⟩
    · rw [hP', cm V hV, cm V hV, ← hM.1]
    · rw [hP', cm V hV, cm V hV, csm, ca, cm V hV, cm V hV, cs, cm V hV, cm V hV, hM.2]
  have hbwd : ∀ M', IsFuSolution u (V * ρ * Vᴴ) (V * σ * Vᴴ) M' →
      IsFuSolution u ρ σ (Vᴴ * M' * V) := by
    intro M' hM'
    have h1 := hM'.1
    rw [hP'] at h1
    have e1 : Vᴴ * M' * V = P * (Vᴴ * M' * V) * P := by
      conv_lhs => rw [h1]
      calc Vᴴ * (V * P * Vᴴ * M' * (V * P * Vᴴ)) * V
          = (Vᴴ * V) * P * (Vᴴ * M' * V) * P * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
        _ = P * (Vᴴ * M' * V) * P := by rw [hV, Matrix.one_mul, Matrix.mul_one]
    have e2 : M' = V * (Vᴴ * M' * V) * Vᴴ := by
      conv_lhs => rw [h1]
      rw [e1]
      simp only [Matrix.mul_assoc]
    refine ⟨e1, ?_⟩
    have h2 := hM'.2
    rw [hP', e2, cm V hV, cm V hV, csm, ca, cm V hV, cm V hV, cs, cm V hV, cm V hV] at h2
    have h3 := congrArg (fun X => Vᴴ * X * V) h2
    simp only [unconj V hV] at h3
    exact h3
  unfold Fu fuSolution
  by_cases h : ∃ M, IsFuSolution u ρ σ M
  · have h' : ∃ M', IsFuSolution u (V * ρ * Vᴴ) (V * σ * Vᴴ) M' := ⟨_, hfwd _ h.choose_spec⟩
    rw [dif_pos h, dif_pos h']
    have e : h'.choose = V * h.choose * Vᴴ :=
      fuSolution_unique u hu _ _ hρ' hσ' _ _ h'.choose_spec (hfwd _ h.choose_spec)
    rw [e, cs, conjT, cm V hV, trace_conj V hV]
  · have h' : ¬ ∃ M', IsFuSolution u (V * ρ * Vᴴ) (V * σ * Vᴴ) M' :=
      fun ⟨M', hM'⟩ => h ⟨_, hbwd M' hM'⟩
    rw [dif_neg h, dif_neg h']
    simp


/-- The support condition for `α ⊗ ω_K` (with `α` positive definite). -/
theorem suppLE_kron (T K : Type) [Fintype T] [DecidableEq T] [Fintype K] [DecidableEq K]
    (α : Matrix T T ℂ) (hα : IsPosDefDensity α) (ω : Matrix (T × K) (T × K) ℂ)
    (hω : ω.PosSemidef) : SuppLE ω (α ⊗ₖ ptraceL ω) := by
  set X := ptraceL ω with hX
  have hXpsd : X.PosSemidef := ptraceL_posSemidef ω hω
  obtain ⟨hSh, hSS, ⟨GX, hSG⟩, hSX⟩ := suppProj_props X hXpsd.1
  set S := suppProj X with hS
  have hαunit : IsUnit α.det := (Matrix.isUnit_iff_isUnit_det α).mp hα.1.isUnit
  have hQω : ((1 : Matrix T T ℂ) ⊗ₖ S) * ω = ω := by
    set W : Matrix (T × K) (T × K) ℂ := (1 : Matrix T T ℂ) ⊗ₖ (1 - S) with hW
    have hWh : Wᴴ = W := by
      rw [hW, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_one, hSh]
    have hRX : (1 - S) * X = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hSX, sub_self]
    have hZ : W * ω * Wᴴ = 0 := by
      have hZpsd : (W * ω * Wᴴ).PosSemidef := hω.mul_mul_conjTranspose_same W
      apply hZpsd.trace_eq_zero_iff.mp
      rw [← trace_ptraceL, hW, ptraceL_conj, ← hX, hRX, Matrix.zero_mul, Matrix.trace_zero]
    have hωW : ω * Wᴴ = 0 := mul_conjTranspose_eq_zero ω W hω hZ
    rw [hWh] at hωW
    have hsplit : ω = ω * ((1 : Matrix T T ℂ) ⊗ₖ S) + ω * W := by
      rw [← Matrix.mul_add, hW, ← Matrix.kronecker_add, add_sub_cancel, Matrix.one_kronecker_one,
        Matrix.mul_one]
    rw [hωW, add_zero] at hsplit
    have := congrArg Matrix.conjTranspose hsplit
    rw [Matrix.conjTranspose_mul, hω.1.eq, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, hSh] at this
    exact this.symm
  intro y hy
  obtain ⟨x, rfl⟩ := hy
  refine ⟨(α⁻¹ ⊗ₖ GX) *ᵥ (ω *ᵥ x), ?_⟩
  simp only [Matrix.toLin'_apply]
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.mul_nonsing_inv α hαunit, ← hSG]
  conv_rhs => rw [← hQω]
  rw [Matrix.mulVec_mulVec]

theorem Bf_compress {ι : Type} [Fintype ι] [DecidableEq ι] (P M X : Matrix ι ι ℂ)
    (hPh : Pᴴ = P) (hM : M = P * M * P) : Bf M X = Bf M (P * X * P) := by
  unfold Bf
  conv_lhs => rw [hM]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPh]
  congr 1
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- `L(M_u) = F_u` (without any support condition). -/
theorem Lvar_sol {ι : Type} [Fintype ι] [DecidableEq ι] (u : ℝ) (hu : 0 < u)
    (ρ σ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    Lvar u ρ σ (fuSolution u ρ σ) = Fu u ρ σ := by
  obtain ⟨hPh, hPP, ⟨G, hPG⟩, hPσ⟩ := suppProj_props σ hσ.1
  have hex := fuSolution_exists u hu ρ σ hρ hσ
  have hsol : IsFuSolution u ρ σ (fuSolution u ρ σ) := by
    unfold fuSolution
    rw [dif_pos hex]
    exact hex.choose_spec
  rw [Lvar_eq]
  have e1 : Bf (fuSolution u ρ σ) (Af u ρ σ (fuSolution u ρ σ)) = Bf (fuSolution u ρ σ) (ρ - σ) := by
    rw [Bf_compress (suppProj σ) _ _ hPh hsol.1, Bf_compress (suppProj σ) _ (ρ - σ) hPh hsol.1]
    unfold Af
    rw [hsol.2]
  rw [e1]
  unfold Fu
  have : (((ρ - σ)ᴴ * fuSolution u ρ σ).trace).re = Bf (fuSolution u ρ σ) (ρ - σ) := by
    rw [Bf_symm]; rfl
  rw [this]
  ring

theorem ptraceR_eq_sum {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) :
    ptraceR ρ = ∑ b : B,
      (Matrix.of fun (x : A × B) (a : A) => if x = (a, b) then (1 : ℂ) else 0)ᴴ * ρ *
        (Matrix.of fun (x : A × B) (a : A) => if x = (a, b) then (1 : ℂ) else 0) := by
  ext a a'
  simp only [ptraceR, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro b _
  simp [apply_ite star, ite_mul, mul_ite, Finset.sum_ite_eq']

theorem ptraceR_posSemidef {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : ρ.PosSemidef) : (ptraceR ρ).PosSemidef := by
  rw [ptraceR_eq_sum]
  exact Matrix.posSemidef_sum _ (fun b _ => hρ.conjTranspose_mul_mul_same _)

theorem trace_kron_one {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    (A : Matrix I I ℂ) (X : Matrix (I × C) (I × C) ℂ) :
    ((A ⊗ₖ (1 : Matrix C C ℂ)) * X).trace = (A * ptraceR X).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.kronecker_apply, Matrix.one_apply,
    ptraceR, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

theorem ptraceR_sub {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    (X Y : Matrix (I × C) (I × C) ℂ) : ptraceR (X - Y) = ptraceR X - ptraceR Y := by
  ext i j
  simp [ptraceR, Finset.sum_sub_distrib]

theorem Lvar_kron {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    (u : ℝ) (ρ σ : Matrix (I × C) (I × C) ℂ) (m : Matrix I I ℂ) :
    Lvar u ρ σ (m ⊗ₖ (1 : Matrix C C ℂ)) = Lvar u (ptraceR ρ) (ptraceR σ) m := by
  unfold Lvar
  have h1 : ((m ⊗ₖ (1 : Matrix C C ℂ))ᴴ * (ρ - σ)).trace = (mᴴ * (ptraceR ρ - ptraceR σ)).trace := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, trace_kron_one, ptraceR_sub]
  have h2 : (ρ * (m ⊗ₖ (1 : Matrix C C ℂ)) * (m ⊗ₖ (1 : Matrix C C ℂ))ᴴ).trace =
      (ptraceR ρ * m * mᴴ).trace := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.mul_assoc,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.trace_mul_comm, trace_kron_one,
      Matrix.trace_mul_comm, Matrix.mul_assoc]
  have h3 : (σ * (m ⊗ₖ (1 : Matrix C C ℂ))ᴴ * (m ⊗ₖ (1 : Matrix C C ℂ))).trace =
      (ptraceR σ * mᴴ * m).trace := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.mul_assoc,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.trace_mul_comm, trace_kron_one,
      Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [h1, h2, h3]

/-- Part 1 of Lemma 3.3. -/
theorem part1_33 {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C] (u : ℝ)
    (hu : 0 < u) (ρ σ : Matrix (I × C) (I × C) ℂ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hsupp : SuppLE ρ σ) :
    Fu u ρ σ - Fu u (ptraceR ρ) (ptraceR σ) =
        (Matrix.trace (ρ * (fuSolution u ρ σ - fuSolution u (ptraceR ρ) (ptraceR σ) ⊗ₖ
            (1 : Matrix C C ℂ)) * (fuSolution u ρ σ - fuSolution u (ptraceR ρ) (ptraceR σ) ⊗ₖ
            (1 : Matrix C C ℂ))ᴴ)).re +
          u * (Matrix.trace (σ * (fuSolution u ρ σ - fuSolution u (ptraceR ρ) (ptraceR σ) ⊗ₖ
            (1 : Matrix C C ℂ))ᴴ * (fuSolution u ρ σ - fuSolution u (ptraceR ρ) (ptraceR σ) ⊗ₖ
            (1 : Matrix C C ℂ)))).re ∧
      0 ≤ (Matrix.trace (ρ * (fuSolution u ρ σ - fuSolution u (ptraceR ρ) (ptraceR σ) ⊗ₖ
            (1 : Matrix C C ℂ)) * (fuSolution u ρ σ - fuSolution u (ptraceR ρ) (ptraceR σ) ⊗ₖ
            (1 : Matrix C C ℂ))ᴴ)).re +
          u * (Matrix.trace (σ * (fuSolution u ρ σ - fuSolution u (ptraceR ρ) (ptraceR σ) ⊗ₖ
            (1 : Matrix C C ℂ))ᴴ * (fuSolution u ρ σ - fuSolution u (ptraceR ρ) (ptraceR σ) ⊗ₖ
            (1 : Matrix C C ℂ)))).re := by
  obtain ⟨_, _, hexact, hLF, _⟩ := part1 u hu ρ σ hρ hσ hsupp
  set M := fuSolution u ρ σ with hM
  set m := fuSolution u (ptraceR ρ) (ptraceR σ) with hm
  set Δ := M - m ⊗ₖ (1 : Matrix C C ℂ) with hΔ
  have hAf : Af u ρ σ M = ρ - σ := hexact
  have hexp := Lvar_expand u ρ σ M (-Δ) hρ.1 hσ.1 hAf
  have hMD : M + -Δ = m ⊗ₖ (1 : Matrix C C ℂ) := by rw [hΔ]; abel
  have hLs := Lvar_sol u hu (ptraceR ρ) (ptraceR σ) (ptraceR_posSemidef ρ hρ)
    (ptraceR_posSemidef σ hσ)
  rw [← hm] at hLs
  rw [hMD, Lvar_kron, hLs, hLF, Bf_Af_self] at hexp
  have e1 : ((-Δ)ᴴ * ρ * -Δ).trace = (ρ * Δ * Δᴴ).trace := by
    simp only [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  have e2 : (-Δ * σ * (-Δ)ᴴ).trace = (σ * Δᴴ * Δ).trace := by
    simp only [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  rw [e1, e2] at hexp
  have hnn1 : 0 ≤ (ρ * Δ * Δᴴ).trace.re := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    exact (Complex.nonneg_iff.mp (hρ.conjTranspose_mul_mul_same Δ).trace_nonneg).1
  have hnn2 : 0 ≤ (σ * Δᴴ * Δ).trace.re := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    exact (Complex.nonneg_iff.mp (hσ.mul_mul_conjTranspose_same Δ).trace_nonneg).1
  constructor
  · linarith
  · positivity

/-- `u ↦ F_u` is antitone. -/
theorem Fu_antitone {ι : Type} [Fintype ι] [DecidableEq ι] (ρ σ : Matrix ι ι ℂ)
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hsupp : SuppLE ρ σ) :
    AntitoneOn (fun u => Fu u ρ σ) (Set.Ioi 0) := by
  intro u hu u' hu' huu'
  simp only [Set.mem_Ioi] at hu hu'
  obtain ⟨hG, hsolP, -, hLF', -⟩ := part1 u' hu' ρ σ hρ hσ hsupp
  obtain ⟨-, hub⟩ := (part1 u hu ρ σ hρ hσ hsupp).1
  have h1 : Lvar u' ρ σ (fuSolution u' ρ σ) ≤ Lvar u ρ σ (fuSolution u' ρ σ) := by
    unfold Lvar
    have hnn : 0 ≤ (σ * (fuSolution u' ρ σ)ᴴ * fuSolution u' ρ σ).trace.re := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
      exact (Complex.nonneg_iff.mp
        (hσ.mul_mul_conjTranspose_same (fuSolution u' ρ σ)).trace_nonneg).1
    nlinarith
  have h2 : Lvar u ρ σ (fuSolution u' ρ σ) ≤ Fu u ρ σ := hub ⟨_, hsolP, rfl⟩
  show Fu u' ρ σ ≤ Fu u ρ σ
  rw [← hLF']
  exact h1.trans h2

/-- The permutation isometry of a reindexing. -/
noncomputable def permV {ι κ : Type} [DecidableEq ι] (e : κ ≃ ι) : Matrix κ ι ℂ :=
  Matrix.of fun x y => if e x = y then (1 : ℂ) else 0

theorem permV_iso {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : κ ≃ ι) : (permV e)ᴴ * permV e = 1 := by
  ext y y'
  simp only [permV, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (e.symm y)]
  · simp only [Equiv.apply_symm_apply, if_true, star_one, one_mul]
  · intro x _ hx
    have : e x ≠ y := fun h => hx (by rw [← h, Equiv.symm_apply_apply])
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem permV_conj {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : κ ≃ ι) (A : Matrix ι ι ℂ) : permV e * A * (permV e)ᴴ = A.submatrix e e := by
  ext x x'
  simp only [permV, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.submatrix_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, apply_ite star, star_one, star_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']

theorem Fu_submatrix {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : κ ≃ ι) (u : ℝ) (hu : 0 < u) (A B : Matrix ι ι ℂ) (hA : A.PosSemidef)
    (hB : B.PosSemidef) : Fu u (A.submatrix e e) (B.submatrix e e) = Fu u A B := by
  rw [← permV_conj, ← permV_conj]
  exact Fu_conj (permV e) (permV_iso e) u hu A B hA hB

theorem suppLE_submatrix {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : κ ≃ ι) (A B : Matrix ι ι ℂ) (h : SuppLE A B) :
    SuppLE (A.submatrix e e) (B.submatrix e e) := by
  rw [← permV_conj, ← permV_conj]
  intro y hy
  obtain ⟨x, rfl⟩ := hy
  obtain ⟨w, hw⟩ := h (LinearMap.mem_range_self (Matrix.toLin' A) ((permV e)ᴴ *ᵥ x))
  refine ⟨permV e *ᵥ w, ?_⟩
  simp only [Matrix.toLin'_apply] at hw ⊢
  calc (permV e * B * (permV e)ᴴ) *ᵥ (permV e *ᵥ w)
      = permV e *ᵥ (B *ᵥ (((permV e)ᴴ * permV e) *ᵥ w)) := by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = permV e *ᵥ (B *ᵥ w) := by rw [permV_iso, Matrix.one_mulVec]
    _ = permV e *ᵥ (A *ᵥ ((permV e)ᴴ *ᵥ x)) := by rw [hw]
    _ = (permV e * A * (permV e)ᴴ) *ᵥ x := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Part 2 of Lemma 3.3: the potential decreases under `Tr_C`. -/
theorem part2_33 (T K C' : Type) [Fintype T] [DecidableEq T] [Fintype K] [DecidableEq K]
    [Fintype C'] [DecidableEq C'] (α : Matrix T T ℂ) (hα : IsPosDefDensity α)
    (ω : Matrix (T × (K × C')) (T × (K × C')) ℂ) (hω : IsDensity ω) :
    infoPotential α (traceC ω) ≤ infoPotential α ω := by
  set e : (T × K) × C' ≃ T × (K × C') := Equiv.prodAssoc T K C' with he
  set ρ' := ω.submatrix e e with hρ'
  set σ' := (α ⊗ₖ ptraceL ω).submatrix e e with hσ'
  have hσ0 : (α ⊗ₖ ptraceL ω).PosSemidef :=
    Matrix.PosSemidef.kronecker hα.1.posSemidef (ptraceL_posSemidef ω hω.1)
  have hρ'psd : ρ'.PosSemidef := hω.1.submatrix e
  have hσ'psd : σ'.PosSemidef := hσ0.submatrix e
  have hsupp0 : SuppLE ω (α ⊗ₖ ptraceL ω) := suppLE_kron T (K × C') α hα ω hω.1
  have hsupp' : SuppLE ρ' σ' := suppLE_submatrix e _ _ hsupp0
  have hR1 : ptraceR ρ' = traceC ω := by
    ext ⟨t, k⟩ ⟨t', k'⟩
    simp [ptraceR, traceC, hρ', he]
  have hR2 : ptraceR σ' = α ⊗ₖ ptraceL (traceC ω) := by
    ext ⟨t, k⟩ ⟨t', k'⟩
    simp only [ptraceR, hσ', he, Matrix.submatrix_apply, Equiv.prodAssoc_apply,
      Matrix.kronecker_apply, ptraceL, traceC, Finset.mul_sum]
    rw [Finset.sum_comm]
  have htC : (traceC ω).PosSemidef := by rw [← hR1]; exact ptraceR_posSemidef ρ' hρ'psd
  have hsuppC : SuppLE (traceC ω) (α ⊗ₖ ptraceL (traceC ω)) := suppLE_kron T K α hα _ htC
  have hσC : (α ⊗ₖ ptraceL (traceC ω)).PosSemidef :=
    Matrix.PosSemidef.kronecker hα.1.posSemidef (ptraceL_posSemidef _ htC)
  have hsub : Set.uIcc (1 : ℝ) 2 ⊆ Set.Ioi 0 := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hx
    exact lt_of_lt_of_le (by norm_num) hx.1
  have hint1 : IntervalIntegrable (fun u => Fu u (traceC ω) (α ⊗ₖ ptraceL (traceC ω)))
      MeasureTheory.volume 1 2 :=
    ((Fu_antitone _ _ htC hσC hsuppC).mono hsub).intervalIntegrable
  have hint2 : IntervalIntegrable (fun u => Fu u ω (α ⊗ₖ ptraceL ω)) MeasureTheory.volume 1 2 :=
    ((Fu_antitone _ _ hω.1 hσ0 hsupp0).mono hsub).intervalIntegrable
  unfold infoPotential
  apply intervalIntegral.integral_mono_on (by norm_num) hint1 hint2
  intro u hu
  have hu0 : 0 < u := lt_of_lt_of_le (by norm_num) hu.1
  obtain ⟨h2, h1⟩ := part1_33 u hu0 ρ' σ' hρ'psd hσ'psd hsupp'
  have key : Fu u (ptraceR ρ') (ptraceR σ') ≤ Fu u ρ' σ' := by linarith
  have hF : Fu u ρ' σ' = Fu u ω (α ⊗ₖ ptraceL ω) := by
    rw [hρ', hσ']
    exact Fu_submatrix e u hu0 ω _ hω.1 hσ0
  rw [hR1, hR2, hF] at key
  exact key

end InfoPotentialQIC.Aux33

namespace InfoPotentialQIC.Aux63

open InfoPotentialQIC

variable {X Y O : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- The pure protocol run on an input-embedded vector is the input-embedded safe run. -/
theorem toPure_run (x : X) (y : Y) : ∀ {A B : Reg} (s : Steps X Y O A B) (A' B' : Reg)
    (eA : A' ≃ X × A) (eB : B' ≃ Y × B) (ψ : A × B → ℂ),
    ∃ (eA' : (s.toPure A' B' eA eB).finA ≃ X × s.finA)
      (eB' : (s.toPure A' B' eA eB).finB ≃ Y × s.finB),
      (∀ p, (s.toPure A' B' eA eB).run () ()
          (fun r => if (eA r.1).1 = x ∧ (eB r.2).1 = y then ψ ((eA r.1).2, (eB r.2).2) else 0) p =
        if (eA' p.1).1 = x ∧ (eB' p.2).1 = y then s.run x y ψ ((eA' p.1).2, (eB' p.2).2) else 0) ∧
      (∀ o b1 b2, (s.toPure A' B' eA eB).finalMeas () o b1 b2 =
        if (eB' b1).1 = (eB' b2).1 then s.finalMeas (eB' b1).1 o (eB' b1).2 (eB' b2).2 else 0)
  | _, _, .done E, A', B', eA, eB, ψ => ⟨eA, eB, fun p => rfl, fun o b1 b2 => rfl⟩
  | _, _, .alice W q U rest, A', B', eA, eB, ψ => by
      obtain ⟨eA', eB', h1, h2⟩ := toPure_run x y rest (Reg.of (X × W)) (Reg.of (B' × Fin (2 ^ q)))
        (Equiv.refl _) ((Equiv.prodCongr eB (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))
        (fun p => ∑ a, U x (p.1, p.2.2) a * ψ (a, p.2.1))
      refine ⟨eA', eB', fun p => ?_, h2⟩
      refine Eq.trans ?_ (h1 p)
      simp only [Steps.toPure, Steps.run]
      congr 1
      funext r
      simp only [Equiv.refl_apply, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
        Equiv.prodAssoc_apply]
      rw [← Equiv.sum_comp eA.symm]
      simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
      by_cases hx : r.1.1 = x <;> by_cases hy : (eB r.2.1).1 = y
      · simp [hx, hy]
      · simp [hy]
      · simp only [hx, hy, and_true, if_false]
        apply Finset.sum_eq_zero
        intro x' _
        apply Finset.sum_eq_zero
        intro a _
        by_cases h : r.1.1 = x'
        · subst h; simp [hx]
        · simp [h]
      · simp only [hx, hy, and_false, if_false]
        apply Finset.sum_eq_zero
        intro x' _
        apply Finset.sum_eq_zero
        intro a _
        simp [hy]
  | _, _, .bob W q U rest, A', B', eA, eB, ψ => by
      obtain ⟨eA', eB', h1, h2⟩ := toPure_run x y rest (Reg.of (A' × Fin (2 ^ q))) (Reg.of (Y × W))
        ((Equiv.prodCongr eA (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)) (Equiv.refl _)
        (fun p => ∑ b, U y (p.2, p.1.2) b * ψ (p.1.1, b))
      refine ⟨eA', eB', fun p => ?_, h2⟩
      refine Eq.trans ?_ (h1 p)
      simp only [Steps.toPure, Steps.run]
      congr 1
      funext r
      simp only [Equiv.refl_apply, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
        Equiv.prodAssoc_apply]
      rw [← Equiv.sum_comp eB.symm]
      simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
      by_cases hx : (eA r.1.1).1 = x <;> by_cases hy : r.2.1 = y
      · simp [hx, hy]
      · simp only [hx, hy, and_false, if_false]
        apply Finset.sum_eq_zero
        intro y' _
        apply Finset.sum_eq_zero
        intro b _
        by_cases h : r.2.1 = y'
        · subst h; simp [hy]
        · simp [h]
      · simp [hx]
      · simp [hx]

theorem finalMeas_valid [Fintype O] : ∀ {A B : Reg} (s : Steps X Y O A B), s.IsValid →
    ∀ y, (∀ o, (s.finalMeas y o).PosSemidef) ∧ ∑ o, s.finalMeas y o = 1
  | _, _, .done E, h => h
  | _, _, .alice _ _ _ rest, h => finalMeas_valid rest h.2
  | _, _, .bob _ _ _ rest, h => finalMeas_valid rest h.2

/-- An isometry preserves the squared norm, written with sums. -/
theorem isometry_normSq {A K : Type} [Fintype A] [DecidableEq A] [Fintype K] (U : Matrix K A ℂ)
    (hU : Uᴴ * U = 1) (v : A → ℂ) : ∑ k, ‖∑ a, U k a * v a‖ ^ 2 = ∑ a, ‖v a‖ ^ 2 := by
  have h1 : star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU,
      Matrix.one_mulVec]
  have h2 : ∀ w : K → ℂ, ((star w ⬝ᵥ w : ℂ)).re = ∑ k, ‖w k‖ ^ 2 := by
    intro w
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have h3 : ∀ w : A → ℂ, ((star w ⬝ᵥ w : ℂ)).re = ∑ a, ‖w a‖ ^ 2 := by
    intro w
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [← h3 v, ← h1, h2]
  rfl

theorem run_norm [Fintype O] (x : X) (y : Y) : ∀ {A B : Reg} (s : Steps X Y O A B), s.IsValid →
    ∀ ψ : A × B → ℂ, ∑ p, ‖s.run x y ψ p‖ ^ 2 = ∑ p, ‖ψ p‖ ^ 2
  | _, _, .done E, _, ψ => rfl
  | _, _, .alice W q U rest, h, ψ => by
      have hU := h.1 x
      refine (run_norm x y rest h.2 _).trans ?_
      calc ∑ p : W × (_ × Fin (2 ^ q)), ‖∑ a, U x (p.1, p.2.2) a * ψ (a, p.2.1)‖ ^ 2
          = ∑ b, ∑ k : W × Fin (2 ^ q), ‖∑ a, U x k a * ψ (a, b)‖ ^ 2 := by
            simp only [Fintype.sum_prod_type]
            rw [Finset.sum_comm]
        _ = ∑ b, ∑ a, ‖ψ (a, b)‖ ^ 2 := by
            apply Finset.sum_congr rfl
            intro b _
            exact isometry_normSq (U x) hU (fun a => ψ (a, b))
        _ = ∑ p, ‖ψ p‖ ^ 2 := by
            rw [Fintype.sum_prod_type, Finset.sum_comm]
  | _, _, .bob W q U rest, h, ψ => by
      have hU := h.1 y
      refine (run_norm x y rest h.2 _).trans ?_
      calc ∑ p : (_ × Fin (2 ^ q)) × W, ‖∑ b, U y (p.2, p.1.2) b * ψ (p.1.1, b)‖ ^ 2
          = ∑ a, ∑ k : W × Fin (2 ^ q), ‖∑ b, U y k b * ψ (a, b)‖ ^ 2 := by
            simp only [Fintype.sum_prod_type]
            apply Finset.sum_congr rfl
            intro a _
            rw [Finset.sum_comm]
        _ = ∑ a, ∑ b, ‖ψ (a, b)‖ ^ 2 := by
            apply Finset.sum_congr rfl
            intro a _
            exact isometry_normSq (U y) hU (fun b => ψ (a, b))
        _ = ∑ p, ‖ψ p‖ ^ 2 := by
            rw [Fintype.sum_prod_type]

theorem reindex_sum {A' B' A B : Type} [Fintype A'] [Fintype B'] [Fintype A] [Fintype B]
    (eA : A' ≃ X × A) (eB : B' ≃ Y × B) (x : X) (y : Y) (ψ : A × B → ℂ) (E : Y → Matrix B B ℂ) :
    (∑ p : A' × B', ∑ b2 : B',
      conj (if (eA p.1).1 = x ∧ (eB p.2).1 = y then ψ ((eA p.1).2, (eB p.2).2) else 0) *
        (if (eB p.2).1 = (eB b2).1 then E (eB p.2).1 (eB p.2).2 (eB b2).2 else 0) *
        (if (eA p.1).1 = x ∧ (eB b2).1 = y then ψ ((eA p.1).2, (eB b2).2) else 0)) =
    ∑ p : A × B, ∑ b' : B, conj (ψ p) * E y p.2 b' * ψ (p.1, b') := by
  rw [Fintype.sum_prod_type]
  rw [Fintype.sum_equiv eA _ (fun q : X × A => ∑ b1 : B', ∑ b2 : B',
      conj (if q.1 = x ∧ (eB b1).1 = y then ψ (q.2, (eB b1).2) else 0) *
        (if (eB b1).1 = (eB b2).1 then E (eB b1).1 (eB b1).2 (eB b2).2 else 0) *
        (if q.1 = x ∧ (eB b2).1 = y then ψ (q.2, (eB b2).2) else 0)) (fun a' => rfl)]
  have inner : ∀ q : X × A, (∑ b1 : B', ∑ b2 : B',
      conj (if q.1 = x ∧ (eB b1).1 = y then ψ (q.2, (eB b1).2) else 0) *
        (if (eB b1).1 = (eB b2).1 then E (eB b1).1 (eB b1).2 (eB b2).2 else 0) *
        (if q.1 = x ∧ (eB b2).1 = y then ψ (q.2, (eB b2).2) else 0)) =
      ∑ r1 : Y × B, ∑ r2 : Y × B,
        conj (if q.1 = x ∧ r1.1 = y then ψ (q.2, r1.2) else 0) *
          (if r1.1 = r2.1 then E r1.1 r1.2 r2.2 else 0) *
          (if q.1 = x ∧ r2.1 = y then ψ (q.2, r2.2) else 0) := by
    intro q
    rw [Fintype.sum_equiv eB _ (fun r1 : Y × B => ∑ b2 : B',
        conj (if q.1 = x ∧ r1.1 = y then ψ (q.2, r1.2) else 0) *
          (if r1.1 = (eB b2).1 then E r1.1 r1.2 (eB b2).2 else 0) *
          (if q.1 = x ∧ (eB b2).1 = y then ψ (q.2, (eB b2).2) else 0)) (fun b1 => rfl)]
    apply Finset.sum_congr rfl
    intro r1 _
    exact Fintype.sum_equiv eB _ _ (fun b2 => rfl)
  simp only [inner]
  rw [Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single x]
  · rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    rw [Fintype.sum_prod_type, Fintype.sum_eq_single y]
    · apply Finset.sum_congr rfl
      intro b _
      rw [Fintype.sum_prod_type, Fintype.sum_eq_single y]
      · simp
      · intro y2 hy2
        simp [hy2]
    · intro y1 hy1
      simp [hy1]
  · intro x1 hx1
    simp [hx1]

/-- `Pr[P(x,y) = o] = Re ⟨ψ_xy, (I ⊗ E_{y,o}) ψ_xy⟩` for the safe workspace state. -/
theorem outputProb_eq [Fintype O] (P : SafeProtocol X Y O) (x : X) (y : Y) (o : O) :
    P.toPure.outputProb x y o =
      (∑ p : P.steps.finA × P.steps.finB, ∑ b' : P.steps.finB,
        conj (P.finalState x y p) * P.steps.finalMeas y o p.2 b' *
          P.finalState x y (p.1, b')).re := by
  obtain ⟨eA', eB', h1, h2⟩ := toPure_run x y P.steps (Reg.of (X × P.A0)) (Reg.of (Y × P.B0))
    (Equiv.refl _) (Equiv.refl _) P.θ
  unfold PureProtocol.outputProb
  congr 1
  have hfv : ∀ p, P.toPure.finalVec x y p = if (eA' p.1).1 = x ∧ (eB' p.2).1 = y then
      P.finalState x y ((eA' p.1).2, (eB' p.2).2) else 0 := fun p => h1 p
  have hM : ∀ b1 b2, P.toPure.steps.finalMeas () o b1 b2 =
      if (eB' b1).1 = (eB' b2).1 then P.steps.finalMeas (eB' b1).1 o (eB' b1).2 (eB' b2).2
      else 0 := fun b1 b2 => h2 o b1 b2
  simp only [hfv, hM]
  exact reindex_sum eA' eB' x y (P.finalState x y) (fun y' => P.steps.finalMeas y' o)

/-- The pre-inner product induced by a positive semidefinite matrix. -/
noncomputable def psdCore {n : Type} [Fintype n] (M : Matrix n n ℂ) (hM : M.PosSemidef) :
    PreInnerProductSpace.Core ℂ (n → ℂ) where
  inner x y := (M *ᵥ y) ⬝ᵥ star x
  conj_inner_symm x y := by
    rw [dotProduct_comm, star_dotProduct, starRingEnd_apply, star_star,
      star_mulVec, dotProduct_comm (M *ᵥ y), dotProduct_mulVec, hM.isHermitian.eq]
  re_inner_nonneg x := dotProduct_comm _ (star x) ▸ hM.re_dotProduct_nonneg x
  add_left := by simp only [star_add, dotProduct_add, forall_const]
  smul_left _ _ _ := by rw [← smul_eq_mul, ← dotProduct_smul, starRingEnd_apply, ← star_smul]

/-- Cauchy–Schwarz for a positive semidefinite matrix. -/
theorem cs_psd {n : Type} [Fintype n] (M : Matrix n n ℂ) (hM : M.PosSemidef) (v w : n → ℂ) :
    ‖star v ⬝ᵥ (M *ᵥ w)‖ ^ 2 ≤ (star v ⬝ᵥ (M *ᵥ v)).re * (star w ⬝ᵥ (M *ᵥ w)).re := by
  have h := @InnerProductSpace.Core.inner_mul_inner_self_le ℂ (n → ℂ) _ _ _ (psdCore M hM) v w
  have hsym := (psdCore M hM).conj_inner_symm w v
  change ‖(M *ᵥ w) ⬝ᵥ star v‖ * ‖(M *ᵥ v) ⬝ᵥ star w‖ ≤
    RCLike.re ((M *ᵥ v) ⬝ᵥ star v) * RCLike.re ((M *ᵥ w) ⬝ᵥ star w) at h
  change (starRingEnd ℂ) ((M *ᵥ w) ⬝ᵥ star v) = (M *ᵥ v) ⬝ᵥ star w at hsym
  rw [← hsym, Complex.norm_conj, dotProduct_comm (M *ᵥ w), dotProduct_comm (M *ᵥ v),
    dotProduct_comm (M *ᵥ w)] at h
  rw [sq]
  exact h

theorem braket_eq_dot {n : Type} [Fintype n] (v w : n → ℂ) : braket v w = star v ⬝ᵥ w := by
  simp [braket, dotProduct]

theorem vnorm_eq {n : Type} [Fintype n] (v : n → ℂ) :
    vnorm v = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ n)‖ := by
  rw [EuclideanSpace.norm_eq]
  rfl

theorem braket_eq_inner {n : Type} [Fintype n] (v w : n → ℂ) :
    braket v w = inner ℂ (WithLp.toLp 2 v : EuclideanSpace ℂ n) (WithLp.toLp 2 w) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, braket_eq_dot, dotProduct_comm]

theorem re_dot_self {n : Type} [Fintype n] (v : n → ℂ) :
    (star v ⬝ᵥ v).re = ∑ i, ‖v i‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

theorem applyLocal_eq {A B : Type} [Fintype A] [Fintype B] (UA : Matrix A A ℂ)
    (UB : Matrix B B ℂ) (ψ : A × B → ℂ) : applyLocal UA UB ψ = (UA ⊗ₖ UB) *ᵥ ψ := by
  ext ⟨a, b⟩
  simp only [applyLocal, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply]

theorem bob_form_eq {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] (F : Matrix B B ℂ)
    (ψ φ : A × B → ℂ) :
    (∑ p : A × B, ∑ b' : B, conj (ψ p) * F p.2 b' * φ (p.1, b')) =
      star ψ ⬝ᵥ (((1 : Matrix A A ℂ) ⊗ₖ F) *ᵥ φ) := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.one_apply, Pi.star_apply, Complex.star_def, ite_mul, one_mul, zero_mul,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b' _
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

/-- The numerical core: `√(a(1-b)) + √((1-a)b) ≤ 2√(ε(1-ε))` for `a, b ∈ [0, ε]`, `ε < 1/2`. -/
theorem num_ineq (a b ε : ℝ) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (ha : a ≤ ε) (hb : b ≤ ε)
    (hε : ε < 1 / 2) :
    Real.sqrt (a * (1 - b)) + Real.sqrt ((1 - a) * b) ≤ 2 * Real.sqrt (ε * (1 - ε)) := by
  have h1b : 0 ≤ 1 - b := by linarith
  have h1a : 0 ≤ 1 - a := by linarith
  rw [Real.sqrt_mul ha0, Real.sqrt_mul h1a]
  set p := Real.sqrt a
  set q := Real.sqrt b
  set p' := Real.sqrt (1 - a)
  set q' := Real.sqrt (1 - b)
  have hp : p ^ 2 = a := Real.sq_sqrt ha0
  have hq : q ^ 2 = b := Real.sq_sqrt hb0
  have hp' : p' ^ 2 = 1 - a := Real.sq_sqrt h1a
  have hq' : q' ^ 2 = 1 - b := Real.sq_sqrt h1b
  have hpos : 0 ≤ p * q' + p' * q := by positivity
  have hsq : (p * q' + p' * q) ^ 2 ≤ 4 * (ε * (1 - ε)) := by
    nlinarith [sq_nonneg (p * p' - q * q'), mul_nonneg (by linarith : (0:ℝ) ≤ 2 * ε - (a + b))
      (by linarith : (0:ℝ) ≤ 2 - 2 * ε - (a + b))]
  have h4 : 2 * Real.sqrt (ε * (1 - ε)) = Real.sqrt (4 * (ε * (1 - ε))) := by
    rw [Real.sqrt_mul (show (0:ℝ) ≤ 4 by norm_num) (ε * (1 - ε)), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [h4]
  exact Real.le_sqrt_of_sq_le hsq

/-- The two-outcome distinguishing bound. -/
theorem main_est {n : Type} [Fintype n] [DecidableEq n] (Pt Pf : Matrix n n ℂ)
    (hPt : Pt.PosSemidef) (hPf : Pf.PosSemidef) (hsum : Pt + Pf = 1) (ψ φ : n → ℂ)
    (hψ : (star ψ ⬝ᵥ ψ).re = 1) (hφ : (star φ ⬝ᵥ φ).re = 1) (ε : ℝ) (hε : ε < 1 / 2)
    (ha : (star ψ ⬝ᵥ (Pt *ᵥ ψ)).re ≤ ε) (hb : (star φ ⬝ᵥ (Pf *ᵥ φ)).re ≤ ε) :
    ‖star ψ ⬝ᵥ φ‖ ≤ 2 * Real.sqrt (ε * (1 - ε)) := by
  set a := (star ψ ⬝ᵥ (Pt *ᵥ ψ)).re with ha_def
  set b := (star φ ⬝ᵥ (Pf *ᵥ φ)).re with hb_def
  have ha0 : 0 ≤ a := hPt.re_dotProduct_nonneg ψ
  have hb0 : 0 ≤ b := hPf.re_dotProduct_nonneg φ
  have hsplit : ∀ v w : n → ℂ, star v ⬝ᵥ w = star v ⬝ᵥ (Pt *ᵥ w) + star v ⬝ᵥ (Pf *ᵥ w) := by
    intro v w
    rw [← dotProduct_add, ← Matrix.add_mulVec, hsum, Matrix.one_mulVec]
  have hψf : (star ψ ⬝ᵥ (Pf *ᵥ ψ)).re = 1 - a := by
    have := congrArg Complex.re (hsplit ψ ψ)
    rw [Complex.add_re] at this
    linarith
  have hφt : (star φ ⬝ᵥ (Pt *ᵥ φ)).re = 1 - b := by
    have := congrArg Complex.re (hsplit φ φ)
    rw [Complex.add_re] at this
    linarith
  have h1 := cs_psd Pt hPt ψ φ
  have h2 := cs_psd Pf hPf ψ φ
  rw [hφt] at h1
  rw [hψf] at h2
  have e1 : ‖star ψ ⬝ᵥ (Pt *ᵥ φ)‖ ≤ Real.sqrt (a * (1 - b)) := Real.le_sqrt_of_sq_le h1
  have e2 : ‖star ψ ⬝ᵥ (Pf *ᵥ φ)‖ ≤ Real.sqrt ((1 - a) * b) := Real.le_sqrt_of_sq_le h2
  calc ‖star ψ ⬝ᵥ φ‖ = ‖star ψ ⬝ᵥ (Pt *ᵥ φ) + star ψ ⬝ᵥ (Pf *ᵥ φ)‖ := by rw [← hsplit]
    _ ≤ ‖star ψ ⬝ᵥ (Pt *ᵥ φ)‖ + ‖star ψ ⬝ᵥ (Pf *ᵥ φ)‖ := norm_add_le _ _
    _ ≤ Real.sqrt (a * (1 - b)) + Real.sqrt ((1 - a) * b) := add_le_add e1 e2
    _ ≤ 2 * Real.sqrt (ε * (1 - ε)) := num_ineq a b ε ha0 hb0 ha hb hε

theorem dot_unitary {n : Type} [Fintype n] [DecidableEq n] (K : Matrix n n ℂ) (hK : Kᴴ * K = 1)
    (v w : n → ℂ) : star (K *ᵥ v) ⬝ᵥ (K *ᵥ w) = star v ⬝ᵥ w := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hK, Matrix.one_mulVec]

theorem dot_conj {n : Type} [Fintype n] (K M : Matrix n n ℂ) (v w : n → ℂ) :
    star (K *ᵥ v) ⬝ᵥ (M *ᵥ w) = star v ⬝ᵥ ((Kᴴ * M) *ᵥ w) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

end InfoPotentialQIC.Aux63

namespace InfoPotentialQIC.Aux64

open InfoPotentialQIC

/-- The selection (partial permutation) matrix of a map. -/
def selM {I J : Type} [DecidableEq J] (f : I → J) : Matrix J I ℂ :=
  fun j i => if j = f i then 1 else 0

theorem selM_iso {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (f : I → J) (hf : Function.Injective f) : (selM f)ᴴ * selM f = 1 := by
  ext i i'
  simp only [selM, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
    apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (f i)]
  · simp [hf.eq_iff]
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem selM_compress {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (f : I → J) (ρ : Matrix J J ℂ) : (selM f)ᴴ * ρ * selM f = ρ.submatrix f f := by
  ext i i'
  simp only [selM, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
    apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem selM_expand {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (f : I → J) (hf : Function.Injective f) (ρ : Matrix J J ℂ)
    (hρ : ∀ j j', ρ j j' ≠ 0 → (∃ i, f i = j) ∧ (∃ i', f i' = j')) :
    selM f * ρ.submatrix f f * (selM f)ᴴ = ρ := by
  ext j j'
  simp only [selM, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
    apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  by_cases h : ρ j j' = 0
  · rw [h]
    apply Finset.sum_eq_zero
    intro i' _
    split_ifs with h1
    · apply Finset.sum_eq_zero
      intro i _
      split_ifs with h2
      · subst h1; subst h2; exact h
      · rfl
    · rfl
  · obtain ⟨⟨i, rfl⟩, ⟨i', rfl⟩⟩ := hρ j j' h
    rw [Finset.sum_eq_single i']
    · rw [if_pos rfl, Finset.sum_eq_single i]
      · rw [if_pos rfl]
      · intro k _ hk; rw [if_neg (fun h' => hk (hf h').symm)]
      · intro hh; exact absurd (Finset.mem_univ _) hh
    · intro k _ hk
      rw [if_neg (fun h' => hk (hf h').symm)]
    · intro hh; exact absurd (Finset.mem_univ _) hh

theorem kron_selM {T K K' : Type} [Fintype T] [DecidableEq T] [DecidableEq K']
    (f : K → K') : ((1 : Matrix T T ℂ) ⊗ₖ selM f) = selM (fun i : T × K => (i.1, f i.2)) := by
  ext ⟨t, k'⟩ ⟨t', k⟩
  simp only [Matrix.kronecker_apply, Matrix.one_apply, selM, Prod.mk.injEq]
  by_cases h1 : t = t' <;> by_cases h2 : k' = f k <;> simp [h1, h2]

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- The embedding `T ⊗ Q ⊗ B → T ⊗ R_Y ⊗ Y ⊗ B`, `|t, q, b⟩ ↦ |t, q, q, b⟩`. -/
def emb {B : Type} : X × (Y × B) → X × (Y × (Y × B)) := fun i => (i.1, (i.2.1, (i.2.1, i.2.2)))

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
theorem emb_inj {B : Type} : Function.Injective (emb (X := X) (Y := Y) (B := B)) := by
  rintro ⟨t, q, b⟩ ⟨t', q', b'⟩ h
  simp only [emb, Prod.mk.injEq] at h
  obtain ⟨h1, h2, -, h4⟩ := h
  subst h1; subst h2; subst h4; rfl

/-- `cohTK` vanishes off the diagonal of `R_Y Y`. -/
theorem cohTK_supp {A B : Reg} (μ : X × Y → ℝ) (F : X → Y → A × B → ℂ)
    (j j' : X × (Y × (Y × B))) (h : Steps.cohTK μ F j j' ≠ 0) :
    (∃ i, emb i = j) ∧ (∃ i', emb i' = j') := by
  have h1 : j.2.2.1 = j.2.1 := by
    by_contra hne
    apply h
    simp only [Steps.cohTK, reduce]
    apply Finset.sum_eq_zero
    intro k _
    simp [hne]
  have h2 : j'.2.2.1 = j'.2.1 := by
    by_contra hne
    apply h
    simp only [Steps.cohTK, reduce]
    apply Finset.sum_eq_zero
    intro k _
    simp [hne]
  obtain ⟨t, r, y, b⟩ := j
  obtain ⟨t', r', y', b'⟩ := j'
  simp only at h1 h2
  subst h1; subst h2
  exact ⟨⟨(t, (y, b)), rfl⟩, ⟨(t', (y', b')), rfl⟩⟩

theorem reduce_psd {I J : Type} [Fintype I] [Fintype J] (ψ : I × J → ℂ) :
    (reduce ψ).PosSemidef := by
  have e : reduce ψ = ∑ j : J, Matrix.vecMulVec (fun i => ψ (i, j)) (star (fun i => ψ (i, j))) := by
    ext i i'
    simp [reduce, Matrix.sum_apply, Matrix.vecMulVec_apply]
  rw [e]
  exact Matrix.posSemidef_sum _ (fun j _ => Matrix.posSemidef_vecMulVec_self_star _)

theorem trace_reduce {I J : Type} [Fintype I] [Fintype J] (ψ : I × J → ℂ) :
    (reduce ψ).trace = ∑ p, ((‖ψ p‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, reduce, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Complex.mul_conj']
  push_cast
  ring

theorem cohTK_density {A B : Reg} (μ : X × Y → ℝ) (hμ : IsDist μ) (F : X → Y → A × B → ℂ)
    (hF : ∀ x y, ∑ p, ‖F x y p‖ ^ 2 = 1) : IsDensity (Steps.cohTK μ F) := by
  refine ⟨reduce_psd _, ?_⟩
  unfold Steps.cohTK
  rw [trace_reduce]
  have e : ∀ p : (X × (Y × (Y × B))) × (X × A),
      ‖(if p.2.1 = p.1.1 ∧ p.1.2.2.1 = p.1.2.1 then
        (Real.sqrt (μ (p.1.1, p.1.2.1)) : ℂ) * F p.1.1 p.1.2.1 (p.2.2, p.1.2.2.2) else 0)‖ ^ 2 =
      if p.2.1 = p.1.1 ∧ p.1.2.2.1 = p.1.2.1 then
        μ (p.1.1, p.1.2.1) * ‖F p.1.1 p.1.2.1 (p.2.2, p.1.2.2.2)‖ ^ 2 else 0 := by
    intro p
    split_ifs
    · rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (hμ.1 _)]
    · simp
  simp only [e]
  have e2 : (∑ p : (X × (Y × (Y × B))) × (X × A),
      ((if p.2.1 = p.1.1 ∧ p.1.2.2.1 = p.1.2.1 then
        μ (p.1.1, p.1.2.1) * ‖F p.1.1 p.1.2.1 (p.2.2, p.1.2.2.2)‖ ^ 2 else 0 : ℝ) : ℂ)) =
      ((∑ xy : X × Y, μ xy * ∑ q : A × B, ‖F xy.1 xy.2 q‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    simp only [Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.sum_eq_single r]
    · calc _ = ∑ b : B, ∑ a : A, ((μ (t, r) * ‖F t r (a, b)‖ ^ 2 : ℝ) : ℂ) := by
              apply Finset.sum_congr rfl
              intro b _
              rw [Finset.sum_eq_single t]
              · simp
              · intro x' _ hx'
                apply Finset.sum_eq_zero
                intro a _
                simp [hx']
              · intro hh; exact absurd (Finset.mem_univ _) hh
        _ = _ := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro a _
              apply Finset.sum_congr rfl
              intro b _
              push_cast
              ring
    · intro y _ hy
      apply Finset.sum_eq_zero
      intro b _
      apply Finset.sum_eq_zero
      intro x' _
      apply Finset.sum_eq_zero
      intro a _
      simp [hy]
    · intro hh; exact absurd (Finset.mem_univ _) hh
  rw [e2]
  simp only [hF, mul_one]
  exact_mod_cast hμ.2

theorem submatrix_density {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (f : I → J) (hf : Function.Injective f) (ρ : Matrix J J ℂ) (hρ : IsDensity ρ)
    (hsupp : ∀ j j', ρ j j' ≠ 0 → (∃ i, f i = j) ∧ (∃ i', f i' = j')) :
    IsDensity (ρ.submatrix f f) := by
  refine ⟨hρ.1.submatrix f, ?_⟩
  have h := selM_expand f hf ρ hsupp
  have htr := congrArg Matrix.trace h
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, selM_iso f hf, Matrix.one_mul, hρ.2] at htr
  exact htr

theorem traceC_eq_sum {T K C : Type} [Fintype T] [DecidableEq T] [Fintype K] [DecidableEq K]
    [Fintype C] [DecidableEq C] (ω : Matrix (T × (K × C)) (T × (K × C)) ℂ) :
    traceC ω = ∑ c : C, ω.submatrix (fun i : T × K => (i.1, (i.2, c)))
      (fun i : T × K => (i.1, (i.2, c))) := by
  ext i i'
  simp [traceC, Matrix.sum_apply]

theorem traceC_density {T K C : Type} [Fintype T] [DecidableEq T] [Fintype K] [DecidableEq K]
    [Fintype C] [DecidableEq C] (ω : Matrix (T × (K × C)) (T × (K × C)) ℂ) (hω : IsDensity ω) :
    IsDensity (traceC ω) := by
  refine ⟨?_, ?_⟩
  · rw [traceC_eq_sum]
    exact Matrix.posSemidef_sum _ (fun c _ => hω.1.submatrix _)
  · rw [← hω.2]
    simp only [Matrix.trace, Matrix.diag, traceC, Fintype.sum_prod_type]

theorem kron_conj_apply {T K K' : Type} [Fintype T] [DecidableEq T] [Fintype K] [Fintype K']
    (W : Matrix K' K ℂ) (κ : Matrix (T × K) (T × K) ℂ) (t t' : T) (r r' : K') :
    (((1 : Matrix T T ℂ) ⊗ₖ W) * κ * ((1 : Matrix T T ℂ) ⊗ₖ W)ᴴ) (t, r) (t', r') =
      ∑ k, ∑ k', W r k * κ (t, k) (t', k') * conj (W r' k') := by
  have h1 : ∀ (s : T) (k : K), ((1 : Matrix T T ℂ) ⊗ₖ W) (t, r) (s, k) =
      if t = s then W r k else 0 := by
    intro s k
    simp [Matrix.kronecker_apply, Matrix.one_apply]
  have h2 : ∀ (s : T) (k : K), ((1 : Matrix T T ℂ) ⊗ₖ W)ᴴ (s, k) (t', r') =
      if t' = s then conj (W r' k) else 0 := by
    intro s k
    simp only [Matrix.conjTranspose_apply, Matrix.kronecker_apply, Matrix.one_apply]
    split_ifs <;> simp [Complex.star_def]
  have h3 : ∀ (s' : T) (k' : K), (((1 : Matrix T T ℂ) ⊗ₖ W) * κ) (t, r) (s', k') =
      ∑ k, W r k * κ (t, k) (s', k') := by
    intro s' k'
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_eq_single t]
    · simp [h1]
    · intro s hs
      simp [h1, Ne.symm hs]
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_eq_single t']
  · simp only [h2, h3, if_true, Finset.sum_mul]
    rw [Finset.sum_comm]
  · intro s hs
    simp [h2, Ne.symm hs]

/-- The closed form of the compressed initial state. -/
theorem init_compress {A B : Reg} (μ : X × Y → ℝ) (θ : A × B → ℂ) (t t' : X) (q q' : Y)
    (b b' : B) :
    (Steps.cohTK (A := A) μ (fun _ _ => θ)) (t, (q, (q, b))) (t', (q', (q', b'))) =
      if t = t' then (Real.sqrt (μ (t, q)) : ℂ) * Real.sqrt (μ (t, q')) *
        ∑ a, θ (a, b) * conj (θ (a, b')) else 0 := by
  simp only [Steps.cohTK, reduce, Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single t]
  · by_cases h : t = t'
    · subst h
      simp only [and_self, if_true, map_mul, Complex.conj_ofReal, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
    · simp [h]
  · intro x hx
    simp [hx]

section Helpers63

variable {X Y O : Type}

theorem isometry_normSq {A K : Type} [Fintype A] [DecidableEq A] [Fintype K] (U : Matrix K A ℂ)
    (hU : Uᴴ * U = 1) (v : A → ℂ) : ∑ k, ‖∑ a, U k a * v a‖ ^ 2 = ∑ a, ‖v a‖ ^ 2 := by
  have h1 : star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU,
      Matrix.one_mulVec]
  have h2 : ∀ w : K → ℂ, ((star w ⬝ᵥ w : ℂ)).re = ∑ k, ‖w k‖ ^ 2 := by
    intro w
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have h3 : ∀ w : A → ℂ, ((star w ⬝ᵥ w : ℂ)).re = ∑ a, ‖w a‖ ^ 2 := by
    intro w
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [← h3 v, ← h1, h2]
  rfl

theorem run_norm [Fintype O] (x : X) (y : Y) : ∀ {A B : Reg} (s : Steps X Y O A B), s.IsValid →
    ∀ ψ : A × B → ℂ, ∑ p, ‖s.run x y ψ p‖ ^ 2 = ∑ p, ‖ψ p‖ ^ 2
  | _, _, .done E, _, ψ => rfl
  | _, _, .alice W q U rest, h, ψ => by
      have hU := h.1 x
      refine (run_norm x y rest h.2 _).trans ?_
      calc ∑ p : W × (_ × Fin (2 ^ q)), ‖∑ a, U x (p.1, p.2.2) a * ψ (a, p.2.1)‖ ^ 2
          = ∑ b, ∑ k : W × Fin (2 ^ q), ‖∑ a, U x k a * ψ (a, b)‖ ^ 2 := by
            simp only [Fintype.sum_prod_type]
            rw [Finset.sum_comm]
        _ = ∑ b, ∑ a, ‖ψ (a, b)‖ ^ 2 := by
            apply Finset.sum_congr rfl
            intro b _
            exact isometry_normSq (U x) hU (fun a => ψ (a, b))
        _ = ∑ p, ‖ψ p‖ ^ 2 := by
            rw [Fintype.sum_prod_type, Finset.sum_comm]
  | _, _, .bob W q U rest, h, ψ => by
      have hU := h.1 y
      refine (run_norm x y rest h.2 _).trans ?_
      calc ∑ p : (_ × Fin (2 ^ q)) × W, ‖∑ b, U y (p.2, p.1.2) b * ψ (p.1.1, b)‖ ^ 2
          = ∑ a, ∑ k : W × Fin (2 ^ q), ‖∑ b, U y k b * ψ (a, b)‖ ^ 2 := by
            simp only [Fintype.sum_prod_type]
            apply Finset.sum_congr rfl
            intro a _
            rw [Finset.sum_comm]
        _ = ∑ a, ∑ b, ‖ψ (a, b)‖ ^ 2 := by
            apply Finset.sum_congr rfl
            intro a _
            exact isometry_normSq (U y) hU (fun b => ψ (a, b))
        _ = ∑ p, ‖ψ p‖ ^ 2 := by
            rw [Fintype.sum_prod_type]

theorem re_dot_self {n : Type} [Fintype n] (v : n → ℂ) :
    (star v ⬝ᵥ v).re = ∑ i, ‖v i‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

theorem applyLocal_eq {A B : Type} [Fintype A] [Fintype B] (UA : Matrix A A ℂ)
    (UB : Matrix B B ℂ) (ψ : A × B → ℂ) : applyLocal UA UB ψ = (UA ⊗ₖ UB) *ᵥ ψ := by
  ext ⟨a, b⟩
  simp only [applyLocal, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply]

theorem dot_unitary {n : Type} [Fintype n] [DecidableEq n] (K : Matrix n n ℂ) (hK : Kᴴ * K = 1)
    (v w : n → ℂ) : star (K *ᵥ v) ⬝ᵥ (K *ᵥ w) = star v ⬝ᵥ w := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hK, Matrix.one_mulVec]

end Helpers63

theorem mu0_isDist' : IsDist mu0 := by
  refine ⟨fun xy => ?_, ?_⟩
  · unfold mu0
    split_ifs <;> norm_num
  · simp [mu0, Fintype.sum_prod_type]
    norm_num

theorem muP_isDist (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) : IsDist (muP p) := by
  obtain ⟨h0, h1⟩ := hp
  refine ⟨fun xy => ?_, ?_⟩
  · unfold muP
    have := mu0_isDist'.1 xy
    have : 0 ≤ 1 - p := by linarith
    split_ifs <;> positivity
  · simp only [muP, Finset.sum_add_distrib, ← Finset.mul_sum, mu0_isDist'.2]
    simp [Fintype.sum_prod_type]

theorem alphaAND_isPosDefDensity' : IsPosDefDensity alphaAND := by
  refine ⟨?_, ?_⟩
  · unfold alphaAND
    apply Matrix.PosDef.diagonal
    intro b
    cases b <;> simp <;> norm_num
  · simp [alphaAND, Matrix.trace_diagonal]
    norm_num

end InfoPotentialQIC.Aux64

namespace InfoPotentialQIC.Aux43

open InfoPotentialQIC

theorem potentials_head {O : Type} [Fintype O] (α : Matrix Bool Bool ℂ) (μ : Bool × Bool → ℝ) :
    ∀ {A B : Reg} (st : Steps Bool Bool O A B) (F : Bool → Bool → A × B → ℂ),
      (st.potentials α μ F).getD 0 0 = infoPotential α (Steps.cohTK μ F)
  | _, _, .done _, _ => rfl
  | _, _, .alice _ _ _ _, _ => rfl
  | _, _, .bob _ _ _ _, _ => rfl

theorem braket_conj {ι : Type} [Fintype ι] (v w : ι → ℂ) : braket w v = conj (braket v w) := by
  simp only [braket, map_sum, map_mul, Complex.conj_conj]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem braket_self {ι : Type} [Fintype ι] (v : ι → ℂ) (hv : ∑ i, ‖v i‖ ^ 2 = 1) :
    braket v v = 1 := by
  have e : ∀ i, conj (v i) * v i = ((‖v i‖ ^ 2 : ℝ) : ℂ) := by
    intro i
    rw [mul_comm, Complex.mul_conj']
    push_cast
    ring
  simp only [braket, e]
  exact_mod_cast hv

theorem reduce_cohTK {A B : Reg} (μ : Bool × Bool → ℝ) (F : Bool → Bool → A × B → ℂ)
    (t t' q q' : Bool) :
    reduceToTQ (Steps.cohTK μ F) (t, q) (t', q') =
      if t = t' then (Real.sqrt (μ (t, q)) : ℂ) * Real.sqrt (μ (t, q')) * braket (F t q') (F t q)
      else 0 := by
  simp only [reduceToTQ, Steps.cohTK, reduce, Fintype.sum_prod_type]
  by_cases h : t = t'
  · subst h
    simp only [if_true, braket, Finset.mul_sum, Fintype.sum_prod_type]
    calc _ = ∑ b : B, ∑ a : A, (Real.sqrt (μ (t, q)) : ℂ) * F t q (a, b) *
          conj ((Real.sqrt (μ (t, q')) : ℂ) * F t q' (a, b)) := by
          apply Finset.sum_congr rfl
          intro b _
          rw [Fintype.sum_eq_single t]
          · simp
          · intro x hx
            apply Finset.sum_eq_zero
            intro a _
            simp [hx]
      _ = _ := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro b _
          simp only [map_mul, Complex.conj_ofReal]
          ring
  · simp only [h, if_false]
    apply Finset.sum_eq_zero
    intro b _
    apply Finset.sum_eq_zero
    intro x _
    apply Finset.sum_eq_zero
    intro a _
    by_cases hx : x = t
    · subst hx
      simp [h]
    · simp [hx]

end InfoPotentialQIC.Aux43

set_option maxHeartbeats 1000000 in
open InfoPotentialQIC in
theorem solution :
    ∃ c0 C3 C4 C5 p0 : ℝ, 0 < c0 ∧ 0 < C3 ∧ 0 < C4 ∧ 0 < C5 ∧ 0 < p0 ∧ p0 ≤ 1 / 2 ∧
      ∀ (r : ℕ) (ε : ℝ), ε ≤ 1 / 3 → ∀ P : SafeProtocol Bool Bool Bool, P.IsValid →
        P.numMessages ≤ r → P.ComputesWithin AND ε →
          P.QIC mu0 ≤ c0 * gammaErr ε ^ 2 →
          ∀ p ∈ Set.Icc (0 : ℝ) p0,
            C3 * gammaErr ε * Real.sqrt p - C4 * P.QIC mu0 - C5 * p ≤
              P.potentialAt alphaAND (muP p) P.numMessages - P.potentialAt alphaAND (muP p) 0 := by
  refine ⟨1 / 96, 1 / 4, 128, 442, 1 / 4, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_⟩
  intro r ε hε P hP _ hc hQ p hp
  obtain ⟨hp0, hp1⟩ := hp
  have hp1' : p ≤ 1 := by linarith
  have hα := Aux64.alphaAND_isPosDefDensity'
  -- `ε ≥ 0`
  have hε0 : 0 ≤ ε := by
    have h := hc false false
    unfold PureProtocol.errorProb at h
    refine le_trans ?_ h
    apply Finset.sum_nonneg
    intro o _
    rw [Aux63.outputProb_eq, Aux63.bob_form_eq]
    obtain ⟨hpsd, -⟩ := Aux63.finalMeas_valid P.steps hP.2 false
    exact (Matrix.PosSemidef.kronecker Matrix.PosSemidef.one (hpsd o)).re_dotProduct_nonneg _
  -- Lemmas 6.2, 6.3, 6.4
  obtain ⟨-, UA, UB, hUA, hUB, -, -, hηζ, -, -, -, -, hi3, hr3, hr3', -, hle3, hpot⟩ :=
    InfoPotentialQIC.lemma_6_2 P hP
  obtain ⟨hγ, -, -, -, -, h63c⟩ :=
    InfoPotentialQIC.lemma_6_3 ε hε0 (by linarith) P hP hc UA UB hUA hUB hηζ
  have hQ' : P.QIC mu0 ≤ gammaErr ε ^ 2 / 96 := by linarith
  obtain ⟨hωre1, hω1, -⟩ := h63c hQ'
  have h64 := InfoPotentialQIC.lemma_6_4 P hP UA UB hUA hUB p ⟨hp0, hp1'⟩
  rw [← hpot p ⟨hp0, hp1'⟩, show P.potentialAt alphaAND (muP p) 0 =
    infoPotential alphaAND (P.initTK p) from
      Aux43.potentials_head alphaAND (muP p) P.steps (fun _ _ => P.θ)]
  -- notation
  set z := Real.sqrt p with hz
  set s := (braket (P.corrected UA UB false true) (P.corrected UA UB false false)).re with hs
  set ω := braket (P.corrected UA UB true true) (P.corrected UA UB true false) with hω
  -- unit vectors
  have hunitC : ∀ x y, ∑ q, ‖P.corrected UA UB x y q‖ ^ 2 = 1 := by
    intro x y
    have hK : ((if x then UA else 1) ⊗ₖ (if y then UB else 1))ᴴ *
        ((if x then UA else 1) ⊗ₖ (if y then UB else 1)) = 1 := by
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
      have h1 : (if x then UA else 1)ᴴ * (if x then UA else 1) = 1 := by
        split_ifs
        · exact hUA.1
        · simp
      have h2 : (if y then UB else 1)ᴴ * (if y then UB else 1) = 1 := by
        split_ifs
        · exact hUB.1
        · simp
      rw [h1, h2, Matrix.one_kronecker_one]
    rw [← Aux63.re_dot_self, SafeProtocol.corrected, Aux63.applyLocal_eq, Aux63.dot_unitary _ hK,
      Aux63.re_dot_self]
    exact (Aux63.run_norm x y P.steps hP.2 P.θ).trans hP.1
  have hbs : ∀ x y, braket (P.corrected UA UB x y) (P.corrected UA UB x y) = 1 :=
    fun x y => Aux43.braket_self _ (hunitC x y)
  have hθs : braket P.θ P.θ = 1 := Aux43.braket_self _ hP.1
  have hsC : braket (P.corrected UA UB false true) (P.corrected UA UB false false) = (s : ℂ) :=
    Complex.ext (by simp [hs]) (by simp [hi3])
  have hsC' : braket (P.corrected UA UB false false) (P.corrected UA UB false true) = (s : ℂ) := by
    rw [Aux43.braket_conj, hsC, Complex.conj_ofReal]
  have hωC : braket (P.corrected UA UB true false) (P.corrected UA UB true true) = conj ω := by
    rw [Aux43.braket_conj]
  -- the parameters
  have hz2 : z ^ 2 = p := Real.sq_sqrt hp0
  have hz0 : 0 ≤ z := Real.sqrt_nonneg _
  have hzh : z ≤ 1 / 2 := by
    rw [hz, show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hp1
  have ha : aOf z = Real.sqrt ((1 - p) / 3) := by unfold aOf; rw [hz2]
  have hmu00 : muP p (false, false) = (1 - p) / 3 := by simp [muP, mu0]; ring
  have hmu01 : muP p (false, true) = (1 - p) / 3 := by simp [muP, mu0]; ring
  have hmu10 : muP p (true, false) = (1 - p) / 3 := by simp [muP, mu0]; ring
  have hmu11 : muP p (true, true) = p := by simp [muP, mu0]
  have hsa00 : Real.sqrt (muP p (false, false)) = aOf z := by rw [hmu00, ha]
  have hsa01 : Real.sqrt (muP p (false, true)) = aOf z := by rw [hmu01, ha]
  have hsa10 : Real.sqrt (muP p (true, false)) = aOf z := by rw [hmu10, ha]
  have hsz11 : Real.sqrt (muP p (true, true)) = z := by rw [hmu11]
  -- the reduced states are the 4×4 states of Section 6.2
  have hredf : reduceToTQ (P.finalTKCorrected UA UB p) = rhoHat s ω z := by
    ext ⟨t, q⟩ ⟨t', q'⟩
    rw [SafeProtocol.finalTKCorrected, Aux43.reduce_cohTK]
    cases t <;> cases t' <;> cases q <;> cases q' <;>
      simp only [rhoHat, hsa00, hsa01, hsa10, hsz11, hbs, hsC, hsC', hωC, ← hω, ne_eq,
        not_true_eq_false, not_false_eq_true, if_true, if_false, Bool.false_eq_true,
        reduceCtorEq, mul_one] <;> ring
  have hredi : reduceToTQ (P.initTK p) = rhoHat 1 1 z := by
    ext ⟨t, q⟩ ⟨t', q'⟩
    rw [SafeProtocol.initTK, Aux43.reduce_cohTK]
    cases t <;> cases t' <;> cases q <;> cases q' <;>
      simp only [rhoHat, hsa00, hsa01, hsa10, hsz11, hθs, ne_eq, not_true_eq_false,
        not_false_eq_true, if_true, if_false, Bool.false_eq_true, reduceCtorEq, mul_one,
        map_one, Complex.ofReal_one] <;> ring
  -- densities of the two reduced states
  have hμd : IsDist (muP p) := Aux64.muP_isDist p ⟨hp0, hp1'⟩
  have hred_density : ∀ {A B : Reg} (F : Bool → Bool → A × B → ℂ),
      (∀ x y, ∑ q, ‖F x y q‖ ^ 2 = 1) → IsDensity (reduceToTQ (Steps.cohTK (muP p) F)) := by
    intro A B F hF
    have hρ := Aux64.cohTK_density (muP p) hμd F hF
    have hσ := Aux64.submatrix_density Aux64.emb Aux64.emb_inj _ hρ (Aux64.cohTK_supp (muP p) F)
    exact Aux64.traceC_density _ hσ
  have hdf : IsDensity (rhoHat s ω z) := by
    rw [← hredf]
    exact hred_density (P.corrected UA UB) hunitC
  have hdi : IsDensity (rhoHat 1 1 z) := by
    rw [← hredi]
    exact hred_density (A := P.A0) (fun _ _ => P.θ) (fun _ _ => hP.1)
  -- integrability in `u`
  have hsub : Set.uIcc (1 : ℝ) 2 ⊆ Set.Ioi 0 := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hx
    exact lt_of_lt_of_le (by norm_num) hx.1
  have hint : ∀ ρ : Matrix (Bool × Bool) (Bool × Bool) ℂ, IsDensity ρ →
      IntervalIntegrable (fun u => Fu u ρ (alphaAND ⊗ₖ ptraceL ρ)) MeasureTheory.volume 1 2 := by
    intro ρ hρ
    have hsupp := Aux33.suppLE_kron Bool Bool alphaAND hα ρ hρ.1
    have hσ : (alphaAND ⊗ₖ ptraceL ρ).PosSemidef :=
      Matrix.PosSemidef.kronecker hα.1.posSemidef (Aux33.ptraceL_posSemidef ρ hρ.1)
    exact ((Aux33.Fu_antitone _ _ hρ.1 hσ hsupp).mono hsub).intervalIntegrable
  -- the parameters of Lemma 6.5
  have hsI : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hr3, hr3'⟩
  have hzI : z ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨hz0, hzh⟩
  have hωI : ‖ω‖ ≤ 1 := by linarith
  -- Lemma 6.5, integrated over `u ∈ [1, 2]`
  have hred : 1 / 2 * (1 - ω.re) * z - 128 / 3 * (1 - s) - 442 * z ^ 2 ≤
      infoPotential alphaAND (rhoHat s ω z) - infoPotential alphaAND (rhoHat 1 1 z) := by
    unfold infoPotential
    rw [← intervalIntegral.integral_sub (hint _ hdf) (hint _ hdi)]
    have hconst : (∫ _u in (1 : ℝ)..2, (1 / 2 * (1 - ω.re) * z - 128 / 3 * (1 - s) - 442 * z ^ 2)) =
        1 / 2 * (1 - ω.re) * z - 128 / 3 * (1 - s) - 442 * z ^ 2 := by
      rw [intervalIntegral.integral_const]
      norm_num
    rw [← hconst]
    apply intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      ((hint _ hdf).sub (hint _ hdi))
    intro u hu
    exact InfoPotentialQIC.lemma_6_5 u z s ω hu hzI hsI hωI
  -- combine
  rw [hredf, hredi] at h64
  have hωre : ω.re ≤ 1 - gammaErr ε / 2 := hωre1.trans hω1
  have h1s : 1 - s ≤ 3 * P.QIC mu0 := hle3
  have hfirst : 1 / 4 * gammaErr ε * Real.sqrt p ≤ 1 / 2 * (1 - ω.re) * z := by
    rw [← hz]
    nlinarith
  have hz2' : 442 * z ^ 2 = 442 * p := by rw [hz2]
  nlinarith
