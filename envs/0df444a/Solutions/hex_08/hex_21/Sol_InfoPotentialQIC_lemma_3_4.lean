-- Prove2me | solution 1 for InfoPotentialQIC.lemma_3_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:25:18.84876+00:00
-- url     : https://prove2.me/submissions/67724f72-98c2-41ef-a618-fa07502648cb

import Mathlib
import Definitions.hex_ff.hex_d9.Def_InfoPotentialQIC_Potential

open Matrix ComplexConjugate
open scoped ComplexOrder Kronecker

namespace InfoPotentialQIC.Aux34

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
      ∃ G : Matrix ι ι ℂ, suppProj σ = σ * G := by
  have hsa : IsSelfAdjoint σ := hσ
  refine ⟨?_, ?_, ?_⟩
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

/-- Uniqueness of the solution of eq. (1) on `supp σ`. -/
theorem fuSolution_unique {ι : Type} [Fintype ι] [DecidableEq ι] (u : ℝ) (hu : 0 < u)
    (ρ σ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (M₁ M₂ : Matrix ι ι ℂ)
    (h₁ : IsFuSolution u ρ σ M₁) (h₂ : IsFuSolution u ρ σ M₂) : M₁ = M₂ := by
  obtain ⟨hPh, hPP, G, hPG⟩ := suppProj_props σ hσ.1
  set P := suppProj σ with hP
  set N := M₁ - M₂ with hN
  have hNP : N = P * N * P := by
    rw [hN, Matrix.mul_sub, Matrix.sub_mul, ← h₁.1, ← h₂.1]
  have hE : P * (ρ * N + (u : ℂ) • (N * σ)) * P = 0 := by
    have e : P * (ρ * N + (u : ℂ) • (N * σ)) * P =
        P * (ρ * M₁ + (u : ℂ) • (M₁ * σ)) * P - P * (ρ * M₂ + (u : ℂ) • (M₂ * σ)) * P := by
      rw [hN]
      simp only [Matrix.mul_sub, Matrix.sub_mul, smul_sub, Matrix.mul_add, Matrix.add_mul]
      abel
    rw [e, h₁.2, h₂.2, sub_self]
  have hNH : Nᴴ = P * Nᴴ * P := by
    conv_lhs => rw [hNP]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPh, Matrix.mul_assoc]
  -- the trace identity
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
  -- hence `σ Nᴴ = 0`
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
  have hN0 : N = 0 := by
    rw [hNP, Matrix.mul_assoc, hPG, ← Matrix.mul_assoc N σ G, hNσ, Matrix.zero_mul,
      Matrix.mul_zero]
  exact sub_eq_zero.mp hN0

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

theorem kron_conj {T K K' : Type} [Fintype T] [DecidableEq T] [Fintype K] [DecidableEq K]
    [Fintype K'] [DecidableEq K'] (α : Matrix T T ℂ) (UK : Matrix K' K ℂ) (X : Matrix K K ℂ) :
    α ⊗ₖ (UK * X * UKᴴ) =
      ((1 : Matrix T T ℂ) ⊗ₖ UK) * (α ⊗ₖ X) * ((1 : Matrix T T ℂ) ⊗ₖ UK)ᴴ := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

theorem kron_isometry {T K K' : Type} [Fintype T] [DecidableEq T] [Fintype K] [DecidableEq K]
    [Fintype K'] [DecidableEq K'] (UK : Matrix K' K ℂ) (hU : UKᴴ * UK = 1) :
    ((1 : Matrix T T ℂ) ⊗ₖ UK)ᴴ * ((1 : Matrix T T ℂ) ⊗ₖ UK) = 1 := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, hU, Matrix.one_kronecker_one]

end InfoPotentialQIC.Aux34

open InfoPotentialQIC InfoPotentialQIC.Aux34 in
theorem solution {T K K' : Type} [Fintype T] [DecidableEq T] [Fintype K] [DecidableEq K]
    [Fintype K'] [DecidableEq K'] (α : Matrix T T ℂ) (hα : IsPosDefDensity α)
    (UK : Matrix K' K ℂ) (hU : IsIsometry UK) (ρ : Matrix (T × K) (T × K) ℂ) (hρ : IsDensity ρ) :
    infoPotential α (((1 : Matrix T T ℂ) ⊗ₖ UK) * ρ * ((1 : Matrix T T ℂ) ⊗ₖ UK)ᴴ) =
      infoPotential α ρ := by
  set W : Matrix (T × K') (T × K) ℂ := (1 : Matrix T T ℂ) ⊗ₖ UK with hW
  have hWiso : Wᴴ * W = 1 := kron_isometry UK hU
  have hσ : (α ⊗ₖ ptraceL ρ).PosSemidef :=
    Matrix.PosSemidef.kronecker hα.1.posSemidef (ptraceL_posSemidef ρ hρ.1)
  unfold infoPotential
  apply intervalIntegral.integral_congr
  intro u hu
  have hu1 : 1 ≤ u := by
    rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hu
    exact hu.1
  show Fu u (W * ρ * Wᴴ) (α ⊗ₖ ptraceL (W * ρ * Wᴴ)) = Fu u ρ (α ⊗ₖ ptraceL ρ)
  rw [hW, ptraceL_conj, kron_conj, ← hW]
  exact Fu_conj W hWiso u (by linarith) ρ (α ⊗ₖ ptraceL ρ) hρ.1 hσ
