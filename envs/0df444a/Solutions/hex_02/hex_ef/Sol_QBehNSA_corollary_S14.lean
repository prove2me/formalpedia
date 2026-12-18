-- Prove2me | solution 1 for QBehNSA.corollary_S14
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:07:53.545632+00:00
-- url     : https://prove2.me/submissions/b6f354bf-25af-4fac-80ea-85311ea6694a

import Mathlib
import Definitions.hex_38.hex_ef.Def_QBehNSA_Models
import Definitions.hex_28.hex_0b.Def_QBehNSA_Curve
import Definitions.hex_0c.hex_19.Def_QBehNSA_LocalSet
import Definitions.hex_02.hex_2c.Def_QBehNSA_Dimension
import Theorems.hex_86.hex_77.Thm_QBehNSA_proposition_S3

open Filter Topology

open QBehNSA
open scoped Matrix Kronecker ComplexOrder MatrixOrder

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-- The trace of an idempotent complex matrix is a natural number. -/
private lemma s14_trace_idem {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℂ) (hQ : Q * Q = Q) :
    ∃ n : ℕ, Q.trace = n := by
  have h : IsIdempotentElem (Matrix.toLin' Q) := by
    show Matrix.toLin' Q * Matrix.toLin' Q = Matrix.toLin' Q
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hQ]
  refine ⟨Module.finrank ℂ (LinearMap.range (Matrix.toLin' Q)), ?_⟩
  rw [← Matrix.trace_toLin'_eq]
  exact (LinearMap.IsIdempotentElem.isProj_range _ h).trace

/-- Support-projection argument: projections summing to `α` on the support of a nonzero
Hermitian matrix commuting with them force `α k ∈ ℕ` for some `1 ≤ k ≤ d`. -/
private lemma s14_LA {d : ℕ} (R : Matrix (Fin d) (Fin d) ℂ) (hR : R.IsHermitian) (hR0 : R ≠ 0)
    (E : Fin 4 → Matrix (Fin d) (Fin d) ℂ)
    (hcomm : ∀ i, E i * R = R * E i) (hidem : ∀ i, (E i * E i - E i) * R = 0)
    (α : ℝ) (hsum : (∑ i, E i - (α : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) * R = 0) :
    ∃ k n : ℕ, 1 ≤ k ∧ k ≤ d ∧ (α : ℂ) * k = n := by
  classical
  set U : Matrix (Fin d) (Fin d) ℂ := (hR.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) with hUdef
  set lam := hR.eigenvalues with hlam
  have hUU : star U * U = 1 := Unitary.star_mul_self_of_mem hR.eigenvectorUnitary.2
  have hUU' : U * star U = 1 := Unitary.mul_star_self_of_mem hR.eigenvectorUnitary.2
  have hUUa : ∀ M : Matrix (Fin d) (Fin d) ℂ, star U * (U * M) = M := fun M => by
    rw [← Matrix.mul_assoc, hUU, Matrix.one_mul]
  have hUUa' : ∀ M : Matrix (Fin d) (Fin d) ℂ, U * (star U * M) = M := fun M => by
    rw [← Matrix.mul_assoc, hUU', Matrix.one_mul]
  set D : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (fun k => ((lam k : ℝ) : ℂ)) with hD
  have hRdec : R = U * D * star U := by
    have h := hR.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  set c : Fin d → ℂ := fun k => if lam k = 0 then 0 else 1 with hc
  set P : Matrix (Fin d) (Fin d) ℂ := U * Matrix.diagonal c * star U with hP
  -- (1) `X R = 0 → X P = 0`
  have hX : ∀ X : Matrix (Fin d) (Fin d) ℂ, X * R = 0 → X * P = 0 := by
    intro X hXR
    have h1 : X * U * D = 0 := by
      have : X * R * U = 0 := by rw [hXR, Matrix.zero_mul]
      rw [hRdec] at this
      simp only [Matrix.mul_assoc, hUU, Matrix.mul_one] at this
      simp only [Matrix.mul_assoc]
      exact this
    have h2 : X * U * Matrix.diagonal c = 0 := by
      ext j k
      have := congrFun (congrFun h1 j) k
      rw [hD, Matrix.mul_diagonal] at this
      rw [Matrix.mul_diagonal, Matrix.zero_apply]
      simp only [hc]
      split_ifs with hk
      · simp
      · have hk' : ((lam k : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hk
        have := (mul_eq_zero.mp this).resolve_right hk'
        rw [this, zero_mul]
    calc X * P = X * U * Matrix.diagonal c * star U := by
          rw [hP]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h2, Matrix.zero_mul]
  -- (2) `X R = R X → X P = P X`
  have hC : ∀ X : Matrix (Fin d) (Fin d) ℂ, X * R = R * X → X * P = P * X := by
    intro X hXR
    set X' := star U * X * U with hX'
    have hXX : X = U * X' * star U := by
      rw [hX']
      simp only [Matrix.mul_assoc, hUU', Matrix.mul_one, hUUa']
    have h1 : X' * D = D * X' := by
      have e1 : star U * (X * R) * U = X' * D := by
        rw [hRdec, hX']
        simp only [Matrix.mul_assoc, hUU, Matrix.mul_one, hUUa]
      have e2 : star U * (R * X) * U = D * X' := by
        rw [hRdec, hX']
        simp only [Matrix.mul_assoc, hUU, Matrix.mul_one, hUUa]
      rw [← e1, ← e2, hXR]
    have h2 : X' * Matrix.diagonal c = Matrix.diagonal c * X' := by
      ext j k
      have h3 := congrFun (congrFun h1 j) k
      rw [hD, Matrix.mul_diagonal, Matrix.diagonal_mul] at h3
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, hc]
      by_cases hj : lam j = 0 <;> by_cases hk : lam k = 0
      · simp only [hj, hk, if_true]
        ring
      · have hk' : ((lam k : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hk
        rw [hj, Complex.ofReal_zero, zero_mul] at h3
        have h4 := (mul_eq_zero.mp h3).resolve_right hk'
        simp only [hj, hk, if_true, if_false, h4]
        ring
      · have hj' : ((lam j : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hj
        rw [hk, Complex.ofReal_zero, mul_zero] at h3
        have h4 := (mul_eq_zero.mp h3.symm).resolve_left hj'
        simp only [hj, hk, if_true, if_false, h4]
        ring
      · simp only [hj, hk, if_false]
        ring
    rw [hXX, hP]
    calc U * X' * star U * (U * Matrix.diagonal c * star U)
        = U * (X' * Matrix.diagonal c) * star U := by
          simp only [Matrix.mul_assoc, hUUa]
      _ = U * (Matrix.diagonal c * X') * star U := by rw [h2]
      _ = U * Matrix.diagonal c * star U * (U * X' * star U) := by
          simp only [Matrix.mul_assoc, hUUa]
  -- (3) `P` is idempotent
  have hPP : P * P = P := by
    rw [hP]
    calc U * Matrix.diagonal c * star U * (U * Matrix.diagonal c * star U)
        = U * (Matrix.diagonal c * Matrix.diagonal c) * star U := by
          simp only [Matrix.mul_assoc, hUUa]
      _ = U * Matrix.diagonal c * star U := by
          have hcc : (fun i => c i * c i) = c := by
            funext i
            rw [hc]
            dsimp only
            split_ifs <;> simp
          rw [Matrix.diagonal_mul_diagonal, hcc]
  -- (4) trace of `P`
  set k := (Finset.univ.filter (fun j => lam j ≠ 0)).card with hk
  have htrP : P.trace = (k : ℂ) := by
    rw [hP, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul, Matrix.trace_diagonal]
    simp only [hc]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hk1 : 1 ≤ k := by
    by_contra hk0
    push Not at hk0
    have hall : ∀ j, lam j = 0 := by
      intro j
      by_contra hj
      have : j ∈ Finset.univ.filter (fun j => lam j ≠ 0) := by simp [hj]
      have := Finset.card_pos.mpr ⟨j, this⟩
      omega
    apply hR0
    rw [hRdec, hD]
    have : Matrix.diagonal (fun k => ((lam k : ℝ) : ℂ)) = 0 := by
      ext j l
      simp [Matrix.diagonal_apply, hall]
    rw [this]
    simp
  have hkd : k ≤ d := by
    calc k ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_filter_le _ _
      _ = d := by simp
  -- (5) the projections `E i P`
  have hQ : ∀ i, (E i * P) * (E i * P) = E i * P := by
    intro i
    have h1 : (E i * E i - E i) * P = 0 := hX _ (hidem i)
    calc E i * P * (E i * P) = E i * (P * E i) * P := by simp only [Matrix.mul_assoc]
      _ = E i * (E i * P) * P := by rw [hC (E i) (hcomm i)]
      _ = E i * E i * (P * P) := by simp only [Matrix.mul_assoc]
      _ = E i * E i * P := by rw [hPP]
      _ = E i * P := by
          have := h1
          rw [Matrix.sub_mul] at this
          exact sub_eq_zero.mp this
  choose n hn using fun i => s14_trace_idem (E i * P) (hQ i)
  have hsumP : (∑ i, E i) * P = (α : ℂ) • P := by
    have := hX _ hsum
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul] at this
    exact sub_eq_zero.mp this
  refine ⟨k, ∑ i, n i, hk1, hkd, ?_⟩
  have htr := congrArg Matrix.trace hsumP
  rw [Finset.sum_mul, Matrix.trace_sum, Matrix.trace_smul, htrP, smul_eq_mul] at htr
  rw [← htr]
  simp only [hn]
  push_cast
  rfl


/-- `Tr(ρ C⋆C) = 0` with `ρ ≥ 0` forces `C ρ = 0`. -/
private lemma s14_Z {n : Type} [Fintype n] [DecidableEq n] (ρ C : Matrix n n ℂ)
    (hρ : ρ.PosSemidef) (h : (ρ * (Cᴴ * C)).trace = 0) : C * ρ = 0 := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.nonneg
  rw [Matrix.star_eq_conjTranspose] at h ⊢
  have h2 : ((B * Cᴴ)ᴴ * (B * Cᴴ)).trace = 0 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have e : C * Bᴴ * (B * Cᴴ) = C * (Bᴴ * B * Cᴴ) := by simp only [Matrix.mul_assoc]
    have e2 : Bᴴ * B * Cᴴ * C = Bᴴ * B * (Cᴴ * C) := by simp only [Matrix.mul_assoc]
    rw [e, Matrix.trace_mul_comm, e2]
    exact h
  have h3 : B * Cᴴ = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h2
  have h4 : C * Bᴴ = 0 := by
    have := congrArg Matrix.conjTranspose h3
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_zero] at this
  rw [← Matrix.mul_assoc, h4, Matrix.zero_mul]

/-- Partial trace over the second factor. -/
private def s14ptr {a b : Type} [Fintype b] (M : Matrix (a × b) (a × b) ℂ) : Matrix a a ℂ :=
  fun x y => ∑ z, M (x, z) (y, z)

private lemma s14ptr_left {a b : Type} [Fintype a] [Fintype b] [DecidableEq b]
    (X : Matrix a a ℂ) (M : Matrix (a × b) (a × b) ℂ) :
    s14ptr (Matrix.kroneckerMap (· * ·) X (1 : Matrix b b ℂ) * M) = X * s14ptr M := by
  ext x y
  simp only [s14ptr, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum]
  rw [Finset.sum_comm]

private lemma s14ptr_right {a b : Type} [Fintype a] [Fintype b] [DecidableEq b]
    (X : Matrix a a ℂ) (M : Matrix (a × b) (a × b) ℂ) :
    s14ptr (M * Matrix.kroneckerMap (· * ·) X (1 : Matrix b b ℂ)) = s14ptr M * X := by
  ext x y
  simp only [s14ptr, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_mul]
  rw [Finset.sum_comm]

private lemma s14ptr_comm {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    (Y : Matrix b b ℂ) (M : Matrix (a × b) (a × b) ℂ) :
    s14ptr (Matrix.kroneckerMap (· * ·) (1 : Matrix a a ℂ) Y * M) =
      s14ptr (M * Matrix.kroneckerMap (· * ·) (1 : Matrix a a ℂ) Y) := by
  ext x y
  simp only [s14ptr, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

private lemma s14ptr_trace {a b : Type} [Fintype a] [Fintype b] (M : Matrix (a × b) (a × b) ℂ) :
    (s14ptr M).trace = M.trace := by
  simp only [s14ptr, Matrix.trace, Matrix.diag, Fintype.sum_prod_type]

private lemma s14ptr_conj {a b : Type} [Fintype b] (M : Matrix (a × b) (a × b) ℂ) :
    (s14ptr M)ᴴ = s14ptr Mᴴ := by
  ext x y
  simp [s14ptr, Matrix.conjTranspose_apply]

private lemma s14_sub_kron {m n : Type} (A A' : Matrix m m ℂ) (C : Matrix n n ℂ) :
    Matrix.kroneckerMap (· * ·) (A - A') C =
      Matrix.kroneckerMap (· * ·) A C - Matrix.kroneckerMap (· * ·) A' C := by
  ext x y
  simp [Matrix.kroneckerMap_apply, sub_mul]

private lemma s14_add_kron {m n : Type} (A A' : Matrix m m ℂ) (C : Matrix n n ℂ) :
    Matrix.kroneckerMap (· * ·) (A + A') C =
      Matrix.kroneckerMap (· * ·) A C + Matrix.kroneckerMap (· * ·) A' C := by
  ext x y
  simp [Matrix.kroneckerMap_apply, add_mul]

private lemma s14_kron_add {m n : Type} (A : Matrix m m ℂ) (C C' : Matrix n n ℂ) :
    Matrix.kroneckerMap (· * ·) A (C + C') =
      Matrix.kroneckerMap (· * ·) A C + Matrix.kroneckerMap (· * ·) A C' := by
  ext x y
  simp [Matrix.kroneckerMap_apply, mul_add]

private lemma s14_sum_kron {m n ι : Type} [Fintype ι] (A : ι → Matrix m m ℂ) (C : Matrix n n ℂ) :
    Matrix.kroneckerMap (· * ·) (∑ i, A i) C = ∑ i, Matrix.kroneckerMap (· * ·) (A i) C := by
  ext x y
  simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

private lemma s14_smul_kron {m n : Type} (c : ℂ) (A : Matrix m m ℂ) (C : Matrix n n ℂ) :
    Matrix.kroneckerMap (· * ·) (c • A) C = c • Matrix.kroneckerMap (· * ·) A C := by
  ext x y
  simp [Matrix.kroneckerMap_apply, mul_assoc]

private lemma s14_mul_kron {m n : Type} [Fintype m] [Fintype n] (A A' : Matrix m m ℂ)
    (C C' : Matrix n n ℂ) :
    Matrix.kroneckerMap (· * ·) A C * Matrix.kroneckerMap (· * ·) A' C' =
      Matrix.kroneckerMap (· * ·) (A * A') (C * C') :=
  (Matrix.mul_kronecker_mul A A' C C').symm

/-- Core of the dimension bound: a synchronous realization with `F(p, α) = 0` yields
`α k ∈ ℕ` for some `1 ≤ k ≤ d_A`. -/
private lemma s14_core (p : Behavior (Fin 4) (Fin 4) 2 2) (dA dB : ℕ)
    (hreal : IsQRealization p dA dB) (hs : Synchronous p) (α : ℝ) (hF : Ffun p α = 0) :
    ∃ k n : ℕ, 1 ≤ k ∧ k ≤ dA ∧ (α : ℂ) * k = n := by
  obtain ⟨ρ, E, G, hρ, hE, hG, hv⟩ := hreal
  set T : Fin 4 → Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ :=
    fun i => Matrix.kroneckerMap (· * ·) (E i 1) (1 : Matrix (Fin dB) (Fin dB) ℂ) with hT
  set U : Fin 4 → Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ :=
    fun i => Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin dA) (Fin dA) ℂ) (G i 1) with hU
  have hE01 : ∀ i, E i 0 + E i 1 = 1 := fun i => by
    have h := (hE i).2; rwa [Fin.sum_univ_two] at h
  have hG01 : ∀ i, G i 0 + G i 1 = 1 := fun i => by
    have h := (hG i).2; rwa [Fin.sum_univ_two] at h
  -- synchronicity kills the off-diagonal outcomes
  have hkill : ∀ i (a b : Fin 2), p (a, b, i, i) = 0 →
      Matrix.kroneckerMap (· * ·) (E i a) (G i b) * ρ = 0 := by
    intro i a b hab
    have h0 : (ρ * Matrix.kroneckerMap (· * ·) (E i a) (G i b)).trace = 0 := by
      rw [← hv a b i i, hab]; simp
    obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
      (((hE i).1 a).kronecker ((hG i).1 b)).nonneg
    have hC' : Matrix.kroneckerMap (· * ·) (E i a) (G i b) = Cᴴ * C := by
      rw [← Matrix.star_eq_conjTranspose]; exact hC
    rw [hC'] at h0 ⊢
    rw [Matrix.mul_assoc, s14_Z ρ C hρ.1 h0, Matrix.mul_zero]
  have hTρ : ∀ i, T i * ρ = Matrix.kroneckerMap (· * ·) (E i 1) (G i 1) * ρ := by
    intro i
    simp only [hT]
    rw [← hG01 i, s14_kron_add, Matrix.add_mul, hkill i 1 0 (hs i).1, zero_add]
  have hUρ : ∀ i, U i * ρ = Matrix.kroneckerMap (· * ·) (E i 1) (G i 1) * ρ := by
    intro i
    simp only [hU]
    rw [← hE01 i, s14_add_kron, Matrix.add_mul, hkill i 0 1 (hs i).2, zero_add]
  have hTU : ∀ i, T i * ρ = U i * ρ := fun i => by rw [hTρ, hUρ]
  have hTUmul : ∀ i j, T i * U j = Matrix.kroneckerMap (· * ·) (E i 1) (G j 1) := by
    intro i j
    simp only [hT, hU]
    rw [s14_mul_kron, Matrix.mul_one, Matrix.one_mul]
  have hidemT : ∀ i, (T i * T i - T i) * ρ = 0 := by
    intro i
    have h : T i * T i * ρ = T i * ρ := by
      rw [Matrix.mul_assoc, hTU i, ← Matrix.mul_assoc, hTUmul, hUρ]
    rw [Matrix.sub_mul, h, sub_self]
  -- `F = Tr(ρ (S - α)²)`
  set S : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ := ∑ i, T i with hS
  have hp11 : ∀ i j, ((p (1, 1, i, j) : ℝ) : ℂ) = (ρ * (T i * T j)).trace := by
    intro i j
    rw [hv, ← hTUmul, Matrix.trace_mul_comm, Matrix.mul_assoc, ← hTU j, ← Matrix.mul_assoc,
      Matrix.trace_mul_comm]
  have hdiag : ∀ i, (ρ * (T i * T i)).trace = (ρ * T i).trace := by
    intro i
    have h := congrArg Matrix.trace (hidemT i)
    rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_zero, sub_eq_zero] at h
    rw [Matrix.trace_mul_comm, h, Matrix.trace_mul_comm]
  have hF' : (ρ * ((S - (α : ℂ) • 1) * (S - (α : ℂ) • 1))).trace = 0 := by
    have h1 : ((Ffun p α : ℝ) : ℂ) = 0 := by rw [hF]; simp
    rw [← h1, Ffun]
    push_cast
    simp only [hp11, hdiag]
    have e : (S - (α : ℂ) • 1) * (S - (α : ℂ) • 1) =
        S * S - (2 * (α : ℂ)) • S + ((α : ℂ) ^ 2) • (1 : Matrix _ _ ℂ) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, smul_smul]
      module
    rw [e, Matrix.mul_add, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.mul_one, hρ.2, hS,
      Finset.sum_mul_sum, Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_sum, Matrix.trace_sum]
    simp only [Matrix.mul_sum, Matrix.trace_sum, smul_eq_mul]
    rw [Finset.mul_sum]
    ring
  have hTh : ∀ i, (T i)ᴴ = T i := by
    intro i
    show (E i 1 ⊗ₖ (1 : Matrix (Fin dB) (Fin dB) ℂ))ᴴ = E i 1 ⊗ₖ (1 : Matrix (Fin dB) (Fin dB) ℂ)
    rw [Matrix.conjTranspose_kronecker, ((hE i).1 1).1.eq, Matrix.conjTranspose_one]
  have hUh : ∀ i, (U i)ᴴ = U i := by
    intro i
    show ((1 : Matrix (Fin dA) (Fin dA) ℂ) ⊗ₖ G i 1)ᴴ = (1 : Matrix (Fin dA) (Fin dA) ℂ) ⊗ₖ G i 1
    rw [Matrix.conjTranspose_kronecker, ((hG i).1 1).1.eq, Matrix.conjTranspose_one]
  have hherm : (S - (α : ℂ) • 1)ᴴ = S - (α : ℂ) • 1 := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hS,
      Matrix.conjTranspose_sum]
    simp only [hTh, Complex.star_def, Complex.conj_ofReal]
  have hSα : (S - (α : ℂ) • 1) * ρ = 0 := s14_Z ρ _ hρ.1 (by rw [hherm]; exact hF')
  set R := s14ptr ρ with hRdef
  have hρh : ρᴴ = ρ := hρ.1.1.eq
  have hRh : R.IsHermitian := by
    show Rᴴ = R
    rw [hRdef, s14ptr_conj, hρh]
  have hR0 : R ≠ 0 := by
    intro h0
    have h1 := s14ptr_trace ρ
    rw [← hRdef, h0, Matrix.trace_zero, hρ.2] at h1
    exact one_ne_zero h1.symm
  have hρT : ∀ i, ρ * T i = ρ * U i := by
    intro i
    have h := congrArg Matrix.conjTranspose (hTU i)
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hTh, hUh, hρh] at h
  have hcommR : ∀ i, E i 1 * R = R * E i 1 := by
    intro i
    rw [hRdef, ← s14ptr_left, ← s14ptr_right]
    show s14ptr (T i * ρ) = s14ptr (ρ * T i)
    rw [hTU i, hρT i]
    exact s14ptr_comm _ _
  have hidemR : ∀ i, (E i 1 * E i 1 - E i 1) * R = 0 := by
    intro i
    rw [hRdef, ← s14ptr_left, s14_sub_kron]
    have e : Matrix.kroneckerMap (· * ·) (E i 1 * E i 1) (1 : Matrix (Fin dB) (Fin dB) ℂ) =
        T i * T i := by
      simp only [hT]
      rw [s14_mul_kron, Matrix.mul_one]
    rw [e]
    show s14ptr ((T i * T i - T i) * ρ) = 0
    rw [hidemT i]
    ext x y
    simp [s14ptr]
  have hsumR : (∑ i, E i 1 - (α : ℂ) • (1 : Matrix (Fin dA) (Fin dA) ℂ)) * R = 0 := by
    rw [hRdef, ← s14ptr_left, s14_sub_kron, s14_sum_kron, s14_smul_kron]
    have e : Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin dA) (Fin dA) ℂ)
        (1 : Matrix (Fin dB) (Fin dB) ℂ) = 1 := Matrix.one_kronecker_one
    rw [e]
    show s14ptr ((S - (α : ℂ) • 1) * ρ) = 0
    rw [hSα]
    ext x y
    simp [s14ptr]
  exact s14_LA R hRh hR0 (fun i => E i 1) hcommR hidemR α hsumR


private lemma s14_Fnonneg (p : Behavior (Fin 4) (Fin 4) 2 2) (dA dB : ℕ)
    (hreal : IsQRealization p dA dB) (hs : Synchronous p) (α : ℝ) : 0 ≤ Ffun p α := by
  obtain ⟨ρ, E, G, hρ, hE, hG, hv⟩ := hreal
  set T : Fin 4 → Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ :=
    fun i => Matrix.kroneckerMap (· * ·) (E i 1) (1 : Matrix (Fin dB) (Fin dB) ℂ) with hT
  set U : Fin 4 → Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ :=
    fun i => Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin dA) (Fin dA) ℂ) (G i 1) with hU
  have hE01 : ∀ i, E i 0 + E i 1 = 1 := fun i => by
    have h := (hE i).2; rwa [Fin.sum_univ_two] at h
  have hG01 : ∀ i, G i 0 + G i 1 = 1 := fun i => by
    have h := (hG i).2; rwa [Fin.sum_univ_two] at h
  -- synchronicity kills the off-diagonal outcomes
  have hkill : ∀ i (a b : Fin 2), p (a, b, i, i) = 0 →
      Matrix.kroneckerMap (· * ·) (E i a) (G i b) * ρ = 0 := by
    intro i a b hab
    have h0 : (ρ * Matrix.kroneckerMap (· * ·) (E i a) (G i b)).trace = 0 := by
      rw [← hv a b i i, hab]; simp
    obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
      (((hE i).1 a).kronecker ((hG i).1 b)).nonneg
    have hC' : Matrix.kroneckerMap (· * ·) (E i a) (G i b) = Cᴴ * C := by
      rw [← Matrix.star_eq_conjTranspose]; exact hC
    rw [hC'] at h0 ⊢
    rw [Matrix.mul_assoc, s14_Z ρ C hρ.1 h0, Matrix.mul_zero]
  have hTρ : ∀ i, T i * ρ = Matrix.kroneckerMap (· * ·) (E i 1) (G i 1) * ρ := by
    intro i
    simp only [hT]
    rw [← hG01 i, s14_kron_add, Matrix.add_mul, hkill i 1 0 (hs i).1, zero_add]
  have hUρ : ∀ i, U i * ρ = Matrix.kroneckerMap (· * ·) (E i 1) (G i 1) * ρ := by
    intro i
    simp only [hU]
    rw [← hE01 i, s14_add_kron, Matrix.add_mul, hkill i 0 1 (hs i).2, zero_add]
  have hTU : ∀ i, T i * ρ = U i * ρ := fun i => by rw [hTρ, hUρ]
  have hTUmul : ∀ i j, T i * U j = Matrix.kroneckerMap (· * ·) (E i 1) (G j 1) := by
    intro i j
    simp only [hT, hU]
    rw [s14_mul_kron, Matrix.mul_one, Matrix.one_mul]
  have hidemT : ∀ i, (T i * T i - T i) * ρ = 0 := by
    intro i
    have h : T i * T i * ρ = T i * ρ := by
      rw [Matrix.mul_assoc, hTU i, ← Matrix.mul_assoc, hTUmul, hUρ]
    rw [Matrix.sub_mul, h, sub_self]
  -- `F = Tr(ρ (S - α)²)`
  set S : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ := ∑ i, T i with hS
  have hp11 : ∀ i j, ((p (1, 1, i, j) : ℝ) : ℂ) = (ρ * (T i * T j)).trace := by
    intro i j
    rw [hv, ← hTUmul, Matrix.trace_mul_comm, Matrix.mul_assoc, ← hTU j, ← Matrix.mul_assoc,
      Matrix.trace_mul_comm]
  have hdiag : ∀ i, (ρ * (T i * T i)).trace = (ρ * T i).trace := by
    intro i
    have h := congrArg Matrix.trace (hidemT i)
    rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_zero, sub_eq_zero] at h
    rw [Matrix.trace_mul_comm, h, Matrix.trace_mul_comm]
  have hFeq : ((Ffun p α : ℝ) : ℂ) = (ρ * ((S - (α : ℂ) • 1) * (S - (α : ℂ) • 1))).trace := by
    rw [Ffun]
    push_cast
    simp only [hp11, hdiag]
    have e : (S - (α : ℂ) • 1) * (S - (α : ℂ) • 1) =
        S * S - (2 * (α : ℂ)) • S + ((α : ℂ) ^ 2) • (1 : Matrix _ _ ℂ) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, smul_smul]
      module
    rw [e, Matrix.mul_add, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.mul_one, hρ.2, hS,
      Finset.sum_mul_sum, Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_sum, Matrix.trace_sum]
    simp only [Matrix.mul_sum, Matrix.trace_sum, smul_eq_mul]
    rw [Finset.mul_sum]
    ring
  have hTh : ∀ i, (T i)ᴴ = T i := by
    intro i
    show (E i 1 ⊗ₖ (1 : Matrix (Fin dB) (Fin dB) ℂ))ᴴ = E i 1 ⊗ₖ (1 : Matrix (Fin dB) (Fin dB) ℂ)
    rw [Matrix.conjTranspose_kronecker, ((hE i).1 1).1.eq, Matrix.conjTranspose_one]
  have hherm : (S - (α : ℂ) • 1)ᴴ = S - (α : ℂ) • 1 := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hS,
      Matrix.conjTranspose_sum]
    simp only [hTh, Complex.star_def, Complex.conj_ofReal]
  have hnn : 0 ≤ (ρ * ((S - (α : ℂ) • 1) * (S - (α : ℂ) • 1))).trace := by
    obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.1.nonneg
    set C := S - (α : ℂ) • 1 with hCdef
    have e : (ρ * (C * C)).trace = ((B * C)ᴴ * (B * C)).trace := by
      rw [hB, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, hherm]
      have e1 : C * Bᴴ * (B * C) = C * (Bᴴ * B * C) := by simp only [Matrix.mul_assoc]
      have e2 : Bᴴ * B * (C * C) = Bᴴ * B * C * C := by simp only [Matrix.mul_assoc]
      rw [e1, Matrix.trace_mul_comm C, e2]
    rw [e]
    exact (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg
  rw [← hFeq] at hnn
  exact Complex.zero_le_real.mp hnn

/-- Realizable behaviors take values in `[0, 1]`. -/
private lemma s14_bounds (p : Behavior (Fin 4) (Fin 4) 2 2) (dA dB : ℕ)
    (hreal : IsQRealization p dA dB) (x : Fin 2 × Fin 2 × Fin 4 × Fin 4) : 0 ≤ p x ∧ p x ≤ 1 := by
  obtain ⟨ρ, E, G, hρ, hE, hG, hv⟩ := hreal
  have hnn : ∀ a b i j, 0 ≤ p (a, b, i, j) := by
    intro a b i j
    obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.1.nonneg
    obtain ⟨D, hD⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
      (((hE i).1 a).kronecker ((hG j).1 b)).nonneg
    have h1 := hv a b i j
    have hK : Matrix.kroneckerMap (· * ·) (E i a) (G j b) = Dᴴ * D := by
      rw [← Matrix.star_eq_conjTranspose]; exact hD
    rw [hK, hB, Matrix.star_eq_conjTranspose] at h1
    have e : (Bᴴ * B * (Dᴴ * D)).trace = ((B * Dᴴ)ᴴ * (B * Dᴴ)).trace := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      have e1 : D * Bᴴ * (B * Dᴴ) = D * (Bᴴ * B * Dᴴ) := by simp only [Matrix.mul_assoc]
      have e2 : Bᴴ * B * (Dᴴ * D) = Bᴴ * B * Dᴴ * D := by simp only [Matrix.mul_assoc]
      rw [e1, Matrix.trace_mul_comm D, e2]
    rw [e] at h1
    have h2 := (Matrix.posSemidef_conjTranspose_mul_self (B * Dᴴ)).trace_nonneg
    rw [← h1] at h2
    exact Complex.zero_le_real.mp h2
  have hsum : ∀ i j, p (0, 0, i, j) + p (0, 1, i, j) + p (1, 0, i, j) + p (1, 1, i, j) = 1 := by
    intro i j
    have hEs := (hE i).2
    have hGs := (hG j).2
    rw [Fin.sum_univ_two] at hEs hGs
    have : ((p (0, 0, i, j) + p (0, 1, i, j) + p (1, 0, i, j) + p (1, 1, i, j) : ℝ) : ℂ) = 1 := by
      push_cast
      rw [hv, hv, hv, hv, ← Matrix.trace_add, ← Matrix.trace_add, ← Matrix.trace_add,
        ← Matrix.mul_add, ← Matrix.mul_add, ← Matrix.mul_add]
      have e : Matrix.kroneckerMap (· * ·) (E i 0) (G j 0) + Matrix.kroneckerMap (· * ·) (E i 0) (G j 1)
          + Matrix.kroneckerMap (· * ·) (E i 1) (G j 0) + Matrix.kroneckerMap (· * ·) (E i 1) (G j 1)
          = Matrix.kroneckerMap (· * ·) (E i 0 + E i 1) (G j 0 + G j 1) := by
        rw [s14_add_kron, s14_kron_add, s14_kron_add]
        abel
      rw [e, hEs, hGs]
      have e2 : Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin dA) (Fin dA) ℂ)
          (1 : Matrix (Fin dB) (Fin dB) ℂ) = 1 := Matrix.one_kronecker_one
      rw [e2, Matrix.mul_one, hρ.2]
    exact_mod_cast this
  obtain ⟨a, b, i, j⟩ := x
  refine ⟨hnn a b i j, ?_⟩
  have h := hsum i j
  have h00 := hnn 0 0 i j
  have h01 := hnn 0 1 i j
  have h10 := hnn 1 0 i j
  have h11 := hnn 1 1 i j
  fin_cases a <;> fin_cases b <;> simp <;> linarith

/-- From `α_m k ∈ ℕ` with `k ≥ 1` to `q_m ≤ k`. -/
private lemma s14_nt (m : ℕ) (hm : 3 ≤ m) (k n : ℕ) (hk : 1 ≤ k)
    (h : ((2 - 2 / (m : ℝ) : ℝ) : ℂ) * k = n) : m / Nat.gcd m 2 ≤ k := by
  have hmR : (0 : ℝ) < m := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hR : (2 - 2 / (m : ℝ)) * k = n := by exact_mod_cast h
  have hZ : (2 * k : ℤ) = m * (2 * k - n) := by
    have h2 : (2 * k : ℝ) = m * (2 * k - n) := by
      rw [← hR]
      field_simp
      ring
    exact_mod_cast h2
  have hdvd : m ∣ 2 * k := by
    have : (m : ℤ) ∣ (2 * k : ℤ) := ⟨_, hZ⟩
    exact_mod_cast this
  rcases Nat.even_or_odd m with ⟨m', hm'⟩ | ⟨m', hm'⟩
  · have hg : Nat.gcd m 2 = 2 := by
      rw [hm']
      have : m' + m' = 2 * m' := by ring
      rw [this, Nat.gcd_comm]
      exact Nat.gcd_eq_left (dvd_mul_right 2 m')
    rw [hg]
    have hq : m / 2 = m' := by omega
    rw [hq]
    have : m' ∣ k := by
      rw [hm', show m' + m' = 2 * m' from by ring] at hdvd
      exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) hdvd
    exact Nat.le_of_dvd (by omega) this
  · have hg : Nat.gcd m 2 = 1 := by
      rw [hm']
      simp [Nat.gcd_comm, Nat.add_mod]
    rw [hg, Nat.div_one]
    have hcop : Nat.Coprime m 2 := hg
    have : m ∣ k := hcop.dvd_of_dvd_mul_left hdvd
    exact Nat.le_of_dvd (by omega) this

private lemma s14_trace_submatrix {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (M : Matrix β β ℂ) : (M.submatrix e e).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact Equiv.sum_comp e (fun i => M i i)

/-- Swapping the two parties of a realization. -/
private lemma s14_swap (p : Behavior (Fin 4) (Fin 4) 2 2) (dA dB : ℕ)
    (h : IsQRealization p dA dB) :
    IsQRealization (fun x => p (x.2.1, x.1, x.2.2.2, x.2.2.1)) dB dA := by
  obtain ⟨ρ, E, G, hρ, hE, hG, hv⟩ := h
  set e := Equiv.prodComm (Fin dB) (Fin dA)
  refine ⟨ρ.submatrix e e, G, E, ⟨hρ.1.submatrix _, ?_⟩, hG, hE, ?_⟩
  · rw [s14_trace_submatrix, hρ.2]
  · intro a b i j
    show ((p (b, a, j, i) : ℝ) : ℂ) =
      (ρ.submatrix e e * Matrix.kroneckerMap (· * ·) (G i a) (E j b)).trace
    rw [hv b a j i]
    have hk : Matrix.kroneckerMap (· * ·) (G i a) (E j b) =
        (Matrix.kroneckerMap (· * ·) (E j b) (G i a)).submatrix e e := by
      ext ⟨x, y⟩ ⟨x', y'⟩
      simp [e, Matrix.kroneckerMap_apply, mul_comm]
    rw [hk, Matrix.submatrix_mul_equiv, s14_trace_submatrix]

private lemma s14_curve_swap (α : ℝ) :
    (fun x : Fin 2 × Fin 2 × Fin 4 × Fin 4 => curve α (x.2.1, x.1, x.2.2.2, x.2.2.1)) = curve α := by
  funext ⟨a, b, i, j⟩
  fin_cases a <;> fin_cases b <;> simp [curve, eq_comm]


private lemma s14_curve_sync (α : ℝ) : Synchronous (curve α) := fun i => by simp [curve]

private lemma s14_curve_F (α : ℝ) : Ffun (curve α) α = 0 := by
  simp [Ffun, curve, Fin.sum_univ_four]
  ring

/-- Lower bound for finite-dimensional realizations of `p_{α_m}`. -/
private lemma s14_lowerQ (m : ℕ) (hm : 3 ≤ m) (dA dB : ℕ)
    (h : IsQRealization (curve (2 - 2 / (m : ℝ))) dA dB) :
    m / Nat.gcd m 2 ≤ dA ∧ m / Nat.gcd m 2 ≤ dB := by
  constructor
  · obtain ⟨k, n, hk1, hkd, hkn⟩ := s14_core _ dA dB h (s14_curve_sync _) _ (s14_curve_F _)
    exact (s14_nt m hm k n hk1 hkn).trans hkd
  · have h' := s14_swap _ dA dB h
    rw [s14_curve_swap] at h'
    obtain ⟨k, n, hk1, hkd, hkn⟩ := s14_core _ dB dA h' (s14_curve_sync _) _ (s14_curve_F _)
    exact (s14_nt m hm k n hk1 hkn).trans hkd

/-- From a shared-randomness realization, extract a single synchronous realization with
`F = 0`. -/
private lemma s14_SR_pick (α : ℝ) (dA dB : ℕ) (h : IsQRealizationSR (curve α) dA dB) :
    ∃ r : Behavior (Fin 4) (Fin 4) 2 2, IsQRealization r dA dB ∧ Synchronous r ∧
      Ffun r α = 0 := by
  obtain ⟨Ω, hΩ, μ, hμ, r, hmeas, hreal, hint⟩ := h
  have hb : ∀ ω x, 0 ≤ r ω x ∧ r ω x ≤ 1 := fun ω x => s14_bounds (r ω) dA dB (hreal ω) x
  have hI : ∀ x, MeasureTheory.Integrable (fun ω => r ω x) μ := by
    intro x
    refine MeasureTheory.Integrable.of_bound (hmeas x).aestronglyMeasurable 1
      (Filter.Eventually.of_forall (fun ω => ?_))
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [(hb ω x).1, (hb ω x).2]
  have hzero : ∀ x, curve α x = 0 → ∀ᵐ ω ∂μ, r ω x = 0 := by
    intro x hx
    have hz : ∫ ω, r ω x ∂μ = 0 := by rw [← hint, hx]
    have := (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun ω => (hb ω x).1) (hI x)).mp hz
    exact this
  have hsync_ae : ∀ᵐ ω ∂μ, Synchronous (r ω) := by
    have h1 : ∀ᵐ ω ∂μ, ∀ i : Fin 4, r ω (1, 0, i, i) = 0 :=
      MeasureTheory.ae_all_iff.mpr (fun i => hzero _ ((s14_curve_sync α i).1))
    have h2 : ∀ᵐ ω ∂μ, ∀ i : Fin 4, r ω (0, 1, i, i) = 0 :=
      MeasureTheory.ae_all_iff.mpr (fun i => hzero _ ((s14_curve_sync α i).2))
    filter_upwards [h1, h2] with ω h1 h2
    exact fun i => ⟨h1 i, h2 i⟩
  have hFI : MeasureTheory.Integrable (fun ω => Ffun (r ω) α) μ := by
    simp only [Ffun]
    refine ((MeasureTheory.integrable_finset_sum _ (fun i _ =>
      MeasureTheory.integrable_finset_sum _ (fun j _ => hI _))).sub
      ((MeasureTheory.integrable_finset_sum _ (fun i _ => hI _)).const_mul _)).add
      (MeasureTheory.integrable_const _)
  have hFint : ∫ ω, Ffun (r ω) α ∂μ = Ffun (curve α) α := by
    simp only [Ffun]
    rw [MeasureTheory.integral_add, MeasureTheory.integral_sub, MeasureTheory.integral_finset_sum,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_finset_sum,
      MeasureTheory.integral_const]
    · simp only [MeasureTheory.integral_finset_sum _ (fun j _ => hI _), ← hint]
      simp
    · exact fun i _ => hI _
    · exact fun i _ => MeasureTheory.integrable_finset_sum _ (fun j _ => hI _)
    · exact MeasureTheory.integrable_finset_sum _ (fun i _ =>
        MeasureTheory.integrable_finset_sum _ (fun j _ => hI _))
    · exact (MeasureTheory.integrable_finset_sum _ (fun i _ => hI _)).const_mul _
    · exact (MeasureTheory.integrable_finset_sum _ (fun i _ =>
        MeasureTheory.integrable_finset_sum _ (fun j _ => hI _))).sub
        ((MeasureTheory.integrable_finset_sum _ (fun i _ => hI _)).const_mul _)
    · exact MeasureTheory.integrable_const _
  have hFnn : ∀ᵐ ω ∂μ, 0 ≤ Ffun (r ω) α :=
    hsync_ae.mono (fun ω hs => s14_Fnonneg (r ω) dA dB (hreal ω) hs α)
  have hFae : ∀ᵐ ω ∂μ, Ffun (r ω) α = 0 := by
    have h0 : ∫ ω, Ffun (r ω) α ∂μ = 0 := by rw [hFint, s14_curve_F]
    exact (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hFnn hFI).mp h0
  obtain ⟨ω, hs, hF⟩ := (hsync_ae.and hFae).exists
  exact ⟨r ω, hreal ω, hs, hF⟩

private lemma s14_lowerSR (m : ℕ) (hm : 3 ≤ m) (dA dB : ℕ)
    (h : IsQRealizationSR (curve (2 - 2 / (m : ℝ))) dA dB) :
    m / Nat.gcd m 2 ≤ dA ∧ m / Nat.gcd m 2 ≤ dB := by
  obtain ⟨r, hr, hs, hF⟩ := s14_SR_pick _ dA dB h
  constructor
  · obtain ⟨k, n, hk1, hkd, hkn⟩ := s14_core r dA dB hr hs _ hF
    exact (s14_nt m hm k n hk1 hkn).trans hkd
  · have h' := s14_swap r dA dB hr
    have hs' : Synchronous (fun x : Fin 2 × Fin 2 × Fin 4 × Fin 4 =>
        r (x.2.1, x.1, x.2.2.2, x.2.2.1)) := fun i => ⟨(hs i).2, (hs i).1⟩
    have hF' : Ffun (fun x : Fin 2 × Fin 2 × Fin 4 × Fin 4 => r (x.2.1, x.1, x.2.2.2, x.2.2.1))
        (2 - 2 / (m : ℝ)) = 0 := by
      rw [← hF]
      simp only [Ffun]
      rw [Finset.sum_comm]
    obtain ⟨k, n, hk1, hkd, hkn⟩ := s14_core _ dB dA h' hs' _ hF'
    exact (s14_nt m hm k n hk1 hkn).trans hkd

private abbrev s12I (m : ℕ) := Equiv.Perm (Fin 4) × Fin m

/-- Block-diagonal operator `⊕_σ x σ`. -/
private def s12blk {m : ℕ} (x : Equiv.Perm (Fin 4) → Matrix (Fin m) (Fin m) ℂ) :
    Matrix (s12I m) (s12I m) ℂ :=
  fun p q => if p.1 = q.1 then x p.1 p.2 q.2 else 0

private lemma s12blk_psd {m : ℕ} (x : Equiv.Perm (Fin 4) → Matrix (Fin m) (Fin m) ℂ)
    (hx : ∀ σ, (x σ).PosSemidef) : (s12blk x).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext ⟨σ, a⟩ ⟨τ, b⟩
    simp only [s12blk, Matrix.conjTranspose_apply]
    by_cases h : σ = τ
    · subst h
      simp only [if_true]
      exact (hx σ).1.apply a b
    · rw [if_neg (Ne.symm h), if_neg h, star_zero]
  · intro z
    have : star z ⬝ᵥ (s12blk x *ᵥ z) =
        ∑ σ, star (fun a => z (σ, a)) ⬝ᵥ (x σ *ᵥ fun a => z (σ, a)) := by
      simp only [dotProduct, Matrix.mulVec, s12blk, Fintype.sum_prod_type, Pi.star_apply]
      refine Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun a _ => ?_))
      congr 1
      rw [Finset.sum_eq_single σ]
      · simp
      · intro τ _ hτ
        simp [Ne.symm hτ]
      · intro h; exact absurd (Finset.mem_univ σ) h
    rw [this]
    exact Finset.sum_nonneg (fun σ _ => (hx σ).dotProduct_mulVec_nonneg _)

private lemma s12blk_one {m : ℕ} :
    (1 : Matrix (s12I m) (s12I m) ℂ) = s12blk (fun _ => 1) := by
  ext ⟨σ, a⟩ ⟨τ, b⟩
  simp only [s12blk, Matrix.one_apply, Prod.mk.injEq]
  by_cases h : σ = τ
  · subst h; simp
  · simp [h]

private lemma s12blk_sub {m : ℕ} (x y : Equiv.Perm (Fin 4) → Matrix (Fin m) (Fin m) ℂ) :
    s12blk x - s12blk y = s12blk (fun σ => x σ - y σ) := by
  ext ⟨σ, a⟩ ⟨τ, b⟩
  simp only [s12blk, Matrix.sub_apply]
  split_ifs <;> simp

/-- The indicator vectors `w_σ = Σ_a |σ a⟩|σ a⟩`. -/
private def s12v {m : ℕ} (σ : Equiv.Perm (Fin 4)) : s12I m × s12I m → ℂ :=
  fun q => if q.1.1 = σ ∧ q.2.1 = σ ∧ q.1.2 = q.2.2 then 1 else 0

private lemma s12v_sum {m : ℕ} (σ : Equiv.Perm (Fin 4)) (f : s12I m × s12I m → ℂ) :
    ∑ q, s12v σ q * f q = ∑ a, f ((σ, a), (σ, a)) := by
  simp only [s12v, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single σ]
  · refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_eq_single σ]
    · rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact absurd (Finset.mem_univ a) h
    · intro τ _ hτ
      apply Finset.sum_eq_zero
      intro b _
      simp [hτ]
    · intro h; exact absurd (Finset.mem_univ σ) h
  · intro τ _ hτ
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro τ' _
    apply Finset.sum_eq_zero
    intro b _
    simp [hτ]
  · intro h; exact absurd (Finset.mem_univ σ) h

/-- The state `(1/(24 m)) Σ_σ |w_σ⟩⟨w_σ|`. -/
private noncomputable def s12ρ (m : ℕ) : Matrix (s12I m × s12I m) (s12I m × s12I m) ℂ :=
  ((1 / (24 * m) : ℝ) : ℂ) • ∑ σ : Equiv.Perm (Fin 4),
    Matrix.replicateCol (Fin 1) (s12v σ) * (Matrix.replicateCol (Fin 1) (s12v σ))ᴴ

private lemma s12v_star {m : ℕ} (σ : Equiv.Perm (Fin 4)) (q : s12I m × s12I m) :
    star (s12v σ q) = s12v σ q := by
  unfold s12v; split_ifs <;> simp

/-- `Tr[ρ M] = (1/(24 m)) Σ_σ Σ_{a,a'} M_{(σa,σa),(σa',σa')}`. -/
private lemma s12ρ_trace (m : ℕ) (M : Matrix (s12I m × s12I m) (s12I m × s12I m) ℂ) :
    (s12ρ m * M).trace = ((1 / (24 * m) : ℝ) : ℂ) *
      ∑ σ : Equiv.Perm (Fin 4), ∑ a, ∑ a', M ((σ, a), (σ, a)) ((σ, a'), (σ, a')) := by
  rw [s12ρ, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Finset.sum_mul, Matrix.trace_sum]
  congr 1
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.replicateCol_apply, Fin.sum_univ_one, s12v_star]
  have e : ∀ j, (∑ x, s12v σ x * M x j) * s12v σ j = s12v σ j * ∑ x, s12v σ x * M x j :=
    fun j => mul_comm _ _
  simp_rw [e]
  rw [s12v_sum]
  simp_rw [s12v_sum]
  rw [Finset.sum_comm]

private lemma s12ρ_density (m : ℕ) (hm : 0 < m) :
    (s12ρ m).PosSemidef ∧ (s12ρ m).trace = 1 := by
  refine ⟨?_, ?_⟩
  · unfold s12ρ
    exact (Matrix.posSemidef_sum _ (fun σ _ => Matrix.posSemidef_self_mul_conjTranspose _)).smul
      (Complex.zero_le_real.mpr (by positivity))
  · have := s12ρ_trace m 1
    rw [Matrix.mul_one] at this
    rw [this]
    simp only [Matrix.one_apply, Prod.mk.injEq, true_and]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin]
    simp
    field_simp
    norm_num

private lemma s12_trace_submatrix {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (M : Matrix β β ℂ) : (M.submatrix e e).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact Equiv.sum_comp e (fun i => M i i)

/-- A tensor model on arbitrary finite index types gives a point of `C_q`. -/
private lemma s12_Cq_of {IA IB : Type} [Fintype IA] [DecidableEq IA] [Fintype IB]
    [DecidableEq IB] (p : Behavior (Fin 4) (Fin 4) 2 2) (ρ : Matrix (IA × IB) (IA × IB) ℂ)
    (E : Fin 4 → Fin 2 → Matrix IA IA ℂ) (G : Fin 4 → Fin 2 → Matrix IB IB ℂ)
    (hρ : ρ.PosSemidef ∧ ρ.trace = 1)
    (hE : ∀ i, (∀ a, (E i a).PosSemidef) ∧ ∑ a, E i a = 1)
    (hG : ∀ j, (∀ b, (G j b).PosSemidef) ∧ ∑ b, G j b = 1)
    (hp : ∀ a b i j, (p (a, b, i, j) : ℂ) =
      (ρ * Matrix.kroneckerMap (· * ·) (E i a) (G j b)).trace) :
    p ∈ Cq (Fin 4) (Fin 4) 2 2 := by
  set eA := Fintype.equivFin IA
  set eB := Fintype.equivFin IB
  set e : Fin (Fintype.card IA) × Fin (Fintype.card IB) ≃ IA × IB := (eA.prodCongr eB).symm
  refine ⟨Fintype.card IA, Fintype.card IB, ρ.submatrix e e,
    fun i a => (E i a).submatrix eA.symm eA.symm, fun j b => (G j b).submatrix eB.symm eB.symm,
    ⟨hρ.1.submatrix _, ?_⟩, fun i => ⟨fun a => ((hE i).1 a).submatrix _, ?_⟩,
    fun j => ⟨fun b => ((hG j).1 b).submatrix _, ?_⟩, ?_⟩
  · rw [s12_trace_submatrix, hρ.2]
  · ext x y
    have h := congrFun (congrFun (hE i).2 (eA.symm x)) (eA.symm y)
    rw [Matrix.sum_apply] at h ⊢
    simp only [Matrix.submatrix_apply]
    rw [h]
    simp [Matrix.one_apply, eA.symm.injective.eq_iff]
  · ext x y
    have h := congrFun (congrFun (hG j).2 (eB.symm x)) (eB.symm y)
    rw [Matrix.sum_apply] at h ⊢
    simp only [Matrix.submatrix_apply]
    rw [h]
    simp [Matrix.one_apply, eB.symm.injective.eq_iff]
  · intro a b i j
    rw [hp]
    have hk : Matrix.kroneckerMap (· * ·) ((E i a).submatrix eA.symm eA.symm)
        ((G j b).submatrix eB.symm eB.symm) =
        (Matrix.kroneckerMap (· * ·) (E i a) (G j b)).submatrix e e := rfl
    rw [hk, Matrix.submatrix_mul_equiv, s12_trace_submatrix]

private lemma s12_count :
    (∀ i k : Fin 4, (Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => σ i = k)).card = 6) ∧
    (∀ i j k l : Fin 4, i ≠ j →
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => σ i = k ∧ σ j = l)).card =
        if k = l then 0 else 2) := by
  decide

private lemma s12_C1 (i : Fin 4) (f : Fin 4 → ℝ) :
    ∑ σ : Equiv.Perm (Fin 4), f (σ i) = 6 * ∑ k, f k := by
  have h : ∀ σ : Equiv.Perm (Fin 4), f (σ i) = ∑ k, if σ i = k then f k else 0 := by
    intro σ
    rw [Finset.sum_ite_eq]
    simp
  simp_rw [h]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, s12_count.1 i k]
  simp

private lemma s12_C2 (i j : Fin 4) (hij : i ≠ j) (g : Fin 4 → Fin 4 → ℝ) :
    ∑ σ : Equiv.Perm (Fin 4), g (σ i) (σ j) = 2 * (∑ k, ∑ l, g k l - ∑ k, g k k) := by
  have h : ∀ σ : Equiv.Perm (Fin 4),
      g (σ i) (σ j) = ∑ k, ∑ l, if σ i = k ∧ σ j = l then g k l else 0 := by
    intro σ
    rw [Finset.sum_eq_single (σ i)]
    · rw [Finset.sum_eq_single (σ j)]
      · simp
      · intro l _ hl
        simp [Ne.symm hl]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k _ hk
      apply Finset.sum_eq_zero
      intro l _
      simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [h]
  rw [Finset.sum_comm]
  have h2 : ∀ k : Fin 4, (∑ σ : Equiv.Perm (Fin 4), ∑ l,
      (if σ i = k ∧ σ j = l then g k l else 0)) = ∑ l, (if k = l then 0 else 2) * g k l := by
    intro k
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      s12_count.2 i j k l hij]
    split_ifs <;> simp
  simp_rw [h2]
  have h3 : ∀ k : Fin 4, (∑ l, (if k = l then (0 : ℝ) else 2) * g k l) =
      2 * ∑ l, g k l - 2 * g k k := by
    intro k
    have : ∀ l, (if k = l then (0 : ℝ) else 2) * g k l = 2 * g k l - if k = l then 2 * g k l else 0 := by
      intro l; split_ifs <;> ring
    simp_rw [this]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq]
    simp
  simp_rw [h3]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- The outcome matrices `P` (outcome 1) and `1 − P` (outcome 0). -/
private noncomputable def s12X {m : ℕ} (P : Fin 4 → Matrix (Fin m) (Fin m) ℝ) (a : Fin 2)
    (k : Fin 4) : Matrix (Fin m) (Fin m) ℝ :=
  if a = 1 then P k else 1 - P k

private lemma s12X_props {m : ℕ} (P : Fin 4 → Matrix (Fin m) (Fin m) ℝ)
    (hP : ∀ i, (P i)ᵀ = P i ∧ P i * P i = P i) (a : Fin 2) (k : Fin 4) :
    (s12X P a k)ᵀ = s12X P a k ∧ s12X P a k * s12X P a k = s12X P a k := by
  unfold s12X
  split_ifs
  · exact hP k
  · refine ⟨by rw [Matrix.transpose_sub, Matrix.transpose_one, (hP k).1], ?_⟩
    rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, (hP k).2]
    abel

private lemma s12_psd_of_proj {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Qᵀ = Q ∧ Q * Q = Q) : (Q.map (fun x : ℝ => (x : ℂ))).PosSemidef := by
  have h : Q.map (fun x : ℝ => (x : ℂ)) =
      (Q.map (fun x : ℝ => (x : ℂ)))ᴴ * (Q.map (fun x : ℝ => (x : ℂ))) := by
    have hct : (Q.map (fun x : ℝ => (x : ℂ)))ᴴ = Q.map (fun x : ℝ => (x : ℂ)) := by
      ext i j
      have := congrFun (congrFun hQ.1 i) j
      simp only [Matrix.transpose_apply] at this
      simp [Matrix.conjTranspose_apply, this]
    rw [hct]
    ext i j
    have := congrFun (congrFun hQ.2 i) j
    simp only [Matrix.mul_apply, Matrix.map_apply] at this ⊢
    rw [← this]
    push_cast
    rfl
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self _

private lemma s12_sumX {m : ℕ} (P : Fin 4 → Matrix (Fin m) (Fin m) ℝ) (k : Fin 4) :
    ∑ a : Fin 2, s12X P a k = 1 := by
  rw [Fin.sum_univ_two]
  simp [s12X]

/-- The curve values from the averaged traces. -/
private lemma s12_values {m : ℕ} (hm : 0 < m) (P : Fin 4 → Matrix (Fin m) (Fin m) ℝ)
    (hP : ∀ i, (P i)ᵀ = P i ∧ P i * P i = P i) (α : ℝ) (hS : ∑ i, P i = α • 1)
    (a b : Fin 2) (i j : Fin 4) :
    curve α (a, b, i, j) = 1 / (24 * m) *
      ∑ σ : Equiv.Perm (Fin 4), (s12X P a (σ i) * s12X P b (σ j)).trace := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hF1 : ∑ k, (P k).trace = α * m := by
    rw [← Matrix.trace_sum, hS, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  have hF2 : ∑ k, ∑ l, (P k * P l).trace = α ^ 2 * m := by
    have : ∑ k, ∑ l, (P k * P l).trace = ((∑ k, P k) * (∑ l, P l)).trace := by
      rw [Finset.sum_mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Matrix.trace_sum]
    rw [this, hS, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    ring
  have hF3 : ∀ k, (P k * P k).trace = (P k).trace := fun k => by rw [(hP k).2]
  have htr1 : (1 : Matrix (Fin m) (Fin m) ℝ).trace = m := by simp
  -- traces of products of outcome matrices
  have T11 : ∀ k l, (s12X P 1 k * s12X P 1 l).trace = (P k * P l).trace := by
    intro k l; simp [s12X]
  have T10 : ∀ k l, (s12X P 1 k * s12X P 0 l).trace = (P k).trace - (P k * P l).trace := by
    intro k l; simp [s12X, mul_sub, Matrix.trace_sub]
  have T01 : ∀ k l, (s12X P 0 k * s12X P 1 l).trace = (P l).trace - (P k * P l).trace := by
    intro k l; simp [s12X, sub_mul, Matrix.trace_sub]
  have T00 : ∀ k l, (s12X P 0 k * s12X P 0 l).trace =
      m - (P k).trace - (P l).trace + (P k * P l).trace := by
    intro k l
    simp only [s12X, show ¬ ((0 : Fin 2) = 1) from by decide, if_false]
    rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_sub, htr1]
    ring
  have hA : ∑ k : Fin 4, ∑ _l : Fin 4, (P k).trace = 4 * (α * m) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum, hF1]; norm_num
  have hB : ∑ _k : Fin 4, ∑ l : Fin 4, (P l).trace = 4 * (α * m) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hF1]
    norm_num
  have hC : ∑ _k : Fin 4, ∑ _l : Fin 4, (m : ℝ) = 16 * m := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hD : ∑ _k : Fin 4, (m : ℝ) = 4 * m := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hE3 : ∑ k : Fin 4, (P k * P k).trace = α * m := by simp only [hF3, hF1]
  by_cases hij : i = j
  · subst hij
    have hc : ∀ a b : Fin 2, ∑ σ : Equiv.Perm (Fin 4), (s12X P a (σ i) * s12X P b (σ i)).trace =
        6 * ∑ k, (s12X P a k * s12X P b k).trace := fun a b =>
      s12_C1 i (fun k => (s12X P a k * s12X P b k).trace)
    rw [hc]
    rcases (show a = 0 ∨ a = 1 by fin_cases a <;> simp) with rfl | rfl <;>
    rcases (show b = 0 ∨ b = 1 by fin_cases b <;> simp) with rfl | rfl <;>
    simp only [T11, T10, T01, T00, Finset.sum_sub_distrib, Finset.sum_add_distrib, hE3, hF1,
      hD, sub_self] <;>
    simp only [curve, if_true] <;> norm_num <;> field_simp <;> ring
  · have hc : ∀ a b : Fin 2, ∑ σ : Equiv.Perm (Fin 4), (s12X P a (σ i) * s12X P b (σ j)).trace =
        2 * (∑ k, ∑ l, (s12X P a k * s12X P b l).trace - ∑ k, (s12X P a k * s12X P b k).trace) :=
      fun a b => s12_C2 i j hij (fun k l => (s12X P a k * s12X P b l).trace)
    rw [hc]
    rcases (show a = 0 ∨ a = 1 by fin_cases a <;> simp) with rfl | rfl <;>
    rcases (show b = 0 ∨ b = 1 by fin_cases b <;> simp) with rfl | rfl <;>
    simp only [T11, T10, T01, T00, Finset.sum_sub_distrib, Finset.sum_add_distrib, hE3, hF1,
      hF2, hA, hB, hC, hD, sub_self] <;>
    simp only [curve, hij, if_false] <;> norm_num <;> field_simp <;> ring

/-- The points `p_{2 − 2/m}` lie in `C_q` (Proposition S3 plus a permutation-averaged maximally
entangled model). -/
private lemma s12blk_add {m : ℕ} (x y : Equiv.Perm (Fin 4) → Matrix (Fin m) (Fin m) ℂ) :
    s12blk x + s12blk y = s12blk (fun σ => x σ + y σ) := by
  ext ⟨σ, a⟩ ⟨τ, b⟩
  simp only [s12blk, Matrix.add_apply]
  split_ifs <;> simp

private lemma s12_povm {m : ℕ} (P : Fin 4 → Matrix (Fin m) (Fin m) ℝ)
    (hP : ∀ i, (P i)ᵀ = P i ∧ P i * P i = P i) (i : Fin 4) :
    (∀ a, (s12blk (fun σ => (s12X P a (σ i)).map (fun x : ℝ => (x : ℂ)))).PosSemidef) ∧
      ∑ a, s12blk (fun σ => (s12X P a (σ i)).map (fun x : ℝ => (x : ℂ))) = 1 := by
  refine ⟨fun a => s12blk_psd _ (fun σ => s12_psd_of_proj _ (s12X_props P hP a (σ i))), ?_⟩
  rw [Fin.sum_univ_two, s12blk_add, s12blk_one]
  congr 1
  funext σ
  have h := s12_sumX P (σ i)
  rw [Fin.sum_univ_two] at h
  ext c d
  have := congrFun (congrFun h c) d
  simp only [Matrix.add_apply] at this
  simp only [Matrix.add_apply, Matrix.map_apply]
  rw [← Complex.ofReal_add, this]
  simp [Matrix.one_apply]
  split_ifs <;> simp

private lemma s12_curve_mem (m : ℕ) (hm : 3 ≤ m) :
    curve (2 - 2 / (m : ℝ)) ∈ Cq (Fin 4) (Fin 4) 2 2 := by
  obtain ⟨P, hP, hS⟩ := proposition_S3 m hm
  have hm0 : 0 < m := by omega
  refine s12_Cq_of (curve (2 - 2 / (m : ℝ))) (s12ρ m)
    (fun i a => s12blk (fun σ => (s12X P a (σ i)).map (fun x : ℝ => (x : ℂ))))
    (fun j b => s12blk (fun σ => (s12X P b (σ j)).map (fun x : ℝ => (x : ℂ))))
    (s12ρ_density m hm0) (fun i => s12_povm P hP i) (fun j => s12_povm P hP j) ?_
  intro a b i j
  rw [s12ρ_trace, s12_values hm0 P hP _ hS a b i j]
  push_cast
  congr 1
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  simp only [Matrix.kroneckerMap_apply, s12blk, if_true, Matrix.map_apply]
  rw [Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply]
  push_cast
  refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => ?_))
  have hsym := congrFun (congrFun (s12X_props P hP b (σ j)).1 d) c
  simp only [Matrix.transpose_apply] at hsym
  rw [hsym]


/-- A tensor model on arbitrary finite index types gives a realization with dimensions the
cardinalities. -/
private lemma s14_real_of {IA IB : Type} [Fintype IA] [DecidableEq IA] [Fintype IB]
    [DecidableEq IB] (p : Behavior (Fin 4) (Fin 4) 2 2) (ρ : Matrix (IA × IB) (IA × IB) ℂ)
    (E : Fin 4 → Fin 2 → Matrix IA IA ℂ) (G : Fin 4 → Fin 2 → Matrix IB IB ℂ)
    (hρ : ρ.PosSemidef ∧ ρ.trace = 1)
    (hE : ∀ i, (∀ a, (E i a).PosSemidef) ∧ ∑ a, E i a = 1)
    (hG : ∀ j, (∀ b, (G j b).PosSemidef) ∧ ∑ b, G j b = 1)
    (hp : ∀ a b i j, (p (a, b, i, j) : ℂ) =
      (ρ * Matrix.kroneckerMap (· * ·) (E i a) (G j b)).trace) :
    IsQRealization p (Fintype.card IA) (Fintype.card IB) := by
  set eA := Fintype.equivFin IA
  set eB := Fintype.equivFin IB
  set e : Fin (Fintype.card IA) × Fin (Fintype.card IB) ≃ IA × IB := (eA.prodCongr eB).symm
  refine ⟨ρ.submatrix e e,
    fun i a => (E i a).submatrix eA.symm eA.symm, fun j b => (G j b).submatrix eB.symm eB.symm,
    ⟨hρ.1.submatrix _, ?_⟩, fun i => ⟨fun a => ((hE i).1 a).submatrix _, ?_⟩,
    fun j => ⟨fun b => ((hG j).1 b).submatrix _, ?_⟩, ?_⟩
  · rw [s12_trace_submatrix, hρ.2]
  · ext x y
    have h := congrFun (congrFun (hE i).2 (eA.symm x)) (eA.symm y)
    rw [Matrix.sum_apply] at h ⊢
    simp only [Matrix.submatrix_apply]
    rw [h]
    simp [Matrix.one_apply, eA.symm.injective.eq_iff]
  · ext x y
    have h := congrFun (congrFun (hG j).2 (eB.symm x)) (eB.symm y)
    rw [Matrix.sum_apply] at h ⊢
    simp only [Matrix.submatrix_apply]
    rw [h]
    simp [Matrix.one_apply, eB.symm.injective.eq_iff]
  · intro a b i j
    rw [hp]
    have hk : Matrix.kroneckerMap (· * ·) ((E i a).submatrix eA.symm eA.symm)
        ((G j b).submatrix eB.symm eB.symm) =
        (Matrix.kroneckerMap (· * ·) (E i a) (G j b)).submatrix e e := rfl
    rw [hk, Matrix.submatrix_mul_equiv, s12_trace_submatrix]

/-- The permutation-averaged realization in local dimensions `24 m`. -/
private lemma s14_D1 (m : ℕ) (hm : 3 ≤ m) :
    IsQRealization (curve (2 - 2 / (m : ℝ))) (24 * m) (24 * m) := by
  obtain ⟨P, hP, hS⟩ := proposition_S3 m hm
  have hm0 : 0 < m := by omega
  have hcard : Fintype.card (s12I m) = 24 * m := by
    simp [s12I, Fintype.card_prod, Fintype.card_perm, Nat.factorial]
  rw [← hcard]
  refine s14_real_of (curve (2 - 2 / (m : ℝ))) (s12ρ m)
    (fun i a => s12blk (fun σ => (s12X P a (σ i)).map (fun x : ℝ => (x : ℂ))))
    (fun j b => s12blk (fun σ => (s12X P b (σ j)).map (fun x : ℝ => (x : ℂ))))
    (s12ρ_density m hm0) (fun i => s12_povm P hP i) (fun j => s12_povm P hP j) ?_
  intro a b i j
  rw [s12ρ_trace, s12_values hm0 P hP _ hS a b i j]
  push_cast
  congr 1
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  simp only [Matrix.kroneckerMap_apply, s12blk, if_true, Matrix.map_apply]
  rw [Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply]
  push_cast
  refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => ?_))
  have hsym := congrFun (congrFun (s12X_props P hP b (σ j)).1 d) c
  simp only [Matrix.transpose_apply] at hsym
  rw [hsym]

/-- The deterministic strategies used for `p₂`: output `1` on the inputs mapped into `{0, 1}`. -/
private def s9f (σ : Equiv.Perm (Fin 4)) : Fin 4 → Fin 2 :=
  fun i => if ((σ i : Fin 4) : ℕ) < 2 then 1 else 0

private lemma s9_local : curve 2 ∈ LocalSet (Fin 4) (Fin 4) 2 2 := by
  have hmem : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin 4))),
      detBehavior (s9f σ) (s9f σ) ∈
        (Set.range fun fg : (Fin 4 → Fin 2) × (Fin 4 → Fin 2) => detBehavior fg.1 fg.2) :=
    fun σ _ => ⟨(s9f σ, s9f σ), rfl⟩
  have hpos : (0 : ℝ) < ∑ _σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin 4))), (1 : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact_mod_cast Fintype.card_pos
  have h := Finset.centerMass_mem_convexHull (R := ℝ) Finset.univ (w := fun _ => (1 : ℝ))
    (fun _ _ => zero_le_one) hpos hmem
  unfold LocalSet
  convert h using 1
  ext ⟨a, b, i, j⟩
  rw [Finset.centerMass]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, one_smul,
    Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  set hh : Fin 4 → Fin 4 → ℝ := fun k l =>
    if a = (if (k : ℕ) < 2 then 1 else 0) ∧ b = (if (l : ℕ) < 2 then 1 else 0) then 1 else 0
    with hhdef
  have e : ∀ σ : Equiv.Perm (Fin 4),
      detBehavior (s9f σ) (s9f σ) (a, b, i, j) = hh (σ i) (σ j) := fun σ => rfl
  simp only [e]
  by_cases hij : i = j
  · subst hij
    rw [s12_C1 i (fun k => hh k k)]
    rcases (show a = 0 ∨ a = 1 by fin_cases a <;> simp) with rfl | rfl <;>
    rcases (show b = 0 ∨ b = 1 by fin_cases b <;> simp) with rfl | rfl <;>
    simp only [Fin.sum_univ_four, hhdef] <;>
    simp (config := {decide := true}) only [curve, if_true, if_false, and_true, and_false,
      true_and, false_and] <;> norm_num
  · rw [s12_C2 i j hij hh]
    rcases (show a = 0 ∨ a = 1 by fin_cases a <;> simp) with rfl | rfl <;>
    rcases (show b = 0 ∨ b = 1 by fin_cases b <;> simp) with rfl | rfl <;>
    simp only [Fin.sum_univ_four, hhdef] <;>
    simp (config := {decide := true}) only [curve, hij, if_true, if_false, and_true, and_false,
      true_and, false_and] <;> norm_num


/-- Indicator of the diagonal of `Fin m × Fin m`. -/
private def s14w (m : ℕ) : Fin m × Fin m → ℂ := fun q => if q.1 = q.2 then 1 else 0

/-- The maximally entangled state on `ℂ^m ⊗ ℂ^m`. -/
private noncomputable def s14Φ (m : ℕ) : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ :=
  ((1 / m : ℝ) : ℂ) • (Matrix.replicateCol (Fin 1) (s14w m) * (Matrix.replicateCol (Fin 1) (s14w m))ᴴ)

private lemma s14w_sum (m : ℕ) (f : Fin m × Fin m → ℂ) :
    ∑ q, s14w m q * f q = ∑ a, f (a, a) := by
  simp only [s14w, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

private lemma s14w_star (m : ℕ) (q : Fin m × Fin m) : star (s14w m q) = s14w m q := by
  unfold s14w; split_ifs <;> simp

private lemma s14Φ_trace (m : ℕ) (M : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ) :
    (s14Φ m * M).trace = ((1 / m : ℝ) : ℂ) * ∑ a, ∑ a', M (a, a) (a', a') := by
  rw [s14Φ, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  congr 1
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.replicateCol_apply, Fin.sum_univ_one, s14w_star]
  have e : ∀ j, (∑ x, s14w m x * M x j) * s14w m j = s14w m j * ∑ x, s14w m x * M x j :=
    fun j => mul_comm _ _
  simp_rw [e]
  rw [s14w_sum]
  simp_rw [s14w_sum]
  rw [Finset.sum_comm]

private lemma s14Φ_density (m : ℕ) (hm : 0 < m) :
    (s14Φ m).PosSemidef ∧ (s14Φ m).trace = 1 := by
  refine ⟨?_, ?_⟩
  · unfold s14Φ
    exact (Matrix.posSemidef_self_mul_conjTranspose _).smul
      (Complex.zero_le_real.mpr (by positivity))
  · have := s14Φ_trace m 1
    rw [Matrix.mul_one] at this
    rw [this]
    simp only [Matrix.one_apply, Prod.mk.injEq, and_self]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
    have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    push_cast
    rw [nsmul_eq_mul, mul_one, one_div, inv_mul_cancel₀ hmC]

/-- The shared-randomness realization in local dimensions `m`. -/
private lemma s14_D2 (m : ℕ) (hm : 3 ≤ m) :
    IsQRealizationSR (curve (2 - 2 / (m : ℝ))) m m := by
  obtain ⟨P, hP, hS⟩ := proposition_S3 m hm
  have hm0 : 0 < m := by omega
  letI : MeasurableSpace (Equiv.Perm (Fin 4)) := ⊤
  haveI : MeasurableSingletonClass (Equiv.Perm (Fin 4)) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  let r : Equiv.Perm (Fin 4) → Behavior (Fin 4) (Fin 4) 2 2 := fun σ x =>
    1 / m * (s12X P x.1 (σ x.2.2.1) * s12X P x.2.1 (σ x.2.2.2)).trace
  refine ⟨Equiv.Perm (Fin 4), ⊤, (PMF.uniformOfFintype (Equiv.Perm (Fin 4))).toMeasure,
    inferInstance, r, fun x => fun s _ => MeasurableSpace.measurableSet_top, fun σ => ?_, fun x => ?_⟩
  · have h := s14_real_of (r σ) (s14Φ m)
      (fun i a => (s12X P a (σ i)).map (fun x : ℝ => (x : ℂ)))
      (fun j b => (s12X P b (σ j)).map (fun x : ℝ => (x : ℂ)))
      (s14Φ_density m hm0)
      (fun i => ⟨fun a => s12_psd_of_proj _ (s12X_props P hP a (σ i)), by
        have h := s12_sumX P (σ i)
        rw [Fin.sum_univ_two] at h ⊢
        rw [← Matrix.map_add _ (fun a b => Complex.ofReal_add a b), h]
        ext c d; simp [Matrix.one_apply]; split_ifs <;> simp⟩)
      (fun j => ⟨fun b => s12_psd_of_proj _ (s12X_props P hP b (σ j)), by
        have h := s12_sumX P (σ j)
        rw [Fin.sum_univ_two] at h ⊢
        rw [← Matrix.map_add _ (fun a b => Complex.ofReal_add a b), h]
        ext c d; simp [Matrix.one_apply]; split_ifs <;> simp⟩)
      (fun a b i j => by
        rw [s14Φ_trace]
        simp only [r, Matrix.kroneckerMap_apply, Matrix.map_apply]
        push_cast
        congr 1
        rw [Matrix.trace]
        simp only [Matrix.diag, Matrix.mul_apply]
        push_cast
        refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => ?_))
        have hsym := congrFun (congrFun (s12X_props P hP b (σ j)).1 d) c
        simp only [Matrix.transpose_apply] at hsym
        rw [hsym])
    simpa using h
  · rw [MeasureTheory.integral_fintype]
    · simp only [MeasureTheory.measureReal_def,
        PMF.toMeasure_apply_singleton _ _ (MeasurableSpace.measurableSet_top),
        PMF.uniformOfFintype_apply, Fintype.card_perm, Fintype.card_fin, r, smul_eq_mul]
      obtain ⟨a, b, i, j⟩ := x
      rw [s12_values hm0 P hP _ hS a b i j, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun σ _ => ?_)
      simp [Nat.factorial]
      ring
    · exact MeasureTheory.Integrable.of_finite

/-- **Corollary S14 (Exact dimension growth at a classical limit).** arXiv:2609.18865v1,
Corollary S14, p. 12, Eq. (S18). Let `m ≥ 3`, `α_m = 2 − 2/m`, `q_m = m / gcd(m, 2)`.
(a) every finite-dimensional realization of `p_{α_m}` has `d_A ≥ q_m`, `d_B ≥ q_m`;
(b) the same with arbitrary free shared classical randomness;
(c) `D_m` and `D^sr_m` (least `D` permitting a realization, resp. with shared randomness, with
both local dimensions `≤ D`) satisfy `q_m ≤ D^sr_m ≤ m` and `q_m ≤ D_m ≤ 24m`, realizations in
dimensions `24m` and (with shared randomness) `m` existing;
(d) both are `Θ((2 − α_m)⁻¹)`, with the constants of the proof:
`(2 − α_m)⁻¹ ≤ q_m ≤ D^sr_m ≤ 2(2 − α_m)⁻¹` and `(2 − α_m)⁻¹ ≤ D_m ≤ 48(2 − α_m)⁻¹`;
(e) although `p_{α_m} → p₂` and `p₂` is classical local. -/
theorem solution (m : ℕ) (hm : 3 ≤ m) :
    let α : ℝ := 2 - 2 / (m : ℝ)
    let q : ℕ := m / Nat.gcd m 2
    (∀ dA dB : ℕ, IsQRealization (curve α) dA dB → q ≤ dA ∧ q ≤ dB) ∧
      (∀ dA dB : ℕ, IsQRealizationSR (curve α) dA dB → q ≤ dA ∧ q ≤ dB) ∧
      IsQRealization (curve α) (24 * m) (24 * m) ∧ IsQRealizationSR (curve α) m m ∧
      q ≤ minDimSR (curve α) ∧ minDimSR (curve α) ≤ m ∧
      q ≤ minDim (curve α) ∧ minDim (curve α) ≤ 24 * m ∧
      (2 - α)⁻¹ ≤ (q : ℝ) ∧ (q : ℝ) ≤ (minDimSR (curve α) : ℝ) ∧
      (minDimSR (curve α) : ℝ) ≤ 2 * (2 - α)⁻¹ ∧
      (2 - α)⁻¹ ≤ (minDim (curve α) : ℝ) ∧ (minDim (curve α) : ℝ) ≤ 48 * (2 - α)⁻¹ ∧
      Tendsto (fun n : ℕ => curve (2 - 2 / (n : ℝ))) atTop (𝓝 (curve 2)) ∧
      curve 2 ∈ LocalSet (Fin 4) (Fin 4) 2 2 := by
  intro α q
  have hlowQ : ∀ dA dB : ℕ, IsQRealization (curve α) dA dB → q ≤ dA ∧ q ≤ dB :=
    fun dA dB h => s14_lowerQ m hm dA dB h
  have hlowSR : ∀ dA dB : ℕ, IsQRealizationSR (curve α) dA dB → q ≤ dA ∧ q ≤ dB :=
    fun dA dB h => s14_lowerSR m hm dA dB h
  have hD1 : IsQRealization (curve α) (24 * m) (24 * m) := s14_D1 m hm
  have hD2 : IsQRealizationSR (curve α) m m := s14_D2 m hm
  have hneSR : {D | ∃ dA dB, dA ≤ D ∧ dB ≤ D ∧ IsQRealizationSR (curve α) dA dB}.Nonempty :=
    ⟨m, m, m, le_rfl, le_rfl, hD2⟩
  have hne : {D | ∃ dA dB, dA ≤ D ∧ dB ≤ D ∧ IsQRealization (curve α) dA dB}.Nonempty :=
    ⟨24 * m, 24 * m, 24 * m, le_rfl, le_rfl, hD1⟩
  have hSRle : minDimSR (curve α) ≤ m := Nat.sInf_le ⟨m, m, le_rfl, le_rfl, hD2⟩
  have hle : minDim (curve α) ≤ 24 * m := Nat.sInf_le ⟨24 * m, 24 * m, le_rfl, le_rfl, hD1⟩
  have hqSR : q ≤ minDimSR (curve α) := by
    obtain ⟨dA, dB, h1, h2, h3⟩ := Nat.sInf_mem hneSR
    exact (hlowSR dA dB h3).1.trans h1
  have hq : q ≤ minDim (curve α) := by
    obtain ⟨dA, dB, h1, h2, h3⟩ := Nat.sInf_mem hne
    exact (hlowQ dA dB h3).1.trans h1
  have hmR : (0 : ℝ) < m := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hinv : (2 - α)⁻¹ = (m : ℝ) / 2 := by
    show (2 - (2 - 2 / (m : ℝ)))⁻¹ = (m : ℝ) / 2
    rw [sub_sub_cancel, inv_div]
  have hq2 : (m : ℝ) / 2 ≤ (q : ℝ) := by
    have hg : Nat.gcd m 2 ∣ m := Nat.gcd_dvd_left m 2
    have hg2 : Nat.gcd m 2 ≤ 2 := Nat.le_of_dvd (by norm_num) (Nat.gcd_dvd_right m 2)
    have hqg : q * Nat.gcd m 2 = m := Nat.div_mul_cancel hg
    have h1 : (m : ℝ) = (q : ℝ) * (Nat.gcd m 2 : ℝ) := by exact_mod_cast hqg.symm
    have hg2R : (Nat.gcd m 2 : ℝ) ≤ 2 := by exact_mod_cast hg2
    have hqnn : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    nlinarith
  refine ⟨hlowQ, hlowSR, hD1, hD2, hqSR, hSRle, hq, hle, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hinv]; exact hq2
  · exact_mod_cast hqSR
  · rw [hinv]
    have : (minDimSR (curve α) : ℝ) ≤ m := by exact_mod_cast hSRle
    linarith
  · rw [hinv]
    have : (q : ℝ) ≤ minDim (curve α) := by exact_mod_cast hq
    linarith
  · rw [hinv]
    have : (minDim (curve α) : ℝ) ≤ 24 * m := by exact_mod_cast hle
    linarith
  · have hcont : Continuous (fun β : ℝ => curve β) := by
      apply continuous_pi
      intro x
      unfold curve
      split_ifs <;> fun_prop
    have h2 : Tendsto (fun n : ℕ => (2 : ℝ) - 2 / (n : ℝ)) atTop (𝓝 2) := by
      have := tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub this
    exact (hcont.tendsto 2).comp h2
  · exact s9_local
