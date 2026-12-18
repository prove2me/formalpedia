-- Prove2me | solution 1 for HamSimOptLB.lemma_9
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:00:29.151571+00:00
-- url     : https://prove2.me/submissions/e2d56b8d-4135-4029-91f5-fc7298c49900

import Mathlib
import Definitions.hex_32.hex_58.Def_SparseHamSim_TraceDist
import Definitions.hex_21.hex_d7.Def_HamSimOptLB_QueryModel
import Definitions.hex_23.hex_c8.Def_HamSimOptLB_QueryInstances
import Definitions.hex_d3.hex_8f.Def_HamSimOptLB_SignDistribution
import Theorems.hex_81.hex_81.Thm_HamSimOptLB_lemma_5

set_option autoImplicit false

open HamSimOptLB
open SparseHamSim
open Matrix
open scoped ComplexOrder

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace L9

section Fid
variable {n : Type} [Fintype n] [DecidableEq n]

/-- The trace norm of a Hermitian matrix is the sum of the absolute values of its eigenvalues. -/
theorem traceNorm_herm (Δ : Matrix n n ℂ) (hΔ : Δ.IsHermitian) :
    traceNorm Δ = ∑ i, |hΔ.eigenvalues i| := by
  unfold traceNorm
  set U : Matrix n n ℂ := (hΔ.eigenvectorUnitary : Matrix n n ℂ) with hU
  set D : Matrix n n ℂ := Matrix.diagonal (RCLike.ofReal ∘ hΔ.eigenvalues) with hD
  have hspec : Δ = U * D * star U := by
    have := hΔ.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hsq : Δᴴ * Δ = U * (D * D) * star U := by
    rw [hΔ.eq]
    conv_lhs => rw [hspec]
    calc U * D * star U * (U * D * star U) = U * D * (star U * U) * D * star U := by
          simp only [Matrix.mul_assoc]
      _ = U * (D * D) * star U := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hDD : D * D = Matrix.diagonal (fun i => ((hΔ.eigenvalues i ^ 2 : ℝ) : ℂ)) := by
    rw [hD, Matrix.diagonal_mul_diagonal]; congr 1; funext i; simp [sq]
  have hc : (Δᴴ * Δ).charpoly = ∏ i, (Polynomial.X - Polynomial.C (((hΔ.eigenvalues i ^ 2 : ℝ) : ℂ))) := by
    rw [hsq, Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hUU, Matrix.mul_one, hDD,
      Matrix.charpoly_diagonal]
  have h1 := (Matrix.isHermitian_conjTranspose_mul_self Δ).roots_charpoly_eq_eigenvalues
  have hne : ∀ i ∈ (Finset.univ : Finset n),
      (Polynomial.X - Polynomial.C (((hΔ.eigenvalues i ^ 2 : ℝ) : ℂ))) ≠ 0 :=
    fun i _ => Polynomial.X_sub_C_ne_zero _
  rw [hc, Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr hne)] at h1
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton] at h1
  have h3 := congrArg (Multiset.map (fun z : ℂ => z.re)) h1
  simp only [Multiset.map_map, Function.comp_def, Complex.ofReal_re] at h3
  have h4 : Multiset.map (fun i => hΔ.eigenvalues i ^ 2) Finset.univ.val =
      Multiset.map (fun i => (Matrix.isHermitian_conjTranspose_mul_self Δ).eigenvalues i) Finset.univ.val := by
    rw [h3]
    congr 1
  rw [Finset.sum_eq_multiset_sum, Finset.sum_eq_multiset_sum]
  have h5 : Multiset.map (fun i => Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self Δ).eigenvalues i))
      Finset.univ.val = Multiset.map Real.sqrt
        (Multiset.map (fun i => (Matrix.isHermitian_conjTranspose_mul_self Δ).eigenvalues i) Finset.univ.val) := by
    rw [Multiset.map_map]; rfl
  have h6 : Multiset.map (fun i => |hΔ.eigenvalues i|) Finset.univ.val =
      Multiset.map Real.sqrt (Multiset.map (fun i => hΔ.eigenvalues i ^ 2) Finset.univ.val) := by
    rw [Multiset.map_map]; congr 1; funext i; simp [Function.comp_def, Real.sqrt_sq_eq_abs]
  rw [h5, h6, h4]

/-- Fidelity is controlled by the trace distance: `1 − ⟨ψ|σ|ψ⟩ ≤ ½‖ψψ† − σ‖₁`. -/
theorem fid_le (ψ : n → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) (σ : Matrix n n ℂ) (hσH : σ.IsHermitian)
    (hσ1 : σ.trace = 1) :
    1 - ((Matrix.vecMulVec ψ (star ψ) * σ).trace).re ≤ traceDist (Matrix.vecMulVec ψ (star ψ)) σ := by
  set P := Matrix.vecMulVec ψ (star ψ) with hP
  have hPH : P.IsHermitian := (Matrix.posSemidef_vecMulVec_self_star ψ).isHermitian
  set Δ := P - σ with hΔdef
  have hΔ : Δ.IsHermitian := hPH.sub hσH
  set U : Matrix n n ℂ := (hΔ.eigenvectorUnitary : Matrix n n ℂ) with hU
  set lam := hΔ.eigenvalues with hlam
  have hspec : Δ = U * Matrix.diagonal (RCLike.ofReal ∘ lam) * star U := by
    have := hΔ.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  -- Tr(P P) = 1
  have hPP : (P * P).trace = 1 := by
    have e : P * P = (star ψ ⬝ᵥ ψ) • P := by
      rw [hP, Matrix.vecMulVec_mul]
      have : star ψ ᵥ* Matrix.vecMulVec ψ (star ψ) = (star ψ ⬝ᵥ ψ) • star ψ := by
        ext j
        simp only [Matrix.vecMul, Matrix.vecMulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_mul]
        refine Finset.sum_congr rfl (fun i _ => by ring)
      rw [this]
      ext x y; simp [Matrix.vecMulVec, mul_left_comm]
    rw [e, hψ, one_smul, hP, Matrix.trace_vecMulVec, dotProduct_comm, hψ]
  have hTrPΔ : (P * Δ).trace = 1 - (P * σ).trace := by
    rw [hΔdef, Matrix.mul_sub, Matrix.trace_sub, hPP]
  set w := star U *ᵥ ψ with hw
  have hsw : star ψ ᵥ* U = star w := by
    rw [hw, Matrix.star_mulVec]
    congr 1
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  have hTr2 : (P * Δ).trace = ∑ i, ((lam i : ℝ) : ℂ) * ((‖w i‖ ^ 2 : ℝ) : ℂ) := by
    have e1 : (P * Δ).trace = (star U * P * U * Matrix.diagonal (RCLike.ofReal ∘ lam)).trace := by
      rw [hspec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [e1, hP, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMulVec_mul, Matrix.trace_vecMulVec, hsw]
    simp only [dotProduct, Matrix.vecMul_diagonal, Function.comp_apply]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← hw]
    have : star w i * w i = ((‖w i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']; push_cast; rfl
    rw [show (RCLike.ofReal (lam i) : ℂ) = ((lam i : ℝ) : ℂ) from rfl, ← this]
    ring
  -- Σ ‖w i‖² = 1
  have hw1 : ∑ i, ‖w i‖ ^ 2 = 1 := by
    have h1 : star w ⬝ᵥ w = 1 := by
      rw [← hsw, ← Matrix.dotProduct_mulVec, hw, Matrix.mulVec_mulVec, mul_eq_one_comm.mp hUU,
        Matrix.one_mulVec, hψ]
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_one, ← h1]
    simp only [dotProduct]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj']; push_cast; rfl
  -- Σ λ = 0
  have hlam0 : ∑ i, lam i = 0 := by
    have h1 := hΔ.trace_eq_sum_eigenvalues
    have h2 : Δ.trace = 0 := by
      rw [hΔdef, Matrix.trace_sub, hσ1, hP, Matrix.trace_vecMulVec, dotProduct_comm, hψ, sub_self]
    rw [h2] at h1
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_zero, h1]
    rfl
  have htn := traceNorm_herm Δ hΔ
  have hre : (P * Δ).trace.re = ∑ i, lam i * ‖w i‖ ^ 2 := by
    rw [hTr2, Complex.re_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
  have hfinal : ∑ i, lam i * ‖w i‖ ^ 2 ≤ (∑ i, |lam i|) / 2 := by
    have hp1 : ∀ i, ‖w i‖ ^ 2 ≤ 1 := by
      intro i
      rw [← hw1]
      exact Finset.single_le_sum (f := fun j => ‖w j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have hterm : ∀ i, lam i * ‖w i‖ ^ 2 ≤ (|lam i| + lam i) / 2 := by
      intro i
      have h0 := sq_nonneg (‖w i‖)
      rcases le_or_gt 0 (lam i) with h | h
      · rw [abs_of_nonneg h]; nlinarith [hp1 i]
      · rw [abs_of_neg h]; nlinarith
    calc ∑ i, lam i * ‖w i‖ ^ 2 ≤ ∑ i, (|lam i| + lam i) / 2 := Finset.sum_le_sum (fun i _ => hterm i)
      _ = (∑ i, |lam i|) / 2 := by rw [← Finset.sum_div, Finset.sum_add_distrib, hlam0, add_zero]
  unfold traceDist
  rw [← hΔdef, htn]
  have : 1 - (P * σ).trace.re = (P * Δ).trace.re := by rw [hTrPΔ]; simp
  rw [this, hre]
  exact hfinal

end Fid

end L9

namespace L9

section TP
variable {X : Type} [Fintype X] [DecidableEq X]

/-- Tensor product of single-qubit matrices on the register `X`. -/
def tp2 (F : X → Matrix (Fin 2) (Fin 2) ℂ) : Op X := fun y x => ∏ i, F i (y i) (x i)

theorem tp2_mul (F G : X → Matrix (Fin 2) (Fin 2) ℂ) : tp2 F * tp2 G = tp2 (fun i => F i * G i) := by
  ext y x
  simp only [Matrix.mul_apply, tp2]
  rw [Fintype.prod_sum (fun i z => F i (y i) z * G i z (x i))]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [Finset.prod_mul_distrib]

theorem tp2_conjTranspose (F : X → Matrix (Fin 2) (Fin 2) ℂ) : (tp2 F)ᴴ = tp2 (fun i => (F i)ᴴ) := by
  ext y x
  simp only [Matrix.conjTranspose_apply, tp2, star_prod]

theorem tp2_diag (d : X → Fin 2 → ℂ) :
    tp2 (fun i => Matrix.diagonal (d i)) = Matrix.diagonal (fun x => ∏ i, d i (x i)) := by
  ext y x
  simp only [tp2, Matrix.diagonal_apply]
  by_cases h : y = x
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
      by_contra hcon; push Not at hcon; exact h (funext hcon)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem tp2_one : tp2 (fun _ : X => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  have := tp2_diag (X := X) (fun _ _ => (1 : ℂ))
  simp only [Matrix.diagonal_one, Finset.prod_const_one] at this
  exact this

end TP

section Diag
variable {X : Type} [Fintype X] [DecidableEq X]

theorem smul_diag (c : ℂ) (d : (X → Fin 2) → ℂ) :
    c • Matrix.diagonal d = Matrix.diagonal (fun x => c * d x) := by
  rw [← Matrix.diagonal_smul]; rfl

theorem sum_diag {ι : Type} (s : Finset ι) (d : ι → (X → Fin 2) → ℂ) :
    ∑ i ∈ s, Matrix.diagonal (d i) = Matrix.diagonal (fun x => ∑ i ∈ s, d i x) := by
  ext x y
  simp only [Matrix.sum_apply, Matrix.diagonal_apply]
  split_ifs <;> simp

theorem evolve_diag (τ : ℝ) (d : (X → Fin 2) → ℂ) :
    evolve τ (Matrix.diagonal d) = Matrix.diagonal (fun x => Complex.exp (-(Complex.I * τ) * d x)) := by
  unfold evolve
  rw [smul_diag, Matrix.exp_diagonal]
  congr 1
  funext x
  rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ]

end Diag

section States
variable {L : ℕ}

/-- Single-qubit factor of `ψ_s = U_s |+^K 0^{L-K}⟩`. -/
noncomputable def phi (K : ℕ) (a : Fin L → ℝ) (j : Fin L) (σ : ℤˣ) : Fin 2 → ℂ := fun b =>
  if j.val < K then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
      (if b = 1 then Complex.exp (-(Complex.I * ((((σ : ℤ) : ℝ) * a j : ℝ) : ℂ))) else 1)
  else (if b = 0 then 1 else 0)

/-- Single-qubit factor of the witness `|+^K 0^{L-K}⟩`. -/
noncomputable def phi0 (K : ℕ) (j : Fin L) : Fin 2 → ℂ := fun b =>
  if j.val < K then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else (if b = 0 then 1 else 0)

noncomputable def psiS (K : ℕ) (a : Fin L → ℝ) (s : Fin L → ℤˣ) : (Fin L → Fin 2) → ℂ :=
  fun x => ∏ j, phi K a j (s j) (x j)

noncomputable def psi0 (K : ℕ) : (Fin L → Fin 2) → ℂ := fun x => ∏ j, phi0 K j (x j)

noncomputable def rho0 (K : ℕ) : Op (Fin L) := Matrix.vecMulVec (psi0 (L := L) K) (star (psi0 K))

theorem sqrt2_inv_sq : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = 1 / 2 := by
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (by norm_num)]
  push_cast; ring

theorem norm_phi (K : ℕ) (a : Fin L → ℝ) (j : Fin L) (σ : ℤˣ) :
    ∑ b, star (phi K a j σ b) * phi K a j σ b = 1 := by
  rw [Fin.sum_univ_two]
  unfold phi
  by_cases hj : j.val < K
  · simp only [if_pos hj, Fin.zero_eq_one_iff, Nat.succ_ne_self, if_false, if_true, mul_one, star_mul']
    have h1 := sqrt2_inv_sq
    have h2 : star (Complex.exp (-(Complex.I * ((((σ : ℤ) : ℝ) * a j : ℝ) : ℂ)))) *
        Complex.exp (-(Complex.I * ((((σ : ℤ) : ℝ) * a j : ℝ) : ℂ))) = 1 := by
      rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
      simp [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    have e : star ((((Real.sqrt 2 : ℝ) : ℂ))⁻¹) * ((((Real.sqrt 2 : ℝ) : ℂ))⁻¹) = 1 / 2 := by
      rw [mul_comm]; exact h1
    have key : ∀ (u e : ℂ), star u * u = 1 / 2 → star e * e = 1 →
        star u * u + star u * star e * (u * e) = 1 := by
      intro u e hu he
      linear_combination (1 + star e * e) * hu + (1 / 2 : ℂ) * he
    exact key _ _ e h2
  · simp [if_neg hj]

theorem norm_phi0 (K : ℕ) (j : Fin L) : ∑ b, star (phi0 K j b) * phi0 K j b = 1 := by
  rw [Fin.sum_univ_two]
  unfold phi0
  by_cases hj : j.val < K
  · simp only [if_pos hj]
    have := sqrt2_inv_sq
    rw [mul_comm] at this
    rw [this]; norm_num
  · simp [if_neg hj]

theorem unit_of_prod (f : Fin L → Fin 2 → ℂ) (hf : ∀ j, ∑ b, star (f j b) * f j b = 1) :
    star (fun x : Fin L → Fin 2 => ∏ j, f j (x j)) ⬝ᵥ (fun x => ∏ j, f j (x j)) = 1 := by
  simp only [dotProduct, Pi.star_apply, star_prod]
  rw [show (∑ x : Fin L → Fin 2, (∏ j, star (f j (x j))) * ∏ j, f j (x j)) =
      ∑ x : Fin L → Fin 2, ∏ j, (star (f j (x j)) * f j (x j)) by
    refine Finset.sum_congr rfl (fun x _ => ?_); rw [Finset.prod_mul_distrib]]
  rw [← Fintype.prod_sum (fun j b => star (f j b) * f j b)]
  exact Finset.prod_eq_one (fun j _ => hf j)

theorem psiS_unit (K : ℕ) (a : Fin L → ℝ) (s : Fin L → ℤˣ) : star (psiS K a s) ⬝ᵥ psiS K a s = 1 :=
  unit_of_prod (fun j => phi K a j (s j)) (fun j => norm_phi K a j (s j))

theorem psi0_unit (K : ℕ) : star (psi0 (L := L) K) ⬝ᵥ psi0 K = 1 :=
  unit_of_prod (fun j => phi0 K j) (fun j => norm_phi0 K j)

theorem rho0_density (K : ℕ) : IsDensity (rho0 (L := L) K) := by
  refine ⟨Matrix.posSemidef_vecMulVec_self_star _, ?_⟩
  unfold rho0
  rw [Matrix.trace_vecMulVec, dotProduct_comm, psi0_unit]

end States

end L9

namespace L9

section Evol
variable {L : ℕ}

noncomputable def ind1 (j : Fin L) (x : Fin L → Fin 2) : ℂ := if x j = 1 then 1 else 0

theorem U1q_diag (a : Fin L → ℝ) (s : Fin L → ℤˣ) :
    U1q a s = Matrix.diagonal (fun x => Complex.exp (-(Complex.I * (1 : ℝ)) *
      ∑ j, ((((s j : ℤ) : ℝ) * a j : ℝ) : ℂ) * ind1 j x)) := by
  unfold U1q H1q
  have : ∀ j : Fin L, proj1 j = Matrix.diagonal (ind1 j) := fun j => rfl
  simp_rw [this, smul_diag]
  rw [sum_diag, evolve_diag]

theorem U1q_mulVec_psi0 (K : ℕ) (a : Fin L → ℝ) (s : Fin L → ℤˣ) :
    U1q a s *ᵥ psi0 K = psiS K a s := by
  ext x
  rw [U1q_diag, Matrix.mulVec_diagonal]
  unfold psi0 psiS
  rw [Finset.mul_sum, Complex.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  unfold ind1 phi0 phi
  by_cases hj : j.val < K
  · simp only [if_pos hj]
    by_cases hx : x j = 1
    · simp only [if_pos hx, mul_one, Complex.ofReal_one]
      rw [mul_comm]
      congr 2
      ring
    · simp only [if_neg hx, mul_zero, Complex.exp_zero, one_mul, mul_one]
  · simp only [if_neg hj]
    by_cases hx : x j = 0
    · have hx1 : ¬ x j = 1 := by rw [hx]; decide
      simp [hx, hx1]
    · simp [hx]

theorem conjBy_rho0 (K : ℕ) (a : Fin L → ℝ) (s : Fin L → ℤˣ) :
    conjBy (U1q a s) (rho0 K) = Matrix.vecMulVec (psiS K a s) (star (psiS K a s)) := by
  unfold conjBy rho0
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, U1q_mulVec_psi0, ← Matrix.star_mulVec, U1q_mulVec_psi0]

end Evol

section Weights
variable {L : ℕ}

/-- Cylinder factor of a partial assignment coordinate. -/
def cylF (o : Option ℤˣ) (σ : ℤˣ) : ℂ := o.elim 1 (fun τ => if σ = τ then 1 else 0)

/-- The weight `P(s) · [s ∈ cyl(v)]`, as a complex number. -/
noncomputable def wC (a : Fin L → ℝ) (ϵ : ℝ) (K : ℕ) (v : Fin L → Option ℤˣ) (s : Fin L → ℤˣ) : ℂ :=
  ((signDist a ϵ K s : ℝ) : ℂ) * ∏ j, cylF (v j) (s j)

/-- The single-qubit factor of the averaged state on a cylinder. -/
noncomputable def mfac (K : ℕ) (a : Fin L → ℝ) (v : Fin L → Option ℤˣ) (j : Fin L) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  if j.val < K ∧ v j = none then
    (1 / 2 : ℂ) • ∑ σ : ℤˣ, Matrix.vecMulVec (phi K a j σ) (star (phi K a j σ))
  else Matrix.vecMulVec (phi K a j ((v j).getD 1)) (star (phi K a j ((v j).getD 1)))

theorem phi_tail (K : ℕ) (a : Fin L → ℝ) (j : Fin L) (hj : ¬ j.val < K) (σ τ : ℤˣ) :
    phi K a j σ = phi K a j τ := by
  funext b; unfold phi; simp only [if_neg hj]

theorem sum_half : ∑ _σ : ℤˣ, (1 / 2 : ℂ) = 1 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_units_int]; norm_num

theorem factor_id (K : ℕ) (a : Fin L → ℝ) (ϵ : ℝ) (v : Fin L → Option ℤˣ) (ν : ℤˣ) (j : Fin L) (b b' : Fin 2) :
    ∑ σ : ℤˣ, ((biasedSignProb a ϵ K ν j σ : ℝ) : ℂ) * cylF (v j) σ *
        (phi K a j σ b * star (phi K a j σ b')) =
      (∑ σ : ℤˣ, ((biasedSignProb a ϵ K ν j σ : ℝ) : ℂ) * cylF (v j) σ) * mfac K a v j b b' := by
  by_cases hfree : j.val < K ∧ v j = none
  · have hb : ∀ σ, ((biasedSignProb a ϵ K ν j σ : ℝ) : ℂ) = 1 / 2 := by
      intro σ; unfold biasedSignProb; rw [if_pos hfree.1]; push_cast; ring
    have hc : ∀ σ, cylF (v j) σ = 1 := by intro σ; unfold cylF; rw [hfree.2]; rfl
    simp only [hb, hc, mul_one]
    rw [sum_half, one_mul]
    unfold mfac
    rw [if_pos hfree, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]
    rfl
  · unfold mfac
    rw [if_neg hfree]
    rcases hv : v j with _ | τ
    · -- tail coordinate, free
      have hj : ¬ j.val < K := fun h => hfree ⟨h, hv⟩
      have hc : ∀ σ, cylF none σ = 1 := fun σ => rfl
      simp only [hc, mul_one, Option.getD_none]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun σ _ => ?_)
      rw [phi_tail K a j hj σ 1, Matrix.vecMulVec_apply, Pi.star_apply]
    · have hc : ∀ σ, cylF (some τ) σ = if σ = τ then 1 else 0 := fun σ => rfl
      simp only [hc, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Option.getD_some]
      rw [Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (Finset.mem_univ τ), if_pos (Finset.mem_univ τ),
        Matrix.vecMulVec_apply, Pi.star_apply]

theorem sum_prod_units (F : Fin L → ℤˣ → ℂ) :
    ∑ s : Fin L → ℤˣ, ∏ j, F j (s j) = ∏ j, ∑ σ, F j σ :=
  (Fintype.prod_sum F).symm

theorem signDist_eq (a : Fin L → ℝ) (ϵ : ℝ) (K : ℕ) (s : Fin L → ℤˣ) :
    ((signDist a ϵ K s : ℝ) : ℂ) = (1 / 2 : ℂ) * ((∏ j, ((biasedSignProb a ϵ K 1 j (s j) : ℝ) : ℂ)) +
      ∏ j, ((biasedSignProb a ϵ K (-1) j (s j) : ℝ) : ℂ)) := by
  unfold signDist; push_cast; ring

theorem sumW (K : ℕ) (a : Fin L → ℝ) (ϵ : ℝ) (v : Fin L → Option ℤˣ) :
    ∑ s, wC a ϵ K v s • Matrix.vecMulVec (psiS K a s) (star (psiS K a s)) =
      (∑ s, wC a ϵ K v s) • tp2 (mfac K a v) := by
  ext x y
  rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Pi.star_apply, psiS, star_prod, tp2]
  unfold wC
  simp_rw [signDist_eq]
  have e1 : ∀ s : Fin L → ℤˣ, (1 / 2 : ℂ) * ((∏ j, ((biasedSignProb a ϵ K 1 j (s j) : ℝ) : ℂ)) +
      ∏ j, ((biasedSignProb a ϵ K (-1) j (s j) : ℝ) : ℂ)) * (∏ j, cylF (v j) (s j)) *
      ((∏ j, phi K a j (s j) (x j)) * ∏ j, star (phi K a j (s j) (y j))) =
      (1 / 2 : ℂ) * ((∏ j, (((biasedSignProb a ϵ K 1 j (s j) : ℝ) : ℂ) * cylF (v j) (s j) *
          (phi K a j (s j) (x j) * star (phi K a j (s j) (y j))))) +
        ∏ j, (((biasedSignProb a ϵ K (-1) j (s j) : ℝ) : ℂ) * cylF (v j) (s j) *
          (phi K a j (s j) (x j) * star (phi K a j (s j) (y j))))) := by
    intro s
    simp only [Finset.prod_mul_distrib]
    ring
  have e2 : ∀ s : Fin L → ℤˣ, (1 / 2 : ℂ) * ((∏ j, ((biasedSignProb a ϵ K 1 j (s j) : ℝ) : ℂ)) +
      ∏ j, ((biasedSignProb a ϵ K (-1) j (s j) : ℝ) : ℂ)) * (∏ j, cylF (v j) (s j)) =
      (1 / 2 : ℂ) * ((∏ j, (((biasedSignProb a ϵ K 1 j (s j) : ℝ) : ℂ) * cylF (v j) (s j))) +
        ∏ j, (((biasedSignProb a ϵ K (-1) j (s j) : ℝ) : ℂ) * cylF (v j) (s j))) := by
    intro s
    simp only [Finset.prod_mul_distrib]
    ring
  simp_rw [e1, e2]
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hp : ∀ ν : ℤˣ, ∑ s : Fin L → ℤˣ, ∏ j, (((biasedSignProb a ϵ K ν j (s j) : ℝ) : ℂ) * cylF (v j) (s j) *
      (phi K a j (s j) (x j) * star (phi K a j (s j) (y j)))) =
      ∏ j, ∑ σ : ℤˣ, (((biasedSignProb a ϵ K ν j σ : ℝ) : ℂ) * cylF (v j) σ *
        (phi K a j σ (x j) * star (phi K a j σ (y j)))) := fun ν =>
    (Fintype.prod_sum (fun j σ => (((biasedSignProb a ϵ K ν j σ : ℝ) : ℂ) * cylF (v j) σ *
        (phi K a j σ (x j) * star (phi K a j σ (y j)))))).symm
  have hq : ∀ ν : ℤˣ, ∑ s : Fin L → ℤˣ, ∏ j, (((biasedSignProb a ϵ K ν j (s j) : ℝ) : ℂ) * cylF (v j) (s j)) =
      ∏ j, ∑ σ : ℤˣ, (((biasedSignProb a ϵ K ν j σ : ℝ) : ℂ) * cylF (v j) σ) := fun ν =>
    (Fintype.prod_sum (fun j σ => (((biasedSignProb a ϵ K ν j σ : ℝ) : ℂ) * cylF (v j) σ))).symm
  rw [hp 1, hp (-1), hq 1, hq (-1)]
  simp_rw [factor_id K a ϵ v]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  ring

end Weights

end L9

namespace L9

section Bound
variable {L : ℕ}

theorem sum_units {M : Type} [AddCommMonoid M] (f : ℤˣ → M) : ∑ σ : ℤˣ, f σ = f 1 + f (-1) := by
  rw [show (Finset.univ : Finset ℤˣ) = {1, -1} from rfl]
  simp

theorem dec_rank1 (α : Fin 2 → ℂ) (hα : ∑ b, star (α b) * α b = 1) :
    ∃ U : Matrix (Fin 2) (Fin 2) ℂ, ∃ d : Fin 2 → ℝ,
      Matrix.vecMulVec α (star α) = U * Matrix.diagonal (fun b => (d b : ℂ)) * Uᴴ ∧ U * Uᴴ = 1 ∧
      ∀ b, 0 ≤ d b ∧ d b ≤ 1 := by
  rw [Fin.sum_univ_two] at hα
  refine ⟨!![α 0, -star (α 1); α 1, star (α 0)], ![1, 0], ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.vecMulVec_apply, Pi.star_apply, Fin.isValue] <;>
      simp
  · simp only [Complex.star_def] at hα ⊢
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one, Fin.isValue, Matrix.one_apply_eq] <;>
      simp [Complex.star_def] <;>
      first
      | linear_combination hα
      | ring1
  · intro b; fin_cases b <;> simp

theorem dec_avg (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∃ U : Matrix (Fin 2) (Fin 2) ℂ, ∃ d : Fin 2 → ℝ,
      !![(1 / 2 : ℂ), (c : ℂ) / 2; (c : ℂ) / 2, 1 / 2] = U * Matrix.diagonal (fun b => (d b : ℂ)) * Uᴴ ∧
      U * Uᴴ = 1 ∧ ∀ b, 0 ≤ d b ∧ d b ≤ (1 + c) / 2 := by
  obtain ⟨r, hrs, hrr'⟩ : ∃ r : ℂ, (starRingEnd ℂ) r = r ∧ r * r = 1 / 2 := by
    refine ⟨((Real.sqrt 2 : ℝ) : ℂ)⁻¹, ?_, ?_⟩
    · rw [map_inv₀, Complex.conj_ofReal]
    · have h := sqrt2_inv_sq
      rw [star_inv₀, Complex.star_def, Complex.conj_ofReal] at h
      exact h
  refine ⟨!![r, r; r, -r], ![(1 + c) / 2, (1 - c) / 2], ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one, Fin.isValue] <;>
      simp [Complex.star_def, hrs] <;> push_cast <;>
      first
      | linear_combination (-1 : ℂ) * hrr'
      | linear_combination (-(c : ℂ)) * hrr'
      | linear_combination (1 : ℂ) * hrr'
      | linear_combination (c : ℂ) * hrr'
      | ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one, Fin.isValue, Matrix.one_apply_eq] <;>
      simp [Complex.star_def, hrs] <;>
      first
      | linear_combination 2 * hrr'
      | linear_combination (-2 : ℂ) * hrr'
      | ring
  · intro b; fin_cases b <;> simp <;> first | (constructor <;> linarith) | linarith

end Bound

end L9

namespace L9

section Leaf
variable {L : ℕ}

theorem conj_exp_neg_I (x : ℝ) : star (Complex.exp (-(Complex.I * (x : ℂ)))) = Complex.exp (Complex.I * (x : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]

theorem two_cos (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) + Complex.exp (-(Complex.I * (x : ℂ))) = 2 * ((Real.cos x : ℝ) : ℂ) := by
  rw [Complex.ofReal_cos, Complex.cos]
  have e1 : (x : ℂ) * Complex.I = Complex.I * x := mul_comm _ _
  have e2 : -(x : ℂ) * Complex.I = -(Complex.I * x) := by ring
  rw [e1, e2]; ring

noncomputable def Eσ (a : Fin L → ℝ) (j : Fin L) (σ : ℤˣ) : ℂ :=
  Complex.exp (-(Complex.I * ((((σ : ℤ) : ℝ) * a j : ℝ) : ℂ)))

theorem vmv_head (K : ℕ) (a : Fin L → ℝ) (j : Fin L) (hj : j.val < K) (σ : ℤˣ) :
    Matrix.vecMulVec (phi K a j σ) (star (phi K a j σ)) =
      !![(1 / 2 : ℂ), (1 / 2) * star (Eσ a j σ); (1 / 2) * Eσ a j σ, 1 / 2] := by
  have hE : Eσ a j σ * star (Eσ a j σ) = 1 := by
    unfold Eσ
    rw [conj_exp_neg_I, ← Complex.exp_add]; simp
  have hr' : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 2⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; push_cast; rfl
  have hE' : Complex.exp (-(Complex.I * (((σ : ℤ) : ℂ) * ((a j : ℝ) : ℂ)))) *
      (starRingEnd ℂ) (Complex.exp (-(Complex.I * (((σ : ℤ) : ℂ) * ((a j : ℝ) : ℂ))))) = 1 := by
    have := hE
    unfold Eσ at this
    push_cast at this
    exact this
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [Matrix.vecMulVec_apply, phi, hj, Eσ] <;>
    first
    | linear_combination hr'
    | linear_combination ((starRingEnd ℂ) (Complex.exp (-(Complex.I * (((σ : ℤ) : ℂ) * ((a j : ℝ) : ℂ)))))) * hr'
    | linear_combination (Complex.exp (-(Complex.I * (((σ : ℤ) : ℂ) * ((a j : ℝ) : ℂ))))) * hr'
    | linear_combination (Complex.exp (-(Complex.I * (((σ : ℤ) : ℂ) * ((a j : ℝ) : ℂ)))) *
        (starRingEnd ℂ) (Complex.exp (-(Complex.I * (((σ : ℤ) : ℂ) * ((a j : ℝ) : ℂ)))))) * hr' +
        (2⁻¹ : ℂ) * hE'

theorem conj_exp_I (x : ℝ) : star (Complex.exp (Complex.I * (x : ℂ))) = Complex.exp (-(Complex.I * (x : ℂ))) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [map_mul, Complex.conj_I, Complex.conj_ofReal]

theorem mfac_free (K : ℕ) (a : Fin L → ℝ) (v : Fin L → Option ℤˣ) (j : Fin L) (hfree : j.val < K ∧ v j = none) :
    mfac K a v j = !![(1 / 2 : ℂ), ((Real.cos (a j) : ℝ) : ℂ) / 2; ((Real.cos (a j) : ℝ) : ℂ) / 2, 1 / 2] := by
  unfold mfac
  rw [if_pos hfree, sum_units, vmv_head K a j hfree.1, vmv_head K a j hfree.1]
  have h1 : Eσ a j 1 = Complex.exp (-(Complex.I * ((a j : ℝ) : ℂ))) := by unfold Eσ; simp
  have h2 : Eσ a j (-1) = Complex.exp (Complex.I * ((a j : ℝ) : ℂ)) := by unfold Eσ; simp
  have hs1 : star (Eσ a j 1) = Complex.exp (Complex.I * ((a j : ℝ) : ℂ)) := by rw [h1, conj_exp_neg_I]
  have hs2 : star (Eσ a j (-1)) = Complex.exp (-(Complex.I * ((a j : ℝ) : ℂ))) := by rw [h2, conj_exp_I]
  have hc := two_cos (a j)
  rw [hs1, hs2, h1, h2]
  set e := Complex.exp (Complex.I * ((a j : ℝ) : ℂ)) with he
  set f := Complex.exp (-(Complex.I * ((a j : ℝ) : ℂ))) with hf
  set co := ((Real.cos (a j) : ℝ) : ℂ) with hco
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Fin.isValue, smul_eq_mul,
      Fin.mk_zero, Fin.mk_one, Matrix.head_cons, Fin.zero_eta] <;>
    first
    | ring1
    | linear_combination (1 / 4 : ℂ) * hc

/-- The eigenvalue bound of the single-qubit factor. -/
noncomputable def cb (K : ℕ) (a : Fin L → ℝ) (v : Fin L → Option ℤˣ) (j : Fin L) : ℝ :=
  if j.val < K ∧ v j = none then (1 + Real.cos (a j)) / 2 else 1

theorem mfac_dec (K : ℕ) (a : Fin L → ℝ) (ha : ∀ j, 0 ≤ Real.cos (a j)) (v : Fin L → Option ℤˣ) (j : Fin L) :
    ∃ U : Matrix (Fin 2) (Fin 2) ℂ, ∃ d : Fin 2 → ℝ,
      mfac K a v j = U * Matrix.diagonal (fun b => (d b : ℂ)) * Uᴴ ∧ U * Uᴴ = 1 ∧
      ∀ b, 0 ≤ d b ∧ d b ≤ cb K a v j := by
  by_cases hfree : j.val < K ∧ v j = none
  · obtain ⟨U, d, h1, h2, h3⟩ := dec_avg (Real.cos (a j)) (ha j) (Real.cos_le_one _)
    refine ⟨U, d, ?_, h2, ?_⟩
    · rw [mfac_free K a v j hfree, h1]
    · intro b; unfold cb; rw [if_pos hfree]; exact h3 b
  · obtain ⟨U, d, h1, h2, h3⟩ := dec_rank1 (phi K a j ((v j).getD 1)) (norm_phi K a j _)
    refine ⟨U, d, ?_, h2, ?_⟩
    · unfold mfac; rw [if_neg hfree]; exact h1
    · intro b; unfold cb; rw [if_neg hfree]; exact h3 b

end Leaf

end L9

namespace L9

section LeafBound
variable {L : ℕ}

theorem trace_bound (F U : Fin L → Matrix (Fin 2) (Fin 2) ℂ) (d : Fin L → Fin 2 → ℝ) (c : Fin L → ℝ)
    (hF : ∀ j, F j = U j * Matrix.diagonal (fun b => (d j b : ℂ)) * (U j)ᴴ) (hU : ∀ j, U j * (U j)ᴴ = 1)
    (hd : ∀ j b, 0 ≤ d j b ∧ d j b ≤ c j) (X : Op (Fin L)) (hX : X.PosSemidef) (hX1 : X.trace = 1) :
    (tp2 F * X).trace.re ≤ ∏ j, c j := by
  set V := tp2 U with hV
  set D := tp2 (fun j => Matrix.diagonal (fun b => (d j b : ℂ))) with hDdef
  have hFV : tp2 F = V * D * Vᴴ := by
    rw [show F = fun j => U j * Matrix.diagonal (fun b => (d j b : ℂ)) * (U j)ᴴ from funext hF]
    rw [← tp2_mul, ← tp2_mul, hV, tp2_conjTranspose]
  have hVV : V * Vᴴ = 1 := by
    rw [hV, tp2_conjTranspose, tp2_mul]; simp_rw [hU]; exact tp2_one
  have hD : D = Matrix.diagonal (fun x => ∏ j, ((d j (x j) : ℝ) : ℂ)) := tp2_diag _
  set Y := Vᴴ * X * V with hYdef
  have hY : Y.PosSemidef := hX.conjTranspose_mul_mul_same V
  have htr : (tp2 F * X).trace = (D * Y).trace := by
    rw [hFV, hYdef]
    rw [show V * D * Vᴴ * X = V * (D * Vᴴ * X) by simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hYtr : Y.trace = 1 := by
    rw [hYdef, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hVV, Matrix.one_mul, hX1]
  rw [htr, hD]
  simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul]
  rw [Complex.re_sum]
  have hYre : ∑ x, (Y x x).re = 1 := by
    have := congrArg Complex.re hYtr
    simp only [Matrix.trace, Matrix.diag, Complex.re_sum, Complex.one_re] at this
    exact this
  have hYnn : ∀ x, 0 ≤ (Y x x).re := fun x => (Complex.nonneg_iff.mp (hY.diag_nonneg (i := x))).1
  have hc0 : ∀ x : Fin L → Fin 2, ∏ j, d j (x j) ≤ ∏ j, c j := fun x =>
    Finset.prod_le_prod (fun j _ => (hd j (x j)).1) (fun j _ => (hd j (x j)).2)
  calc ∑ x, ((∏ j, ((d j (x j) : ℝ) : ℂ)) * Y x x).re
      = ∑ x, (∏ j, d j (x j)) * (Y x x).re := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [← Complex.ofReal_prod, Complex.re_ofReal_mul]
    _ ≤ ∑ x, (∏ j, c j) * (Y x x).re :=
        Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_right (hc0 x) (hYnn x))
    _ = ∏ j, c j := by rw [← Finset.mul_sum, hYre, mul_one]

theorem apply_density (Φ : KrausChannel (Fin L)) (ρ : Op (Fin L)) (hρ : IsDensity ρ) :
    (Φ.apply ρ).PosSemidef ∧ (Φ.apply ρ).trace = 1 := by
  refine ⟨?_, ?_⟩
  · unfold KrausChannel.apply
    exact Matrix.posSemidef_sum _ (fun i _ => hρ.1.mul_mul_conjTranspose_same (Φ.K i))
  · unfold KrausChannel.apply
    rw [Matrix.trace_sum]
    have : ∀ i, (Φ.K i * ρ * (Φ.K i)ᴴ).trace = ((Φ.K i)ᴴ * Φ.K i * ρ).trace := by
      intro i
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    simp_rw [this]
    rw [← Matrix.trace_sum, ← Finset.sum_mul, Φ.trace_preserving, Matrix.one_mul, hρ.2]

/-- Real cylinder factor. -/
def cylR (o : Option ℤˣ) (σ : ℤˣ) : ℝ := o.elim 1 (fun τ => if σ = τ then 1 else 0)

theorem cylF_eq (o : Option ℤˣ) (σ : ℤˣ) : cylF o σ = ((cylR o σ : ℝ) : ℂ) := by
  cases o with
  | none => simp [cylF, cylR]
  | some τ => by_cases h : σ = τ <;> simp [cylF, cylR, h]

/-- Real weight `P(s) [s ∈ cyl(v)]`. -/
noncomputable def wR (a : Fin L → ℝ) (ϵ : ℝ) (K : ℕ) (v : Fin L → Option ℤˣ) (s : Fin L → ℤˣ) : ℝ :=
  signDist a ϵ K s * ∏ j, cylR (v j) (s j)

theorem wC_eq (a : Fin L → ℝ) (ϵ : ℝ) (K : ℕ) (v : Fin L → Option ℤˣ) (s : Fin L → ℤˣ) :
    wC a ϵ K v s = ((wR a ϵ K v s : ℝ) : ℂ) := by
  unfold wC wR
  simp_rw [cylF_eq]
  push_cast; rfl

theorem leaf_bound (K : ℕ) (a : Fin L → ℝ) (ha : ∀ j, 0 ≤ Real.cos (a j)) (ϵ : ℝ) (v : Fin L → Option ℤˣ)
    (hw : ∀ s, 0 ≤ wR a ϵ K v s) (X : Op (Fin L)) (hX : X.PosSemidef) (hX1 : X.trace = 1) :
    ∑ s, wR a ϵ K v s * (Matrix.vecMulVec (psiS K a s) (star (psiS K a s)) * X).trace.re ≤
      (∑ s, wR a ϵ K v s) * ∏ j, cb K a v j := by
  have h1 : ∑ s, wR a ϵ K v s * (Matrix.vecMulVec (psiS K a s) (star (psiS K a s)) * X).trace.re =
      ((∑ s, wC a ϵ K v s • Matrix.vecMulVec (psiS K a s) (star (psiS K a s))) * X).trace.re := by
    rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, wC_eq, Complex.re_ofReal_mul]
  rw [h1, sumW, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have hsum : ∑ s, wC a ϵ K v s = ((∑ s, wR a ϵ K v s : ℝ) : ℂ) := by
    simp_rw [wC_eq]; push_cast; rfl
  rw [hsum, Complex.re_ofReal_mul]
  choose U d hdec using (fun j => mfac_dec K a ha v j)
  have hb := trace_bound (mfac K a v) U d (cb K a v) (fun j => (hdec j).1) (fun j => (hdec j).2.1)
    (fun j b => (hdec j).2.2 b) X hX hX1
  exact mul_le_mul_of_nonneg_left hb (Finset.sum_nonneg (fun s _ => hw s))

end LeafBound

end L9

namespace L9

section Tree
variable {L : ℕ}

/-- The set of indices queried along the run of a decision tree on the signs `s`. -/
def qset {C : Type} : QTree (Fin L) ℤˣ C → (Fin L → ℤˣ) → Finset (Fin L)
  | .leaf _, _ => ∅
  | .query i next, s => insert i (qset (next (s i)) s)

noncomputable def Bv (K : ℕ) (a : Fin L → ℝ) (v : Fin L → Option ℤˣ) (Q : Finset (Fin L)) : ℝ :=
  ∏ j, (if j.val < K ∧ v j = none ∧ j ∉ Q then (1 + Real.cos (a j)) / 2 else 1)

noncomputable def fidT (K : ℕ) (a : Fin L → ℝ) (T : QTree (Fin L) ℤˣ (KrausChannel (Fin L)))
    (s : Fin L → ℤˣ) : ℝ :=
  (Matrix.vecMulVec (psiS K a s) (star (psiS K a s)) * (T.run (signOracle s)).apply (rho0 K)).trace.re

theorem Bv_empty (K : ℕ) (a : Fin L → ℝ) (v : Fin L → Option ℤˣ) : Bv K a v ∅ = ∏ j, cb K a v j := by
  unfold Bv cb
  refine Finset.prod_congr rfl (fun j _ => ?_)
  simp

theorem signBias_nonneg (a : Fin L → ℝ) (ha : ∀ i, 0 < a i) (ϵ : ℝ) (K : ℕ) :
    0 ≤ signBias a ϵ K ∧ signBias a ϵ K ≤ 1 / 2 := by
  unfold signBias
  have hlam0 : 0 ≤ tailMass a K := Finset.sum_nonneg (fun i _ => (ha i).le)
  split_ifs with h
  · norm_num
  · refine ⟨le_min (by positivity) (by norm_num), min_le_right _ _⟩

theorem biased_nonneg (a : Fin L → ℝ) (ha : ∀ i, 0 < a i) (ϵ : ℝ) (K : ℕ) (ν : ℤˣ) (i : Fin L) (σ : ℤˣ) :
    0 ≤ biasedSignProb a ϵ K ν i σ := by
  unfold biasedSignProb
  split_ifs
  · norm_num
  · obtain ⟨h0, h1⟩ := signBias_nonneg a ha ϵ K
    rcases Int.units_eq_one_or (ν * σ) with h | h <;> rw [h] <;> simp <;> linarith

theorem signDist_nonneg (a : Fin L → ℝ) (ha : ∀ i, 0 < a i) (ϵ : ℝ) (K : ℕ) (s : Fin L → ℤˣ) :
    0 ≤ signDist a ϵ K s := by
  unfold signDist
  have h1 : 0 ≤ ∏ i, biasedSignProb a ϵ K 1 i (s i) := Finset.prod_nonneg (fun i _ => biased_nonneg a ha ϵ K _ i _)
  have h2 : 0 ≤ ∏ i, biasedSignProb a ϵ K (-1) i (s i) := Finset.prod_nonneg (fun i _ => biased_nonneg a ha ϵ K _ i _)
  positivity

theorem cylR_nonneg (o : Option ℤˣ) (σ : ℤˣ) : 0 ≤ cylR o σ := by
  cases o with
  | none => simp [cylR]
  | some τ => unfold cylR; simp only [Option.elim]; split_ifs <;> norm_num

theorem wR_nonneg (a : Fin L → ℝ) (ha : ∀ i, 0 < a i) (ϵ : ℝ) (K : ℕ) (v : Fin L → Option ℤˣ)
    (s : Fin L → ℤˣ) : 0 ≤ wR a ϵ K v s :=
  mul_nonneg (signDist_nonneg a ha ϵ K s) (Finset.prod_nonneg (fun j _ => cylR_nonneg _ _))

theorem wR_split (a : Fin L → ℝ) (ϵ : ℝ) (K : ℕ) (v : Fin L → Option ℤˣ) (i : Fin L) (σ : ℤˣ)
    (hv : v i = none ∨ v i = some σ) (s : Fin L → ℤˣ) :
    wR a ϵ K v s * (if s i = σ then 1 else 0) = wR a ϵ K (Function.update v i (some σ)) s := by
  unfold wR
  rw [mul_assoc]
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => cylR (Function.update v i (some σ) j) (s j)) (Finset.mem_univ i)]
  have hrest : ∏ j ∈ Finset.univ.erase i, cylR (Function.update v i (some σ) j) (s j) =
      ∏ j ∈ Finset.univ.erase i, cylR (v j) (s j) := by
    refine Finset.prod_congr rfl (fun j hj => ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hrest, Function.update_self]
  rcases hv with h | h
  · rw [h]; by_cases hs : s i = σ <;> simp [cylR, hs]
  · rw [h]; by_cases hs : s i = σ <;> simp [cylR, hs]

theorem wR_zero (a : Fin L → ℝ) (ϵ : ℝ) (K : ℕ) (v : Fin L → Option ℤˣ) (i : Fin L) (σ τ : ℤˣ)
    (hv : v i = some τ) (hne : τ ≠ σ) (s : Fin L → ℤˣ) :
    wR a ϵ K v s * (if s i = σ then 1 else 0) = 0 := by
  by_cases hs : s i = σ
  · rw [if_pos hs, mul_one]
    unfold wR
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [hv]; simp [cylR, hs, Ne.symm hne]
  · rw [if_neg hs, mul_zero]

theorem Bv_update (K : ℕ) (a : Fin L → ℝ) (v : Fin L → Option ℤˣ) (i : Fin L) (σ : ℤˣ) (Q : Finset (Fin L)) :
    Bv K a (Function.update v i (some σ)) Q = Bv K a v (insert i Q) := by
  unfold Bv
  refine Finset.prod_congr rfl (fun j _ => ?_)
  by_cases hji : j = i
  · subst hji; simp
  · rw [Function.update_of_ne hji]
    simp [Finset.mem_insert, hji]

theorem wR_update_zero (a : Fin L → ℝ) (ϵ : ℝ) (K : ℕ) (v : Fin L → Option ℤˣ) (i : Fin L) (σ : ℤˣ)
    (s : Fin L → ℤˣ) (hs : s i ≠ σ) : wR a ϵ K (Function.update v i (some σ)) s = 0 := by
  unfold wR
  apply mul_eq_zero_of_right
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [Function.update_self]; simp [cylR, hs]

end Tree

end L9

namespace L9

section TreeInd
variable {L : ℕ}

theorem tree_bound (K : ℕ) (a : Fin L → ℝ) (hpos : ∀ i, 0 < a i) (hcos : ∀ j, 0 ≤ Real.cos (a j)) (ϵ : ℝ)
    (T : QTree (Fin L) ℤˣ (KrausChannel (Fin L))) :
    ∀ v : Fin L → Option ℤˣ,
      ∑ s, wR a ϵ K v s * fidT K a T s ≤ ∑ s, wR a ϵ K v s * Bv K a v (qset T s) := by
  induction T with
  | leaf Φ =>
    intro v
    have hX := apply_density Φ (rho0 K) (rho0_density K)
    have h := leaf_bound K a hcos ϵ v (wR_nonneg a hpos ϵ K v) _ hX.1 hX.2
    have e1 : ∀ s, fidT K a (QTree.leaf Φ) s =
        (Matrix.vecMulVec (psiS K a s) (star (psiS K a s)) * Φ.apply (rho0 K)).trace.re := fun s => rfl
    have e2 : ∀ s, qset (QTree.leaf (I := Fin L) (A := ℤˣ) Φ) s = ∅ := fun s => rfl
    simp_rw [e1, e2, Bv_empty]
    rw [← Finset.sum_mul]
    exact h
  | query i next ih =>
    intro v
    have e1 : ∀ s, wR a ϵ K v s * fidT K a (QTree.query i next) s =
        ∑ σ : ℤˣ, (wR a ϵ K v s * (if s i = σ then 1 else 0)) * fidT K a (next σ) s := by
      intro s
      have : fidT K a (QTree.query i next) s = fidT K a (next (s i)) s := rfl
      rw [this]
      simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    have e2 : ∀ s, wR a ϵ K v s * Bv K a v (qset (QTree.query i next) s) =
        ∑ σ : ℤˣ, (wR a ϵ K v s * (if s i = σ then 1 else 0)) * Bv K a v (qset (QTree.query i next) s) := by
      intro s
      simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    simp_rw [e1, e2]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro σ _
    by_cases hv : v i = none ∨ v i = some σ
    · simp_rw [wR_split a ϵ K v i σ hv]
      refine le_trans (ih σ (Function.update v i (some σ))) (le_of_eq ?_)
      refine Finset.sum_congr rfl (fun s _ => ?_)
      by_cases hs : s i = σ
      · have hq : qset (QTree.query i next) s = insert i (qset (next σ) s) := by
          show insert i (qset (next (s i)) s) = _
          rw [hs]
        rw [hq, Bv_update]
      · rw [wR_update_zero a ϵ K v i σ s hs, zero_mul, zero_mul]
    · obtain ⟨τ, hτ⟩ : ∃ τ, v i = some τ := by
        cases h : v i with
        | none => exact absurd (Or.inl h) hv
        | some τ => exact ⟨τ, rfl⟩
      have hne : τ ≠ σ := by
        intro h; apply hv; right; rw [hτ, h]
      simp_rw [wR_zero a ϵ K v i σ τ hτ hne, zero_mul]
      exact le_refl _

end TreeInd

end L9

namespace L9

section Assembly
variable {L : ℕ}

theorem sum_biased (a : Fin L → ℝ) (ϵ : ℝ) (K : ℕ) (ν : ℤˣ) (i : Fin L) :
    ∑ σ : ℤˣ, biasedSignProb a ϵ K ν i σ = 1 := by
  rw [sum_units]
  unfold biasedSignProb
  split_ifs
  · norm_num
  · rcases Int.units_eq_one_or ν with h | h <;> subst h <;> simp <;> ring

theorem signDist_sum (a : Fin L → ℝ) (ϵ : ℝ) (K : ℕ) : ∑ s, signDist a ϵ K s = 1 := by
  unfold signDist
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  have h : ∀ ν : ℤˣ, ∑ s : Fin L → ℤˣ, ∏ i, biasedSignProb a ϵ K ν i (s i) = 1 := by
    intro ν
    rw [← Fintype.prod_sum (fun i σ => biasedSignProb a ϵ K ν i σ)]
    exact Finset.prod_eq_one (fun i _ => sum_biased a ϵ K ν i)
  rw [h 1, h (-1)]; norm_num

theorem wR_none (a : Fin L → ℝ) (ϵ : ℝ) (K : ℕ) (s : Fin L → ℤˣ) :
    wR a ϵ K (fun _ => none) s = signDist a ϵ K s := by
  unfold wR; simp [cylR]

theorem output_props (alg : QueryAlgorithm (Fin L) ℤˣ (Fin L)) (O : Fin L → ℤˣ) (ρ : Op (Fin L))
    (hρ : IsDensity ρ) : (alg.output O ρ).IsHermitian ∧ (alg.output O ρ).trace = 1 := by
  unfold QueryAlgorithm.output
  have hpsd : ∀ r, (((alg.p r : ℝ) : ℂ) • ((alg.tree r).run O).apply ρ).PosSemidef := by
    intro r
    have h := (apply_density ((alg.tree r).run O) ρ hρ).1
    have hp : (0 : ℂ) ≤ ((alg.p r : ℝ) : ℂ) := by exact_mod_cast alg.nonneg r
    exact h.smul hp
  refine ⟨(Matrix.posSemidef_sum _ (fun r _ => hpsd r)).isHermitian, ?_⟩
  rw [Matrix.trace_sum]
  have : ∀ r, (((alg.p r : ℝ) : ℂ) • ((alg.tree r).run O).apply ρ).trace = ((alg.p r : ℝ) : ℂ) := by
    intro r
    rw [Matrix.trace_smul, (apply_density ((alg.tree r).run O) ρ hρ).2, smul_eq_mul, mul_one]
  simp_rw [this]
  rw [← Complex.ofReal_sum, alg.sum_eq_one, Complex.ofReal_one]

theorem output_fid (K : ℕ) (a : Fin L → ℝ) (alg : QueryAlgorithm (Fin L) ℤˣ (Fin L)) (s : Fin L → ℤˣ) :
    (Matrix.vecMulVec (psiS K a s) (star (psiS K a s)) * alg.output (signOracle s) (rho0 K)).trace.re =
      ∑ r, alg.p r * fidT K a (alg.tree r) s := by
  unfold QueryAlgorithm.output
  rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  rfl

theorem qset_card {C : Type} (T : QTree (Fin L) ℤˣ C) (s : Fin L → ℤˣ) :
    ∀ Q, T.DepthLE Q → (qset T s).card ≤ Q := by
  induction T with
  | leaf c => intro Q _; simp [qset]
  | query i next ih =>
    intro Q hQ
    cases Q with
    | zero => exact hQ.elim
    | succ Q =>
      show (insert i (qset (next (s i)) s)).card ≤ Q + 1
      exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (ih (s i) Q (hQ (s i))))

theorem head_card (K : ℕ) (hK : K ≤ L) : (Finset.univ.filter (fun j : Fin L => j.val < K)).card = K := by
  have : (Finset.univ.filter (fun j : Fin L => j.val < K)).map Fin.valEmbedding = Finset.range K := by
    ext n
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      Finset.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact hj
    · intro hn; exact ⟨⟨n, by omega⟩, hn, rfl⟩
  rw [← Finset.card_map, this, Finset.card_range]

theorem head_split (K : ℕ) (hK : K ≤ L) (Q : Finset (Fin L)) :
    K ≤ Q.card + (Finset.univ.filter (fun j : Fin L => j.val < K ∧ j ∉ Q)).card := by
  have h1 := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (fun j : Fin L => j.val < K))
    (fun j => j ∈ Q)
  rw [head_card K hK, Finset.filter_filter, Finset.filter_filter] at h1
  have h2 : (Finset.univ.filter (fun j : Fin L => j.val < K ∧ j ∈ Q)).card ≤ Q.card :=
    Finset.card_le_card (fun j hj => (Finset.mem_filter.mp hj).2.2)
  omega

theorem pow_bound (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (d : ℕ) :
    (1 - x) ^ d ≤ 1 - min 1 (d * x) / 2 := by
  have h1 : 1 + d * x ≤ (1 + x) ^ d := one_add_mul_le_pow (by linarith) d
  have h2 : (1 - x) ^ d * (1 + x) ^ d ≤ 1 := by
    rw [← mul_pow]
    apply pow_le_one₀ (by nlinarith) (by nlinarith)
  have h3 : 0 ≤ (1 - x) ^ d := pow_nonneg (by linarith) d
  have hy : 0 ≤ (d : ℝ) * x := by positivity
  have h4 : (1 - x) ^ d * (1 + d * x) ≤ 1 := le_trans (mul_le_mul_of_nonneg_left h1 h3) h2
  rcases le_or_gt ((d : ℝ) * x) 1 with h | h
  · rw [min_eq_right h]
    nlinarith
  · rw [min_eq_left h.le]
    nlinarith

end Assembly

end L9

namespace L9

section Arith
variable {L : ℕ}

theorem Bv_le (K : ℕ) (a : Fin L → ℝ) (ha : IsHardCoeff a) (i0 : Fin L) (hi0 : i0.val + 1 = K)
    (Q : Finset (Fin L)) :
    Bv K a (fun _ => none) Q ≤
      (1 - (1 - Real.cos (a i0)) / 2) ^ (Finset.univ.filter (fun j : Fin L => j.val < K ∧ j ∉ Q)).card := by
  unfold Bv
  have hfac : ∀ j : Fin L, (if j.val < K ∧ (none : Option ℤˣ) = none ∧ j ∉ Q then (1 + Real.cos (a j)) / 2 else 1) ≤
      (if j.val < K ∧ j ∉ Q then 1 - (1 - Real.cos (a i0)) / 2 else 1) := by
    intro j
    by_cases h : j.val < K ∧ j ∉ Q
    · rw [if_pos ⟨h.1, rfl, h.2⟩, if_pos h]
      have hle : a i0 ≤ a j := ha.1 (show j ≤ i0 by rw [Fin.le_iff_val_le_val]; omega)
      have hc : Real.cos (a j) ≤ Real.cos (a i0) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (ha.2.1 i0).le (by linarith [ha.2.2 j, Real.pi_pos]) hle
      linarith
    · rw [if_neg (fun h' => h ⟨h'.1, h'.2.2⟩), if_neg h]
  have hnn : ∀ j : Fin L, 0 ≤ (if j.val < K ∧ (none : Option ℤˣ) = none ∧ j ∉ Q then (1 + Real.cos (a j)) / 2 else 1) := by
    intro j; split_ifs
    · linarith [Real.neg_one_le_cos (a j)]
    · norm_num
  refine le_trans (Finset.prod_le_prod (fun j _ => hnn j) (fun j _ => hfac j)) (le_of_eq ?_)
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

theorem x_lower (a0 : ℝ) (h0 : 0 ≤ a0) (h1 : a0 ≤ Real.pi / 2) :
    a0 ^ 2 / Real.pi ^ 2 ≤ (1 - Real.cos a0) / 2 := by
  have hcos : Real.cos a0 = 1 - 2 * Real.sin (a0 / 2) ^ 2 := by
    have h := Real.cos_two_mul (a0 / 2)
    rw [show 2 * (a0 / 2) = a0 by ring] at h
    rw [h]
    have := Real.sin_sq_add_cos_sq (a0 / 2)
    linarith
  rw [hcos]
  have hj := Real.mul_le_sin (x := a0 / 2) (by linarith) (by linarith [Real.pi_pos])
  have hpi := Real.pi_pos
  have hl : a0 / Real.pi ≤ Real.sin (a0 / 2) := by
    have : 2 / Real.pi * (a0 / 2) = a0 / Real.pi := by field_simp
    linarith
  have hl0 : 0 ≤ a0 / Real.pi := by positivity
  have hsq : (a0 / Real.pi) ^ 2 ≤ Real.sin (a0 / 2) ^ 2 := pow_le_pow_left₀ hl0 hl 2
  rw [div_pow] at hsq
  linarith

theorem main_ineq (K : ℕ) (hKL : K ≤ L) (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) (ϵ : ℝ)
    (Q : ℕ) (k : ℕ) (p : Fin k → ℝ) (hp0 : ∀ r, 0 ≤ p r) (hp1 : ∑ r, p r = 1)
    (P : (Fin L → ℤˣ) → ℝ) (hP0 : ∀ s, 0 ≤ P s) (hP1 : ∑ s, P s = 1)
    (qs : Fin k → (Fin L → ℤˣ) → Finset (Fin L)) (hq : ∀ r s, (qs r s).card ≤ Q)
    (B : Fin k → (Fin L → ℤˣ) → ℝ)
    (hB : ∀ r s, B r s ≤ (1 - x) ^ (Finset.univ.filter (fun j : Fin L => j.val < K ∧ j ∉ qs r s)).card)
    (hfid : 1 - ϵ ≤ ∑ r, p r * ∑ s, P s * B r s) :
    (1 - 2 * ϵ) * K - 2 * ϵ / x ≤ Q := by
  set d : Fin k → (Fin L → ℤˣ) → ℕ := fun r s =>
    (Finset.univ.filter (fun j : Fin L => j.val < K ∧ j ∉ qs r s)).card with hd
  have hdK : ∀ r s, d r s ≤ K := by
    intro r s
    have := head_card (L := L) K hKL
    rw [← this]
    exact Finset.card_le_card (fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj.1)
  have hKd : ∀ r s, (K : ℝ) - d r s ≤ Q := by
    intro r s
    have h1 := head_split K hKL (qs r s)
    have h2 := hq r s
    have : (K : ℝ) ≤ Q + d r s := by exact_mod_cast le_trans h1 (Nat.add_le_add_right h2 _)
    linarith
  -- min bound
  set m : Fin k → (Fin L → ℤˣ) → ℝ := fun r s => min 1 ((d r s : ℝ) * x) with hm
  have hBm : ∀ r s, m r s / 2 ≤ 1 - B r s := by
    intro r s
    have := pow_bound x hx0.le hx1 (d r s)
    have := hB r s
    simp only [hm]
    linarith
  have hdm : ∀ r s, (d r s : ℝ) ≤ m r s * (1 / x + K) := by
    intro r s
    simp only [hm]
    have hdK' : (d r s : ℝ) ≤ K := by exact_mod_cast hdK r s
    rcases le_or_gt ((d r s : ℝ) * x) 1 with h | h
    · rw [min_eq_right h]
      have e : (d r s : ℝ) * x * (1 / x) = d r s := by field_simp
      have e2 : (d r s : ℝ) * x * (1 / x + K) = (d r s : ℝ) * x * (1 / x) + (d r s : ℝ) * x * K := by ring
      have hnn : 0 ≤ (d r s : ℝ) * x * K := by positivity
      rw [e2, e]
      linarith
    · rw [min_eq_left h.le]
      have : 0 ≤ 1 / x := by positivity
      linarith
  -- weights
  have hw : ∀ r s, 0 ≤ p r * P s := fun r s => mul_nonneg (hp0 r) (hP0 s)
  have htot : ∑ r, p r * ∑ s, P s = 1 := by rw [hP1, ← Finset.sum_mul, hp1, one_mul]
  have hmsum : ∑ r, p r * ∑ s, P s * m r s ≤ 2 * ϵ := by
    have h1 : ∑ r, p r * ∑ s, P s * (m r s / 2) ≤ ∑ r, p r * ∑ s, P s * (1 - B r s) := by
      apply Finset.sum_le_sum; intro r _
      apply mul_le_mul_of_nonneg_left _ (hp0 r)
      apply Finset.sum_le_sum; intro s _
      exact mul_le_mul_of_nonneg_left (hBm r s) (hP0 s)
    have h2 : ∑ r, p r * ∑ s, P s * (1 - B r s) = 1 - ∑ r, p r * ∑ s, P s * B r s := by
      have : ∀ r, p r * ∑ s, P s * (1 - B r s) = p r * ∑ s, P s - p r * ∑ s, P s * B r s := by
        intro r; rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1
        refine Finset.sum_congr rfl (fun s _ => by ring)
      simp_rw [this]
      rw [Finset.sum_sub_distrib, htot]
    have h3 : ∑ r, p r * ∑ s, P s * (m r s / 2) = (∑ r, p r * ∑ s, P s * m r s) / 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [mul_div_assoc, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl (fun s _ => by ring)
    linarith
  have hdsum : ∑ r, p r * ∑ s, P s * (d r s : ℝ) ≤ (1 / x + K) * (2 * ϵ) := by
    have h1 : ∑ r, p r * ∑ s, P s * (d r s : ℝ) ≤ ∑ r, p r * ∑ s, P s * (m r s * (1 / x + K)) := by
      apply Finset.sum_le_sum; intro r _
      apply mul_le_mul_of_nonneg_left _ (hp0 r)
      apply Finset.sum_le_sum; intro s _
      exact mul_le_mul_of_nonneg_left (hdm r s) (hP0 s)
    have h2 : ∑ r, p r * ∑ s, P s * (m r s * (1 / x + K)) = (1 / x + K) * ∑ r, p r * ∑ s, P s * m r s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun s _ => by ring)
    have hxk : 0 ≤ 1 / x + K := by positivity
    rw [h2] at h1
    nlinarith
  have hQ : ∑ r, p r * ∑ s, P s * ((K : ℝ) - d r s) ≤ Q := by
    have h1 : ∑ r, p r * ∑ s, P s * ((K : ℝ) - d r s) ≤ ∑ r, p r * ∑ s, P s * (Q : ℝ) := by
      apply Finset.sum_le_sum; intro r _
      apply mul_le_mul_of_nonneg_left _ (hp0 r)
      apply Finset.sum_le_sum; intro s _
      exact mul_le_mul_of_nonneg_left (hKd r s) (hP0 s)
    have h2 : ∑ r, p r * ∑ s, P s * (Q : ℝ) = Q := by
      have e : ∑ s, P s * (Q : ℝ) = Q := by rw [← Finset.sum_mul, hP1, one_mul]
      rw [e, ← Finset.sum_mul, hp1, one_mul]
    linarith
  have hsplit : ∑ r, p r * ∑ s, P s * ((K : ℝ) - d r s) = K - ∑ r, p r * ∑ s, P s * (d r s : ℝ) := by
    have : ∀ r, p r * ∑ s, P s * ((K : ℝ) - d r s) = (K : ℝ) * (p r * ∑ s, P s) - p r * ∑ s, P s * (d r s : ℝ) := by
      intro r
      rw [show (∑ s, P s * ((K : ℝ) - d r s)) = (K : ℝ) * ∑ s, P s - ∑ s, P s * (d r s : ℝ) by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl (fun s _ => by ring)]
      ring
    simp_rw [this]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, htot, mul_one]
  have hfinal : (K : ℝ) - (1 / x + K) * (2 * ϵ) ≤ Q := by linarith
  have : (1 - 2 * ϵ) * K - 2 * ϵ / x = (K : ℝ) - (1 / x + K) * (2 * ϵ) := by field_simp; ring
  linarith

end Arith

end L9

namespace L9

theorem ratio_bound (a0 lam ϵ : ℝ) (ha0 : 0 < a0) (hlam : 0 ≤ lam) (hϵ : 0 < ϵ)
    (h : ϵ ≤ a0 ^ 2 + 2 * a0 * lam) : ϵ / a0 ^ 2 ≤ 2 + 16 * lam ^ 2 / ϵ := by
  have ha2 : 0 < a0 ^ 2 := by positivity
  have key : ϵ ^ 2 ≤ 2 * ϵ * a0 ^ 2 + 16 * lam ^ 2 * a0 ^ 2 := by
    rcases le_or_gt ϵ (2 * a0 ^ 2) with h1 | h1
    · nlinarith [sq_nonneg (lam * a0)]
    · have h2 : ϵ < 4 * a0 * lam := by nlinarith
      have h3 : ϵ * ϵ < (4 * a0 * lam) * (4 * a0 * lam) := mul_self_lt_mul_self hϵ.le h2
      nlinarith
  rw [div_le_iff₀ ha2]
  have e : (2 + 16 * lam ^ 2 / ϵ) * a0 ^ 2 = (2 * ϵ * a0 ^ 2 + 16 * lam ^ 2 * a0 ^ 2) / ϵ := by
    field_simp
  rw [e, le_div_iff₀ hϵ]
  nlinarith

end L9

theorem solution :
    ∃ ϵ₀ > (0 : ℝ), ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∃ c₃ > (0 : ℝ),
      ∀ (L : ℕ) (a : Fin L → ℝ), IsHardCoeff a →
      ∀ ϵ : ℝ, 0 < ϵ → ϵ < ϵ₀ → ∀ Kstar : ℕ, IsSplitArgmin a ϵ Kstar →
      ∀ (Q : ℕ) (alg : QueryAlgorithm (Fin L) ℤˣ (Fin L)), alg.MakesAtMost Q →
      (∀ ρ : Op (Fin L), IsDensity ρ →
        ∑ s : Fin L → ℤˣ, signDist a ϵ Kstar s *
          traceDist (conjBy (U1q a s) ρ) (alg.output (signOracle s) ρ) ≤ ϵ) →
      c₂ * (Kstar : ℝ) - c₃ * tailMass a Kstar ^ 2 / ϵ ≤ (Q : ℝ) + c₁ := by
  refine ⟨1 / 4, by norm_num, 40, by norm_num, 1 / 2, by norm_num, 320, by norm_num, ?_⟩
  intro L a ha ϵ hϵ hϵ0 K hK Q alg hQ happ
  have hKL : K ≤ L := hK.1
  have hlam : 0 ≤ tailMass a K := Finset.sum_nonneg (fun i _ => (ha.2.1 i).le)
  have ht : 0 ≤ tailMass a K ^ 2 / ϵ := by positivity
  rcases Nat.eq_zero_or_pos K with hK0 | hK1
  · subst hK0
    have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
    have : (320 : ℝ) * tailMass a 0 ^ 2 / ϵ = 320 * (tailMass a 0 ^ 2 / ϵ) := by ring
    rw [this]
    push_cast
    linarith
  · set i0 : Fin L := ⟨K - 1, by omega⟩ with hi0def
    have hi0 : i0.val + 1 = K := by simp only [hi0def]; omega
    have hcos : ∀ j, 0 ≤ Real.cos (a j) := fun j =>
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [ha.2.1 j, Real.pi_pos], ha.2.2 j⟩
    have hρ := L9.rho0_density (L := L) K
    have h1 := happ (L9.rho0 K) hρ
    have h2 : ∀ s, 1 - ∑ r, alg.p r * L9.fidT K a (alg.tree r) s ≤
        traceDist (conjBy (U1q a s) (L9.rho0 K)) (alg.output (signOracle s) (L9.rho0 K)) := by
      intro s
      rw [L9.conjBy_rho0, ← L9.output_fid]
      have ho := L9.output_props alg (signOracle s) (L9.rho0 K) hρ
      exact L9.fid_le (L9.psiS K a s) (L9.psiS_unit K a s) _ ho.1 ho.2
    have h3 : 1 - ϵ ≤ ∑ s, signDist a ϵ K s * ∑ r, alg.p r * L9.fidT K a (alg.tree r) s := by
      have hle : ∑ s, signDist a ϵ K s * (1 - ∑ r, alg.p r * L9.fidT K a (alg.tree r) s) ≤ ϵ :=
        le_trans (Finset.sum_le_sum (fun s _ =>
          mul_le_mul_of_nonneg_left (h2 s) (L9.signDist_nonneg a ha.2.1 ϵ K s))) h1
      have e : ∑ s, signDist a ϵ K s * (1 - ∑ r, alg.p r * L9.fidT K a (alg.tree r) s) =
          1 - ∑ s, signDist a ϵ K s * ∑ r, alg.p r * L9.fidT K a (alg.tree r) s := by
        simp_rw [mul_sub, mul_one]
        rw [Finset.sum_sub_distrib, L9.signDist_sum]
      linarith
    have h4 : ∀ r, ∑ s, signDist a ϵ K s * L9.fidT K a (alg.tree r) s ≤
        ∑ s, signDist a ϵ K s * L9.Bv K a (fun _ => none) (L9.qset (alg.tree r) s) := by
      intro r
      have := L9.tree_bound K a ha.2.1 hcos ϵ (alg.tree r) (fun _ => none)
      simp_rw [L9.wR_none] at this
      exact this
    have h5 : 1 - ϵ ≤ ∑ r, alg.p r * ∑ s, signDist a ϵ K s *
        L9.Bv K a (fun _ => none) (L9.qset (alg.tree r) s) := by
      have e : ∑ s, signDist a ϵ K s * ∑ r, alg.p r * L9.fidT K a (alg.tree r) s =
          ∑ r, alg.p r * ∑ s, signDist a ϵ K s * L9.fidT K a (alg.tree r) s := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => by ring))
      have hle : ∑ r, alg.p r * ∑ s, signDist a ϵ K s * L9.fidT K a (alg.tree r) s ≤
          ∑ r, alg.p r * ∑ s, signDist a ϵ K s * L9.Bv K a (fun _ => none) (L9.qset (alg.tree r) s) :=
        Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left (h4 r) (alg.nonneg r))
      linarith
    set x := (1 - Real.cos (a i0)) / 2 with hx
    have ha0 := ha.2.1 i0
    have hxl := L9.x_lower (a i0) ha0.le (ha.2.2 i0)
    have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hxl
    have hx1 : x ≤ 1 := by rw [hx]; linarith [Real.neg_one_le_cos (a i0)]
    have h6 := L9.main_ineq K hKL x hx0 hx1 ϵ Q alg.k alg.p alg.nonneg alg.sum_eq_one (signDist a ϵ K)
      (L9.signDist_nonneg a ha.2.1 ϵ K) (L9.signDist_sum a ϵ K) (fun r s => L9.qset (alg.tree r) s)
      (fun r s => L9.qset_card (alg.tree r) s Q (hQ r))
      (fun r s => L9.Bv K a (fun _ => none) (L9.qset (alg.tree r) s))
      (fun r s => L9.Bv_le K a ha i0 hi0 _) h5
    have hpi0 := Real.pi_pos
    have h7 : 2 * ϵ / x ≤ 2 * Real.pi ^ 2 * (ϵ / a i0 ^ 2) := by
      have hle : 2 * ϵ / x ≤ 2 * ϵ / (a i0 ^ 2 / Real.pi ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hxl
      have e : 2 * ϵ / (a i0 ^ 2 / Real.pi ^ 2) = 2 * Real.pi ^ 2 * (ϵ / a i0 ^ 2) := by
        field_simp
      linarith
    have h8 := (HamSimOptLB.lemma_5 L a ha.1 ha.2.1 ϵ hϵ K hK).2 i0 hi0
    have h9 := L9.ratio_bound (a i0) (tailMass a K) ϵ ha0 hlam hϵ h8
    have hpi : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_lt_d2]
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have e320 : (320 : ℝ) * tailMass a K ^ 2 / ϵ = 320 * (tailMass a K ^ 2 / ϵ) := by ring
    have e16 : 16 * tailMass a K ^ 2 / ϵ = 16 * (tailMass a K ^ 2 / ϵ) := by ring
    rw [e16] at h9
    rw [e320]
    have hr0 : 0 ≤ ϵ / a i0 ^ 2 := by positivity
    have hA : 2 * Real.pi ^ 2 * (ϵ / a i0 ^ 2) ≤ 2 * Real.pi ^ 2 * (2 + 16 * (tailMass a K ^ 2 / ϵ)) :=
      mul_le_mul_of_nonneg_left h9 (by positivity)
    have hB : 2 * Real.pi ^ 2 * (2 + 16 * (tailMass a K ^ 2 / ϵ)) ≤ 40 + 320 * (tailMass a K ^ 2 / ϵ) := by
      nlinarith
    have hC : (1 / 2 : ℝ) * K ≤ (1 - 2 * ϵ) * K := by nlinarith
    linarith
