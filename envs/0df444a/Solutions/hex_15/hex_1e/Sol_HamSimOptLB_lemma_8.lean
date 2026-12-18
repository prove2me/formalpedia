-- Prove2me | solution 1 for HamSimOptLB.lemma_8
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:27:02.256421+00:00
-- url     : https://prove2.me/submissions/668a68ef-aa30-4195-9f3a-e5d2ce3ee717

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

namespace L8
open L9

section GHZ
variable {L : ℕ}

def tvec (K : ℕ) : Fin L → Fin 2 := fun j => if K ≤ j.val then 1 else 0

noncomputable def theta (a : Fin L → ℝ) (K : ℕ) (s : Fin L → ℤˣ) : ℝ :=
  ∑ j, (if K ≤ j.val then (((s j : ℤ) : ℝ) * a j) else 0)

noncomputable def rr : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

noncomputable def ghz (K : ℕ) : (Fin L → Fin 2) → ℂ :=
  rr • (Pi.single 0 1 + (1 : ℂ) • Pi.single (tvec K) 1)

noncomputable def psiG (a : Fin L → ℝ) (K : ℕ) (s : Fin L → ℤˣ) : (Fin L → Fin 2) → ℂ :=
  rr • (Pi.single 0 1 + Complex.exp (-(Complex.I * (theta a K s : ℂ))) • Pi.single (tvec K) 1)

theorem tvec_ne (K : ℕ) (hK : K < L) : tvec (L := L) K ≠ 0 := by
  intro h
  have := congrFun h ⟨K, hK⟩
  simp [tvec] at this

theorem rr_sq : star rr * rr = 1 / 2 := by
  have := sqrt2_inv_sq; rw [mul_comm] at this; exact this

theorem two_point {X : Type} [Fintype X] [DecidableEq X] (p q : X) (c d : ℂ) (σ : Matrix X X ℂ) :
    (Matrix.vecMulVec (c • (Pi.single p 1 + d • Pi.single q 1))
        (star (c • (Pi.single p 1 + d • Pi.single q 1))) * σ).trace
      = star c * c * (σ p p + star d * σ q p + d * σ p q + star d * d * σ q q) := by
  rw [Matrix.vecMulVec_mul, Matrix.trace_vecMulVec]
  simp [Matrix.add_vecMul, Matrix.smul_vecMul, dotProduct_add, add_dotProduct, star_smul]
  ring

theorem two_point_unit {X : Type} [Fintype X] [DecidableEq X] (p q : X) (hpq : p ≠ q) (c d : ℂ) :
    star (c • (Pi.single p 1 + d • Pi.single q 1)) ⬝ᵥ (c • (Pi.single p 1 + d • Pi.single q 1)) =
      star c * c * (1 + star d * d) := by
  have h := two_point p q c d (1 : Matrix X X ℂ)
  rw [Matrix.mul_one, Matrix.trace_vecMulVec, dotProduct_comm] at h
  rw [h]
  simp [Matrix.one_apply, hpq, Ne.symm hpq]

theorem U1q_mulVec_ghz (a : Fin L → ℝ) (K : ℕ) (hK : K < L) (s : Fin L → ℤˣ) :
    U1q a s *ᵥ ghz K = psiG a K s := by
  have hT := tvec_ne (L := L) K hK
  ext x
  rw [U1q_diag, Matrix.mulVec_diagonal]
  unfold ghz psiG
  simp only [Pi.smul_apply, Pi.add_apply, Pi.single_apply, smul_eq_mul, one_mul]
  by_cases hx0 : x = 0
  · subst hx0
    have : ∀ j : Fin L, ind1 j (0 : Fin L → Fin 2) = 0 := fun j => by simp [ind1]
    simp [this, Ne.symm hT]
  · by_cases hxT : x = tvec K
    · subst hxT
      have hsum : ∑ j, ((((s j : ℤ) : ℝ) * a j : ℝ) : ℂ) * ind1 j (tvec (L := L) K) = ((theta a K s : ℝ) : ℂ) := by
        unfold theta; push_cast
        refine Finset.sum_congr rfl (fun j _ => ?_)
        unfold ind1 tvec
        by_cases hj : K ≤ j.val <;> simp [hj]
      rw [hsum]
      simp [hT]
      ring
    · simp [hx0, hxT]

theorem conjBy_ghz (a : Fin L → ℝ) (K : ℕ) (hK : K < L) (s : Fin L → ℤˣ) :
    conjBy (U1q a s) (Matrix.vecMulVec (ghz (L := L) K) (star (ghz K))) =
      Matrix.vecMulVec (psiG a K s) (star (psiG a K s)) := by
  unfold conjBy
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, U1q_mulVec_ghz a K hK, ← Matrix.star_mulVec,
    U1q_mulVec_ghz a K hK]

theorem exp_unit (t : ℝ) : star (Complex.exp (-(Complex.I * (t : ℂ)))) * Complex.exp (-(Complex.I * (t : ℂ))) = 1 := by
  rw [conj_exp_neg_I, ← Complex.exp_add]; simp

theorem ghz_unit (K : ℕ) (hK : K < L) : star (ghz (L := L) K) ⬝ᵥ ghz K = 1 := by
  unfold ghz
  rw [two_point_unit _ _ (Ne.symm (tvec_ne K hK)), rr_sq]; simp; norm_num

theorem psiG_unit (a : Fin L → ℝ) (K : ℕ) (hK : K < L) (s : Fin L → ℤˣ) :
    star (psiG a K s) ⬝ᵥ psiG a K s = 1 := by
  unfold psiG
  rw [two_point_unit _ _ (Ne.symm (tvec_ne K hK)), rr_sq, exp_unit]; norm_num

theorem rhoG_density (K : ℕ) (hK : K < L) :
    IsDensity (Matrix.vecMulVec (ghz (L := L) K) (star (ghz K))) := by
  refine ⟨Matrix.posSemidef_vecMulVec_self_star _, ?_⟩
  rw [Matrix.trace_vecMulVec, dotProduct_comm, ghz_unit K hK]

theorem fidG (a : Fin L → ℝ) (K : ℕ) (s : Fin L → ℤˣ) (σ : Op (Fin L)) :
    (Matrix.vecMulVec (psiG a K s) (star (psiG a K s)) * σ).trace =
      (1 / 2 : ℂ) * (σ 0 0 + star (Complex.exp (-(Complex.I * (theta a K s : ℂ)))) * σ (tvec K) 0 +
        Complex.exp (-(Complex.I * (theta a K s : ℂ))) * σ 0 (tvec K) + σ (tvec K) (tvec K)) := by
  unfold psiG
  rw [two_point, rr_sq, exp_unit, one_mul]

end GHZ

end L8

namespace L8
open L9

section Leaf
variable {L : ℕ}

theorem psd_minor {X : Type} [Fintype X] [DecidableEq X] (σ : Matrix X X ℂ) (hσ : σ.PosSemidef) (p q : X) :
    ‖σ q p‖ ^ 2 ≤ (σ p p).re * (σ q q).re := by
  have h := (hσ.submatrix ![p, q]).det_nonneg
  rw [Matrix.det_fin_two] at h
  simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
  have hH := hσ.1
  have hpq : σ p q = star (σ q p) := by
    have := congrFun (congrFun hH.eq p) q
    rw [Matrix.conjTranspose_apply] at this
    exact this.symm
  have hpp : (σ p p).im = 0 := by
    have := congrFun (congrFun hH.eq p) p
    rw [Matrix.conjTranspose_apply] at this
    have h2 := congrArg Complex.im this
    simp at h2; linarith
  have hqq : (σ q q).im = 0 := by
    have := congrFun (congrFun hH.eq q) q
    rw [Matrix.conjTranspose_apply] at this
    have h2 := congrArg Complex.im this
    simp at h2; linarith
  rw [hpq] at h
  have h3 := (Complex.nonneg_iff.mp h).1
  simp only [Complex.sub_re, Complex.mul_re, hpp, hqq, mul_zero, sub_zero] at h3
  have h4 : (star (σ q p) * σ q p).re = ‖σ q p‖ ^ 2 := by
    rw [Complex.star_def, Complex.conj_mul']; norm_cast
  have h5 : (star (σ q p) * σ q p).re = (star (σ q p)).re * (σ q p).re - (star (σ q p)).im * (σ q p).im := by
    rw [Complex.mul_re]
  rw [← h5, h4] at h3
  linarith

theorem diag_pair_le {X : Type} [Fintype X] [DecidableEq X] (σ : Matrix X X ℂ) (hσ : σ.PosSemidef)
    (hσ1 : σ.trace = 1) (p q : X) (hpq : p ≠ q) : (σ p p).re + (σ q q).re ≤ 1 := by
  have h1 := congrArg Complex.re hσ1
  simp only [Matrix.trace, Matrix.diag, Complex.re_sum, Complex.one_re] at h1
  have hnn : ∀ x, 0 ≤ (σ x x).re := fun x => (Complex.nonneg_iff.mp (hσ.diag_nonneg (i := x))).1
  have h2 : ∑ x ∈ ({p, q} : Finset X), (σ x x).re ≤ ∑ x, (σ x x).re :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => hnn x)
  rw [Finset.sum_pair hpq] at h2
  linarith

theorem leaf_ineqG (K : ℕ) (hK : K < L) (σ : Op (Fin L)) (hσ : σ.PosSemidef) (hσ1 : σ.trace = 1)
    {ι : Type} [Fintype ι] (ws : ι → ℝ) (hws : ∀ i, 0 ≤ ws i) (θ : ι → ℝ) :
    ((∑ i, ws i) - ‖∑ i, ((ws i : ℝ) : ℂ) * Complex.exp (Complex.I * (θ i : ℂ))‖) / 2 ≤
      ∑ i, ws i * (1 - ((1 / 2 : ℂ) * (σ 0 0 + star (Complex.exp (-(Complex.I * (θ i : ℂ)))) * σ (tvec K) 0 +
        Complex.exp (-(Complex.I * (θ i : ℂ))) * σ 0 (tvec K) + σ (tvec K) (tvec K))).re) := by
  set T := tvec (L := L) K with hTdef
  have hT : (0 : Fin L → Fin 2) ≠ T := Ne.symm (tvec_ne K hK)
  set A := (σ 0 0).re
  set B := (σ T T).re
  set γ := σ T 0
  have hH := hσ.1
  have h0T : σ 0 T = star γ := by
    have := congrFun (congrFun hH.eq 0) T
    rw [Matrix.conjTranspose_apply] at this
    exact this.symm
  have him0 : (σ 0 0).im = 0 := by
    have := congrFun (congrFun hH.eq 0) 0
    rw [Matrix.conjTranspose_apply] at this
    have h2 := congrArg Complex.im this
    simp at h2; linarith
  have himT : (σ T T).im = 0 := by
    have := congrFun (congrFun hH.eq T) T
    rw [Matrix.conjTranspose_apply] at this
    have h2 := congrArg Complex.im this
    simp at h2; linarith
  have hA0 : 0 ≤ A := (Complex.nonneg_iff.mp (hσ.diag_nonneg (i := 0))).1
  have hB0 : 0 ≤ B := (Complex.nonneg_iff.mp (hσ.diag_nonneg (i := T))).1
  have hAB : A + B ≤ 1 := diag_pair_le σ hσ hσ1 0 T hT
  have hγ : ‖γ‖ ^ 2 ≤ A * B := psd_minor σ hσ 0 T
  set τ := (A + B) / 2 with hτ
  have hγτ : ‖γ‖ ≤ τ := by
    have h1 : ‖γ‖ ^ 2 ≤ τ ^ 2 := by nlinarith [sq_nonneg (A - B)]
    have h2 : 0 ≤ τ := by linarith
    by_contra hc
    push Not at hc
    nlinarith [norm_nonneg γ]
  -- each term
  have hterm : ∀ i, ((1 / 2 : ℂ) * (σ 0 0 + star (Complex.exp (-(Complex.I * (θ i : ℂ)))) * γ +
      Complex.exp (-(Complex.I * (θ i : ℂ))) * σ 0 T + σ T T)).re =
      τ + (Complex.exp (Complex.I * (θ i : ℂ)) * γ).re := by
    intro i
    rw [h0T, conj_exp_neg_I]
    have e1 : Complex.exp (-(Complex.I * (θ i : ℂ))) * star γ = star (Complex.exp (Complex.I * (θ i : ℂ)) * γ) := by
      rw [star_mul', conj_exp_I, mul_comm]
    rw [e1]
    simp only [Complex.mul_re, Complex.add_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    simp only [hτ, A, B]
    have h12re : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
    have h12im : (1 / 2 : ℂ).im = 0 := by norm_num
    rw [h12re, h12im]
    ring
  simp_rw [hterm]
  -- Σ ws (1 - τ - Re(e γ)) = W (1-τ) - Re(γ Ψ)
  set Ψ := ∑ i, ((ws i : ℝ) : ℂ) * Complex.exp (Complex.I * (θ i : ℂ)) with hΨ
  have hsum : ∑ i, ws i * (1 - (τ + (Complex.exp (Complex.I * (θ i : ℂ)) * γ).re)) =
      (∑ i, ws i) * (1 - τ) - (γ * Ψ).re := by
    rw [hΨ, Finset.mul_sum, Complex.re_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [show γ * (((ws i : ℝ) : ℂ) * Complex.exp (Complex.I * (θ i : ℂ))) =
      ((ws i : ℝ) : ℂ) * (Complex.exp (Complex.I * (θ i : ℂ)) * γ) by ring, Complex.re_ofReal_mul]
    ring
  rw [hsum]
  have hre : (γ * Ψ).re ≤ τ * ‖Ψ‖ := by
    calc (γ * Ψ).re ≤ ‖γ * Ψ‖ := Complex.re_le_norm _
      _ = ‖γ‖ * ‖Ψ‖ := norm_mul _ _
      _ ≤ τ * ‖Ψ‖ := mul_le_mul_of_nonneg_right hγτ (norm_nonneg _)
  have hW : 0 ≤ ∑ i, ws i := Finset.sum_nonneg (fun i _ => hws i)
  have hτ2 : τ ≤ 1 / 2 := by linarith
  nlinarith [norm_nonneg Ψ]

end Leaf

end L8

namespace L8
open L9

section Prod
variable {L : ℕ}

/-- Cylinder weight under the biased product measure `P_ν / 2`. -/
noncomputable def wν (a : Fin L → ℝ) (ϵ : ℝ) (K : ℕ) (ν : ℤˣ) (v : Fin L → Option ℤˣ) : ℝ :=
  (1 / 2) * ∏ j, ∑ σ : ℤˣ, biasedSignProb a ϵ K ν j σ * cylR (v j) σ

noncomputable def zv (a : Fin L → ℝ) (ϵ : ℝ) (K : ℕ) (v : Fin L → Option ℤˣ) : ℂ :=
  ∏ j, (if K ≤ j.val ∧ v j = none then
    ((Real.cos (a j) : ℝ) : ℂ) + Complex.I * ((signBias a ϵ K * Real.sin (a j) : ℝ) : ℂ) else 1)

noncomputable def phv (a : Fin L → ℝ) (K : ℕ) (v : Fin L → Option ℤˣ) : ℂ :=
  ∏ j, (if K ≤ j.val then (v j).elim 1 (fun τ => Complex.exp (Complex.I * ((((τ : ℤ) : ℝ) * a j : ℝ) : ℂ)))
    else 1)

theorem sum_wR (a : Fin L → ℝ) (ϵ : ℝ) (K : ℕ) (v : Fin L → Option ℤˣ) :
    ∑ s, wR a ϵ K v s = wν a ϵ K 1 v + wν a ϵ K (-1) v := by
  unfold wR wν signDist
  have hp : ∀ ν : ℤˣ, ∑ s : Fin L → ℤˣ, ∏ j, (biasedSignProb a ϵ K ν j (s j) * cylR (v j) (s j)) =
      ∏ j, ∑ σ : ℤˣ, biasedSignProb a ϵ K ν j σ * cylR (v j) σ := fun ν =>
    (Fintype.prod_sum (fun j σ => biasedSignProb a ϵ K ν j σ * cylR (v j) σ)).symm
  rw [← hp 1, ← hp (-1), Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  ring

theorem exp_theta (a : Fin L → ℝ) (K : ℕ) (s : Fin L → ℤˣ) :
    Complex.exp (Complex.I * (theta a K s : ℂ)) =
      ∏ j, Complex.exp (Complex.I * (((if K ≤ j.val then (((s j : ℤ) : ℝ) * a j) else 0 : ℝ)) : ℂ)) := by
  unfold theta
  rw [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]

theorem factor_exp (a : Fin L → ℝ) (ϵ : ℝ) (K : ℕ) (v : Fin L → Option ℤˣ) (ν : ℤˣ) (hν : ν = 1 ∨ ν = -1)
    (j : Fin L) :
    ∑ σ : ℤˣ, ((biasedSignProb a ϵ K ν j σ * cylR (v j) σ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((if K ≤ j.val then (((σ : ℤ) : ℝ) * a j) else 0 : ℝ)) : ℂ)) =
      ((∑ σ : ℤˣ, biasedSignProb a ϵ K ν j σ * cylR (v j) σ : ℝ) : ℂ) *
        (if K ≤ j.val then (v j).elim 1 (fun τ => Complex.exp (Complex.I * ((((τ : ℤ) : ℝ) * a j : ℝ) : ℂ)))
          else 1) *
        (if K ≤ j.val ∧ v j = none then
          ((Real.cos (a j) : ℝ) : ℂ) + Complex.I * (((((ν : ℤ) : ℝ) * signBias a ϵ K) * Real.sin (a j) : ℝ) : ℂ)
          else 1) := by
  by_cases hj : K ≤ j.val
  · have hjK : ¬ j.val < K := by omega
    have e1 : Complex.exp (Complex.I * ((a j : ℝ) : ℂ)) = Complex.cos ((a j : ℝ) : ℂ) + Complex.sin ((a j : ℝ) : ℂ) * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I]
    have e2 : Complex.exp (-(Complex.I * ((a j : ℝ) : ℂ))) = Complex.cos ((a j : ℝ) : ℂ) - Complex.sin ((a j : ℝ) : ℂ) * Complex.I := by
      rw [show -(Complex.I * ((a j : ℝ) : ℂ)) = (-((a j : ℝ) : ℂ)) * Complex.I by ring, Complex.exp_mul_I,
        Complex.cos_neg, Complex.sin_neg]; ring
    rcases hv : v j with _ | τ
    · -- free tail coordinate
      simp only [hj, hv, if_true, and_self, Option.elim_none, mul_one]
      rw [sum_units, sum_units]
      unfold biasedSignProb cylR
      simp only [if_neg hjK, Option.elim_none, mul_one]
      rcases hν with h | h <;> subst h <;> push_cast <;> simp <;> rw [e1, e2] <;> ring
    · simp only [hj, hv, if_true, Option.elim_some, Option.some_ne_none, and_false, if_false, mul_one]
      have hc : ∀ σ, cylR (some τ) σ = if σ = τ then 1 else 0 := fun σ => rfl
      rw [Finset.sum_eq_single τ (fun σ _ hσ => by simp [hc, hσ]) (fun h => absurd (Finset.mem_univ τ) h),
        Finset.sum_eq_single τ (fun σ _ hσ => by simp [hc, hσ]) (fun h => absurd (Finset.mem_univ τ) h)]
  · simp only [hj, if_false, false_and, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    push_cast; rfl

end Prod

end L8

namespace L8
open L9

section Psi
variable {L : ℕ}

theorem psi_formula (a : Fin L → ℝ) (ϵ : ℝ) (K : ℕ) (v : Fin L → Option ℤˣ) :
    ∑ s, ((wR a ϵ K v s : ℝ) : ℂ) * Complex.exp (Complex.I * (theta a K s : ℂ)) =
      phv a K v * (((wν a ϵ K 1 v : ℝ) : ℂ) * zv a ϵ K v +
        ((wν a ϵ K (-1) v : ℝ) : ℂ) * (starRingEnd ℂ) (zv a ϵ K v)) := by
  set E : Fin L → ℤˣ → ℂ := fun j σ =>
    Complex.exp (Complex.I * (((if K ≤ j.val then (((σ : ℤ) : ℝ) * a j) else 0 : ℝ)) : ℂ)) with hE
  have hsummand : ∀ s : Fin L → ℤˣ, ((wR a ϵ K v s : ℝ) : ℂ) * Complex.exp (Complex.I * (theta a K s : ℂ)) =
      (1 / 2 : ℂ) * (∏ j, (((biasedSignProb a ϵ K 1 j (s j) * cylR (v j) (s j) : ℝ) : ℂ) * E j (s j)) +
        ∏ j, (((biasedSignProb a ϵ K (-1) j (s j) * cylR (v j) (s j) : ℝ) : ℂ) * E j (s j))) := by
    intro s
    rw [exp_theta]
    unfold wR signDist
    push_cast
    simp only [Finset.prod_mul_distrib, hE]
    ring
  simp_rw [hsummand]
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have hp : ∀ ν : ℤˣ, ∑ s : Fin L → ℤˣ, ∏ j, (((biasedSignProb a ϵ K ν j (s j) * cylR (v j) (s j) : ℝ) : ℂ) * E j (s j)) =
      ∏ j, ∑ σ : ℤˣ, (((biasedSignProb a ϵ K ν j σ * cylR (v j) σ : ℝ) : ℂ) * E j σ) := fun ν =>
    (Fintype.prod_sum (fun j σ => (((biasedSignProb a ϵ K ν j σ * cylR (v j) σ : ℝ) : ℂ) * E j σ))).symm
  rw [hp 1, hp (-1)]
  simp only [hE]
  simp_rw [factor_exp a ϵ K v 1 (Or.inl rfl), factor_exp a ϵ K v (-1) (Or.inr rfl)]
  simp only [Finset.prod_mul_distrib]
  have hz1 : ∏ j : Fin L, (if K ≤ j.val ∧ v j = none then
      ((Real.cos (a j) : ℝ) : ℂ) + Complex.I * (((((1 : ℤˣ) : ℤ) : ℝ) * signBias a ϵ K * Real.sin (a j) : ℝ) : ℂ)
      else 1) = zv a ϵ K v := by
    unfold zv; refine Finset.prod_congr rfl (fun j _ => ?_); simp
  have hz2 : ∏ j : Fin L, (if K ≤ j.val ∧ v j = none then
      ((Real.cos (a j) : ℝ) : ℂ) + Complex.I * (((((-1 : ℤˣ) : ℤ) : ℝ) * signBias a ϵ K * Real.sin (a j) : ℝ) : ℂ)
      else 1) = (starRingEnd ℂ) (zv a ϵ K v) := by
    unfold zv; rw [map_prod]; refine Finset.prod_congr rfl (fun j _ => ?_)
    split_ifs
    · simp only [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, Units.val_neg, Units.val_one,
        Int.cast_neg, Int.cast_one]
      push_cast; ring
    · simp
  rw [hz1, hz2]
  unfold wν phv
  push_cast
  ring

theorem norm_phv (a : Fin L → ℝ) (K : ℕ) (v : Fin L → Option ℤˣ) : ‖phv a K v‖ = 1 := by
  unfold phv
  rw [norm_prod]
  refine Finset.prod_eq_one (fun j _ => ?_)
  split_ifs
  · rcases v j with _ | τ
    · simp
    · simp only [Option.elim_some]
      rw [Complex.norm_exp]; simp
  · simp

theorem norm_zv_le (a : Fin L → ℝ) (ϵ : ℝ) (K : ℕ) (v : Fin L → Option ℤˣ)
    (hη : |signBias a ϵ K| ≤ 1) : ‖zv a ϵ K v‖ ≤ 1 := by
  unfold zv
  rw [norm_prod]
  refine Finset.prod_le_one (fun j _ => norm_nonneg _) (fun j _ => ?_)
  split_ifs
  · have h1 : ‖((Real.cos (a j) : ℝ) : ℂ) + Complex.I * ((signBias a ϵ K * Real.sin (a j) : ℝ) : ℂ)‖ ^ 2 =
        Real.cos (a j) ^ 2 + (signBias a ϵ K * Real.sin (a j)) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]; ring
    have h2 : Real.cos (a j) ^ 2 + (signBias a ϵ K * Real.sin (a j)) ^ 2 ≤ 1 := by
      have := Real.sin_sq_add_cos_sq (a j)
      have h3 : (signBias a ϵ K) ^ 2 ≤ 1 := by
        have := sq_abs (signBias a ϵ K); nlinarith [abs_nonneg (signBias a ϵ K)]
      nlinarith [sq_nonneg (Real.sin (a j))]
    by_contra hc
    push Not at hc
    nlinarith [norm_nonneg (((Real.cos (a j) : ℝ) : ℂ) + Complex.I * ((signBias a ϵ K * Real.sin (a j) : ℝ) : ℂ))]
  · simp

theorem norm_mix (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : 0 < p + q) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖(p : ℂ) * z + (q : ℂ) * (starRingEnd ℂ) z‖ ≤ (p + q) - 2 * p * q * z.im ^ 2 / (p + q) := by
  set w := (p : ℂ) * z + (q : ℂ) * (starRingEnd ℂ) z with hw
  have hwre : w.re = (p + q) * z.re := by rw [hw]; simp; ring
  have hwim : w.im = (p - q) * z.im := by rw [hw]; simp; ring
  have hn : ‖w‖ ^ 2 = ((p + q) * z.re) ^ 2 + ((p - q) * z.im) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hwre, hwim]; ring
  have hz2 : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    have : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    nlinarith [norm_nonneg z]
  set W := p + q
  set t := 2 * p * q * z.im ^ 2 / W with ht
  have hy2 : z.im ^ 2 ≤ 1 := by nlinarith [sq_nonneg z.re]
  have htW : t ≤ W / 2 := by
    rw [ht, div_le_iff₀ hpq]
    nlinarith [sq_nonneg (p - q), sq_nonneg z.im, mul_nonneg hp hq]
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have hWt : t * W = 2 * p * q * z.im ^ 2 := by rw [ht]; field_simp
  have hsq : ‖w‖ ^ 2 ≤ (W - t) ^ 2 := by
    rw [hn]
    have e1 : (W - t) ^ 2 = W ^ 2 - 2 * (t * W) + t ^ 2 := by ring
    have e2 : (W * z.re) ^ 2 + ((p - q) * z.im) ^ 2 = W ^ 2 * (z.re ^ 2 + z.im ^ 2) - 4 * p * q * z.im ^ 2 := by
      simp only [W]; ring
    rw [e1, e2, hWt]
    nlinarith [sq_nonneg t, mul_nonneg (sq_nonneg W) (sub_nonneg.mpr hz2)]
  by_contra hc
  push Not at hc
  nlinarith [norm_nonneg w]

end Psi

end L8

namespace L8
open L9

section Zbound
variable {L : ℕ}

theorem prod_diff {ι : Type} [DecidableEq ι] (S : Finset ι) (u w : ι → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1)
    (hw : ∀ i, ‖w i‖ ≤ 1) : ‖∏ i ∈ S, u i - ∏ i ∈ S, w i‖ ≤ ∑ i ∈ S, ‖u i - w i‖ := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have hU : ‖∏ i ∈ S, u i‖ ≤ 1 := by rw [norm_prod]; exact Finset.prod_le_one (fun i _ => norm_nonneg _) (fun i _ => hu i)
    calc ‖u j * ∏ i ∈ S, u i - w j * ∏ i ∈ S, w i‖
        = ‖(u j - w j) * ∏ i ∈ S, u i + w j * (∏ i ∈ S, u i - ∏ i ∈ S, w i)‖ := by ring_nf
      _ ≤ ‖(u j - w j) * ∏ i ∈ S, u i‖ + ‖w j * (∏ i ∈ S, u i - ∏ i ∈ S, w i)‖ := norm_add_le _ _
      _ = ‖u j - w j‖ * ‖∏ i ∈ S, u i‖ + ‖w j‖ * ‖∏ i ∈ S, u i - ∏ i ∈ S, w i‖ := by rw [norm_mul, norm_mul]
      _ ≤ ‖u j - w j‖ * 1 + 1 * ∑ i ∈ S, ‖u i - w i‖ := by
          gcongr
          · exact hw j
      _ = ‖u j - w j‖ + ∑ i ∈ S, ‖u i - w i‖ := by ring

theorem factor_close (x η : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    ‖(((Real.cos x : ℝ) : ℂ) + Complex.I * ((η * Real.sin x : ℝ) : ℂ)) - Complex.exp (Complex.I * ((η * x : ℝ) : ℂ))‖ ≤ x ^ 2 := by
  have he : Complex.exp (Complex.I * ((η * x : ℝ) : ℂ)) = ((Real.cos (η * x) : ℝ) : ℂ) + Complex.I * ((Real.sin (η * x) : ℝ) : ℂ) := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  rw [he]
  have e : (((Real.cos x : ℝ) : ℂ) + Complex.I * ((η * Real.sin x : ℝ) : ℂ)) -
      (((Real.cos (η * x) : ℝ) : ℂ) + Complex.I * ((Real.sin (η * x) : ℝ) : ℂ)) =
      ((Real.cos x - Real.cos (η * x) : ℝ) : ℂ) + Complex.I * ((η * Real.sin x - Real.sin (η * x) : ℝ) : ℂ) := by
    push_cast; ring
  rw [e]
  have hnorm : ‖((Real.cos x - Real.cos (η * x) : ℝ) : ℂ) + Complex.I * ((η * Real.sin x - Real.sin (η * x) : ℝ) : ℂ)‖ ≤
      |Real.cos x - Real.cos (η * x)| + |η * Real.sin x - Real.sin (η * x)| := by
    refine le_trans (norm_add_le _ _) ?_
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have hηx0 : 0 ≤ η * x := mul_nonneg hη0 hx0
  have hηx : η * x ≤ x := by nlinarith
  -- cos part
  have hc1 := Real.one_sub_sq_div_two_le_cos (x := x)
  have hc2 := Real.one_sub_sq_div_two_le_cos (x := η * x)
  have hc3 := Real.cos_le_one x
  have hc4 := Real.cos_le_one (η * x)
  have hcos : |Real.cos x - Real.cos (η * x)| ≤ x ^ 2 / 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (η * x), mul_le_mul hηx hηx hηx0 hx0]
  -- sin part
  have hsin : |η * Real.sin x - Real.sin (η * x)| ≤ x ^ 3 / 4 := by
    rcases eq_or_lt_of_le hx0 with h | h
    · subst h; simp
    have hs1 := Real.sin_le hx0
    have hs2 := Real.sin_gt_sub_cube h
    rcases eq_or_lt_of_le hηx0 with h' | h'
    · rw [← h']; simp
      have : η = 0 := by
        rcases eq_or_lt_of_le hη0 with h'' | h''
        · exact h''.symm
        · exfalso; have := mul_pos h'' h; linarith
      rw [this]; simp; positivity
    have hs3 := Real.sin_le hηx0
    have hs4 := Real.sin_gt_sub_cube h'
    have hcube : (η * x) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ hηx0 hηx 3
    rw [abs_le]; constructor <;> nlinarith [mul_le_mul_of_nonneg_left hs1 hη0, mul_le_mul_of_nonneg_left hs2.le hη0,
      pow_nonneg hx0 3, mul_nonneg hη0 (pow_nonneg hx0 3)]
  have hx3 : x ^ 3 ≤ x ^ 2 := by nlinarith [sq_nonneg x]
  linarith

end Zbound

end L8

namespace L8
open L9

section Leaf8
variable {L : ℕ}

def freeT (K : ℕ) (v : Fin L → Option ℤˣ) : Finset (Fin L) :=
  Finset.univ.filter (fun j => K ≤ j.val ∧ v j = none)

theorem im_zv (a : Fin L → ℝ) (ϵ : ℝ) (K : ℕ) (v : Fin L → Option ℤˣ)
    (hη0 : 0 ≤ signBias a ϵ K) (hη1 : signBias a ϵ K ≤ 1)
    (ha : ∀ j : Fin L, K ≤ j.val → 0 ≤ a j ∧ a j ≤ 1) :
    Real.sin (signBias a ϵ K * ∑ j ∈ freeT K v, a j) - ∑ j ∈ freeT K v, a j ^ 2 ≤ (zv a ϵ K v).im := by
  set η := signBias a ϵ K
  have hz : zv a ϵ K v = ∏ j ∈ freeT K v, (((Real.cos (a j) : ℝ) : ℂ) + Complex.I * ((η * Real.sin (a j) : ℝ) : ℂ)) := by
    unfold zv freeT; rw [Finset.prod_filter]
  have he : Complex.exp (Complex.I * ((η * ∑ j ∈ freeT K v, a j : ℝ) : ℂ)) =
      ∏ j ∈ freeT K v, Complex.exp (Complex.I * ((η * a j : ℝ) : ℂ)) := by
    rw [← Complex.exp_sum]; congr 1; push_cast; rw [Finset.mul_sum, Finset.mul_sum]
  have hfree : ∀ j ∈ freeT K v, K ≤ j.val := fun j hj => (Finset.mem_filter.mp hj).2.1
  have hdiff : ‖zv a ϵ K v - Complex.exp (Complex.I * ((η * ∑ j ∈ freeT K v, a j : ℝ) : ℂ))‖ ≤
      ∑ j ∈ freeT K v, a j ^ 2 := by
    rw [hz, he]
    set u : Fin L → ℂ := fun j => if K ≤ j.val then
      (((Real.cos (a j) : ℝ) : ℂ) + Complex.I * ((η * Real.sin (a j) : ℝ) : ℂ)) else 0 with hu
    set w : Fin L → ℂ := fun j => if K ≤ j.val then Complex.exp (Complex.I * ((η * a j : ℝ) : ℂ)) else 0 with hw
    have hu1 : ∀ j, ‖u j‖ ≤ 1 := by
      intro j; simp only [hu]; split_ifs with h
      · have h1 : ‖((Real.cos (a j) : ℝ) : ℂ) + Complex.I * ((η * Real.sin (a j) : ℝ) : ℂ)‖ ^ 2 =
            Real.cos (a j) ^ 2 + (η * Real.sin (a j)) ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]; ring
        have h2 := Real.sin_sq_add_cos_sq (a j)
        have h3 : (η * Real.sin (a j)) ^ 2 ≤ Real.sin (a j) ^ 2 := by
          have hη2 : η ^ 2 ≤ 1 := by nlinarith
          rw [mul_pow]; nlinarith [mul_le_mul_of_nonneg_right hη2 (sq_nonneg (Real.sin (a j)))]
        by_contra hc; push Not at hc
        nlinarith [norm_nonneg (((Real.cos (a j) : ℝ) : ℂ) + Complex.I * ((η * Real.sin (a j) : ℝ) : ℂ))]
      · simp
    have hw1 : ∀ j, ‖w j‖ ≤ 1 := by
      intro j; simp only [hw]; split_ifs
      · rw [Complex.norm_exp]; simp
      · simp
    have e1 : ∏ j ∈ freeT K v, (((Real.cos (a j) : ℝ) : ℂ) + Complex.I * ((η * Real.sin (a j) : ℝ) : ℂ)) =
        ∏ j ∈ freeT K v, u j := Finset.prod_congr rfl (fun j hj => by simp [hu, hfree j hj])
    have e2 : ∏ j ∈ freeT K v, Complex.exp (Complex.I * ((η * a j : ℝ) : ℂ)) = ∏ j ∈ freeT K v, w j :=
      Finset.prod_congr rfl (fun j hj => by simp [hw, hfree j hj])
    rw [e1, e2]
    refine le_trans (prod_diff _ u w hu1 hw1) (Finset.sum_le_sum (fun j hj => ?_))
    simp only [hu, hw, if_pos (hfree j hj)]
    exact factor_close (a j) η (ha j (hfree j hj)).1 (ha j (hfree j hj)).2 hη0 hη1
  have him : (Complex.exp (Complex.I * ((η * ∑ j ∈ freeT K v, a j : ℝ) : ℂ))).im =
      Real.sin (η * ∑ j ∈ freeT K v, a j) := by
    rw [mul_comm, Complex.exp_ofReal_mul_I_im]
  have h3 := Complex.abs_im_le_norm (zv a ϵ K v - Complex.exp (Complex.I * ((η * ∑ j ∈ freeT K v, a j : ℝ) : ℂ)))
  rw [Complex.sub_im, him] at h3
  have h4 := neg_abs_le ((zv a ϵ K v).im - Real.sin (η * ∑ j ∈ freeT K v, a j))
  linarith

theorem wν_nonneg (a : Fin L → ℝ) (hpos : ∀ i, 0 < a i) (ϵ : ℝ) (K : ℕ) (ν : ℤˣ) (v : Fin L → Option ℤˣ) :
    0 ≤ wν a ϵ K ν v := by
  unfold wν
  refine mul_nonneg (by norm_num) (Finset.prod_nonneg (fun j _ => Finset.sum_nonneg (fun σ _ =>
    mul_nonneg (biased_nonneg a hpos ϵ K ν j σ) (cylR_nonneg _ _))))

end Leaf8

end L8

namespace L8
open L9

section Tree8
variable {L : ℕ}

theorem leaf8 (K : ℕ) (hK : K < L) (a : Fin L → ℝ) (hpos : ∀ i, 0 < a i) (ϵ : ℝ) (v : Fin L → Option ℤˣ)
    (hη : |signBias a ϵ K| ≤ 1) (σ : Op (Fin L)) (hσ : σ.PosSemidef) (hσ1 : σ.trace = 1) :
    wν a ϵ K 1 v * wν a ϵ K (-1) v / (wν a ϵ K 1 v + wν a ϵ K (-1) v) * (zv a ϵ K v).im ^ 2 ≤
      ∑ s, wR a ϵ K v s * (1 - (Matrix.vecMulVec (psiG a K s) (star (psiG a K s)) * σ).trace.re) := by
  simp_rw [fidG]
  have h := leaf_ineqG K hK σ hσ hσ1 (wR a ϵ K v) (wR_nonneg a hpos ϵ K v) (theta a K)
  rw [psi_formula, norm_mul, norm_phv, one_mul, sum_wR] at h
  set p := wν a ϵ K 1 v with hp
  set q := wν a ϵ K (-1) v with hq
  have hp0 : 0 ≤ p := wν_nonneg a hpos ϵ K 1 v
  have hq0 : 0 ≤ q := wν_nonneg a hpos ϵ K (-1) v
  rcases eq_or_lt_of_le (add_nonneg hp0 hq0) with hW | hW
  · have hp' : p = 0 := by linarith
    have hq' : q = 0 := by linarith
    rw [hp', hq'] at h ⊢
    simp at h ⊢
    linarith
  · have hm := norm_mix p q hp0 hq0 hW (zv a ϵ K v) (norm_zv_le a ϵ K v hη)
    have e : p * q / (p + q) * (zv a ϵ K v).im ^ 2 = (2 * p * q * (zv a ϵ K v).im ^ 2 / (p + q)) / 2 := by
      field_simp
    rw [e]
    linarith

theorem wν_update (a : Fin L → ℝ) (ϵ : ℝ) (K : ℕ) (ν : ℤˣ) (v : Fin L → Option ℤˣ) (i : Fin L) (σ : ℤˣ)
    (hv : v i = none) :
    wν a ϵ K ν (Function.update v i (some σ)) = biasedSignProb a ϵ K ν i σ * wν a ϵ K ν v := by
  unfold wν
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => ∑ σ' : ℤˣ, biasedSignProb a ϵ K ν j σ' * cylR (v j) σ')
      (Finset.mem_univ i)]
  have hrest : ∏ j ∈ Finset.univ.erase i, ∑ σ' : ℤˣ, biasedSignProb a ϵ K ν j σ' *
      cylR (Function.update v i (some σ) j) σ' =
      ∏ j ∈ Finset.univ.erase i, ∑ σ' : ℤˣ, biasedSignProb a ϵ K ν j σ' * cylR (v j) σ' := by
    refine Finset.prod_congr rfl (fun j hj => ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hrest, Function.update_self, hv]
  have h1 : ∑ σ' : ℤˣ, biasedSignProb a ϵ K ν i σ' * cylR (some σ) σ' = biasedSignProb a ϵ K ν i σ := by
    have hc : ∀ σ', cylR (some σ) σ' = if σ' = σ then 1 else 0 := fun σ' => rfl
    simp only [hc, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ σ)]
  have h2 : ∑ σ' : ℤˣ, biasedSignProb a ϵ K ν i σ' * cylR none σ' = 1 := by
    have hc : ∀ σ', cylR none σ' = 1 := fun σ' => rfl
    simp only [hc, mul_one]
    exact sum_biased a ϵ K ν i
  rw [h1, h2]
  ring

noncomputable def hf (p q : ℝ) : ℝ := p * q / (p + q)

theorem hf_nonneg (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) : 0 ≤ hf p q := by
  unfold hf; positivity

theorem hf_half (p q : ℝ) : hf (p / 2) (q / 2) + hf (p / 2) (q / 2) = hf p q := by
  unfold hf
  rcases eq_or_ne (p + q) 0 with h | h
  · have : p / 2 + q / 2 = 0 := by linarith
    rw [this, h]; simp
  · have h2 : p / 2 + q / 2 ≠ 0 := by intro h'; apply h; linarith
    field_simp; ring

theorem hf_split (p q η : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    (1 - η ^ 2) * hf p q ≤ hf (p * ((1 + η) / 2)) (q * ((1 - η) / 2)) + hf (p * ((1 - η) / 2)) (q * ((1 + η) / 2)) := by
  have hA0 : 0 ≤ hf (p * ((1 + η) / 2)) (q * ((1 - η) / 2)) :=
    hf_nonneg _ _ (by nlinarith) (by nlinarith)
  have hB0 : 0 ≤ hf (p * ((1 - η) / 2)) (q * ((1 + η) / 2)) :=
    hf_nonneg _ _ (by nlinarith) (by nlinarith)
  rcases eq_or_lt_of_le hp with hp' | hp'
  · subst hp'
    have h0 : hf 0 q = 0 := by unfold hf; simp
    rw [h0, mul_zero]; linarith
  rcases eq_or_lt_of_le hq with hq' | hq'
  · subst hq'
    have h0 : hf p 0 = 0 := by unfold hf; simp
    rw [h0, mul_zero]; linarith
  rcases eq_or_lt_of_le hη1 with he | he
  · subst he
    have : (1 : ℝ) - 1 ^ 2 = 0 := by norm_num
    rw [this, zero_mul]; linarith
  set A := p * ((1 + η) / 2) + q * ((1 - η) / 2) with hAdef
  set B := p * ((1 - η) / 2) + q * ((1 + η) / 2) with hBdef
  have hA : 0 < A := by rw [hAdef]; nlinarith
  have hB : 0 < B := by rw [hBdef]; nlinarith
  have hpq : 0 < p + q := by linarith
  have hAB : A + B = p + q := by rw [hAdef, hBdef]; ring
  have h4 : 4 * (A * B) ≤ (p + q) ^ 2 := by rw [← hAB]; nlinarith [sq_nonneg (A - B)]
  have hc : 0 ≤ p * q * (1 - η ^ 2) := by
    have : 0 ≤ 1 - η ^ 2 := by nlinarith
    positivity
  unfold hf
  rw [← hAdef, ← hBdef, div_add_div _ _ hA.ne' hB.ne', mul_div_assoc', div_le_div_iff₀ hpq (mul_pos hA hB)]
  have hnum : (p * ((1 + η) / 2) * (q * ((1 - η) / 2)) * B + A * (p * ((1 - η) / 2) * (q * ((1 + η) / 2)))) =
      p * q * (1 - η ^ 2) / 4 * (A + B) := by ring
  rw [hnum, hAB]
  nlinarith [mul_le_mul_of_nonneg_left h4 hc]

end Tree8

end L8

namespace L8
open L9

section TreeInd8
variable {L : ℕ}

def numFixed (v : Fin L → Option ℤˣ) : ℕ := (Finset.univ.filter (fun j => v j ≠ none)).card

theorem numFixed_update (v : Fin L → Option ℤˣ) (i : Fin L) (σ : ℤˣ) (hv : v i = none) :
    numFixed (Function.update v i (some σ)) = numFixed v + 1 := by
  unfold numFixed
  have : Finset.univ.filter (fun j => Function.update v i (some σ) j ≠ none) =
      insert i (Finset.univ.filter (fun j => v j ≠ none)) := by
    ext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [Function.update_of_ne hji, hji]
  rw [this, Finset.card_insert_of_notMem (by simp [hv])]

noncomputable def rhoG (K : ℕ) : Op (Fin L) := Matrix.vecMulVec (ghz (L := L) K) (star (ghz K))

noncomputable def errT (a : Fin L → ℝ) (K : ℕ) (T : QTree (Fin L) ℤˣ (KrausChannel (Fin L))) (s : Fin L → ℤˣ) : ℝ :=
  1 - (Matrix.vecMulVec (psiG a K s) (star (psiG a K s)) * (T.run (signOracle s)).apply (rhoG K)).trace.re

theorem tree8 (K : ℕ) (hK : K < L) (a : Fin L → ℝ) (hpos : ∀ i, 0 < a i) (ϵ : ℝ)
    (hη0 : 0 ≤ signBias a ϵ K) (hη1 : signBias a ϵ K ≤ 1) (Q : ℕ) (Y : ℝ) (hY0 : 0 ≤ Y)
    (hY : ∀ v : Fin L → Option ℤˣ, numFixed v ≤ Q → Y ≤ (zv a ϵ K v).im ^ 2)
    (T : QTree (Fin L) ℤˣ (KrausChannel (Fin L))) :
    ∀ D, T.DepthLE D → ∀ v : Fin L → Option ℤˣ, numFixed v + D ≤ Q →
      (1 - signBias a ϵ K ^ 2) ^ D * Y * hf (wν a ϵ K 1 v) (wν a ϵ K (-1) v) ≤
        ∑ s, wR a ϵ K v s * errT a K T s := by
  set η := signBias a ϵ K with hηdef
  have hq0 : 0 ≤ 1 - η ^ 2 := by nlinarith
  have hq1 : 1 - η ^ 2 ≤ 1 := by nlinarith
  induction T with
  | leaf Φ =>
    intro D _ v hv
    have hX := apply_density Φ (rhoG K) (rhoG_density K hK)
    have h := leaf8 K hK a hpos ϵ v (by rw [abs_le]; constructor <;> linarith) _ hX.1 hX.2
    have hYv := hY v (by omega)
    have hhf := hf_nonneg _ _ (wν_nonneg a hpos ϵ K 1 v) (wν_nonneg a hpos ϵ K (-1) v)
    have hpow : (1 - η ^ 2) ^ D ≤ 1 := pow_le_one₀ hq0 hq1
    have e : ∀ s, errT a K (QTree.leaf Φ) s =
        1 - (Matrix.vecMulVec (psiG a K s) (star (psiG a K s)) * Φ.apply (rhoG K)).trace.re := fun s => rfl
    simp_rw [e]
    unfold hf at hhf ⊢
    calc (1 - η ^ 2) ^ D * Y * (wν a ϵ K 1 v * wν a ϵ K (-1) v / (wν a ϵ K 1 v + wν a ϵ K (-1) v))
        ≤ 1 * Y * (wν a ϵ K 1 v * wν a ϵ K (-1) v / (wν a ϵ K 1 v + wν a ϵ K (-1) v)) := by
          gcongr
      _ ≤ wν a ϵ K 1 v * wν a ϵ K (-1) v / (wν a ϵ K 1 v + wν a ϵ K (-1) v) * (zv a ϵ K v).im ^ 2 := by
          rw [one_mul, mul_comm]; exact mul_le_mul_of_nonneg_left hYv hhf
      _ ≤ _ := h
  | query i next ih =>
    intro D hD v hv
    cases D with
    | zero => exact hD.elim
    | succ D' =>
      have hD' : ∀ x, (next x).DepthLE D' := hD
      have e1 : ∀ s, wR a ϵ K v s * errT a K (QTree.query i next) s =
          ∑ σ : ℤˣ, (wR a ϵ K v s * (if s i = σ then 1 else 0)) * errT a K (next σ) s := by
        intro s
        have : errT a K (QTree.query i next) s = errT a K (next (s i)) s := rfl
        rw [this]
        simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
        rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
      simp_rw [e1]
      rw [Finset.sum_comm]
      have hpowle : (1 - η ^ 2) ^ (D' + 1) ≤ (1 - η ^ 2) ^ D' := pow_le_pow_of_le_one hq0 hq1 (by omega)
      rcases hvi : v i with _ | τ
      · -- fresh coordinate
        have hsplit : ∀ σ : ℤˣ, ∑ s, (wR a ϵ K v s * (if s i = σ then 1 else 0)) * errT a K (next σ) s =
            ∑ s, wR a ϵ K (Function.update v i (some σ)) s * errT a K (next σ) s := by
          intro σ
          refine Finset.sum_congr rfl (fun s _ => ?_)
          rw [wR_split a ϵ K v i σ (Or.inl hvi)]
        simp_rw [hsplit]
        have hIH : ∀ σ : ℤˣ, (1 - η ^ 2) ^ D' * Y *
            hf (wν a ϵ K 1 (Function.update v i (some σ))) (wν a ϵ K (-1) (Function.update v i (some σ))) ≤
            ∑ s, wR a ϵ K (Function.update v i (some σ)) s * errT a K (next σ) s := by
          intro σ
          refine ih σ D' (hD' σ) _ ?_
          rw [numFixed_update v i σ hvi]; omega
        rw [sum_units]
        have hfs : (1 - η ^ 2) * hf (wν a ϵ K 1 v) (wν a ϵ K (-1) v) ≤
            hf (wν a ϵ K 1 (Function.update v i (some 1))) (wν a ϵ K (-1) (Function.update v i (some 1))) +
            hf (wν a ϵ K 1 (Function.update v i (some (-1)))) (wν a ϵ K (-1) (Function.update v i (some (-1)))) := by
          simp only [wν_update a ϵ K _ v i _ hvi]
          unfold biasedSignProb
          by_cases hiK : i.val < K
          · simp only [if_pos hiK]
            have := hf_half (wν a ϵ K 1 v) (wν a ϵ K (-1) v)
            have hhf := hf_nonneg _ _ (wν_nonneg a hpos ϵ K 1 v) (wν_nonneg a hpos ϵ K (-1) v)
            rw [show (1 : ℝ) / 2 * wν a ϵ K 1 v = wν a ϵ K 1 v / 2 by ring,
              show (1 : ℝ) / 2 * wν a ϵ K (-1) v = wν a ϵ K (-1) v / 2 by ring, this]
            nlinarith
          · simp only [if_neg hiK]
            have h := hf_split (wν a ϵ K 1 v) (wν a ϵ K (-1) v) η (wν_nonneg a hpos ϵ K 1 v)
              (wν_nonneg a hpos ϵ K (-1) v) hη0 hη1
            have e1 : (((1 * 1 : ℤˣ) : ℤ) : ℝ) = 1 := by simp
            have e2 : (((-1 * 1 : ℤˣ) : ℤ) : ℝ) = -1 := by simp
            have e3 : (((1 * -1 : ℤˣ) : ℤ) : ℝ) = -1 := by simp
            have e4 : (((-1 * -1 : ℤˣ) : ℤ) : ℝ) = 1 := by simp
            rw [e1, e2, e3, e4]
            simp only [← hηdef]
            convert h using 2 <;> ring_nf
        have hY' : 0 ≤ (1 - η ^ 2) ^ D' * Y := mul_nonneg (pow_nonneg hq0 _) hY0
        have hhf := hf_nonneg _ _ (wν_nonneg a hpos ϵ K 1 v) (wν_nonneg a hpos ϵ K (-1) v)
        calc (1 - η ^ 2) ^ (D' + 1) * Y * hf (wν a ϵ K 1 v) (wν a ϵ K (-1) v)
            = (1 - η ^ 2) ^ D' * Y * ((1 - η ^ 2) * hf (wν a ϵ K 1 v) (wν a ϵ K (-1) v)) := by ring
          _ ≤ (1 - η ^ 2) ^ D' * Y * (hf (wν a ϵ K 1 (Function.update v i (some 1))) (wν a ϵ K (-1) (Function.update v i (some 1))) +
            hf (wν a ϵ K 1 (Function.update v i (some (-1)))) (wν a ϵ K (-1) (Function.update v i (some (-1))))) :=
              mul_le_mul_of_nonneg_left hfs hY'
          _ ≤ _ := by rw [mul_add]; exact add_le_add (hIH 1) (hIH (-1))
      · -- already fixed coordinate
        have hzero : ∀ σ : ℤˣ, σ ≠ τ →
            ∑ s, (wR a ϵ K v s * (if s i = σ then 1 else 0)) * errT a K (next σ) s = 0 := by
          intro σ hσ
          refine Finset.sum_eq_zero (fun s _ => ?_)
          rw [wR_zero a ϵ K v i σ τ hvi (Ne.symm hσ), zero_mul]
        rw [Finset.sum_eq_single τ (fun σ _ hσ => hzero σ hσ) (fun h => absurd (Finset.mem_univ τ) h)]
        have hsame : ∀ s, wR a ϵ K v s * (if s i = τ then 1 else 0) = wR a ϵ K v s := by
          intro s
          rw [wR_split a ϵ K v i τ (Or.inr hvi)]
          congr 1
          rw [← hvi, Function.update_eq_self]
        simp_rw [hsame]
        have hih := ih τ D' (hD' τ) v (by omega)
        have hY' : 0 ≤ Y * hf (wν a ϵ K 1 v) (wν a ϵ K (-1) v) :=
          mul_nonneg hY0 (hf_nonneg _ _ (wν_nonneg a hpos ϵ K 1 v) (wν_nonneg a hpos ϵ K (-1) v))
        calc (1 - η ^ 2) ^ (D' + 1) * Y * hf (wν a ϵ K 1 v) (wν a ϵ K (-1) v)
            = (1 - η ^ 2) ^ (D' + 1) * (Y * hf (wν a ϵ K 1 v) (wν a ϵ K (-1) v)) := by ring
          _ ≤ (1 - η ^ 2) ^ D' * (Y * hf (wν a ϵ K 1 v) (wν a ϵ K (-1) v)) :=
              mul_le_mul_of_nonneg_right hpowle hY'
          _ = (1 - η ^ 2) ^ D' * Y * hf (wν a ϵ K 1 v) (wν a ϵ K (-1) v) := by ring
          _ ≤ _ := hih

end TreeInd8

end L8

namespace L8
open L9

section Tail
variable {L : ℕ}

theorem tail_split (a : Fin L → ℝ) (K : ℕ) (hK : K < L) :
    tailMass a K = a ⟨K, hK⟩ + tailMass a (K + 1) := by
  unfold tailMass
  have : Finset.univ.filter (fun i : Fin L => K ≤ i.val) =
      insert ⟨K, hK⟩ (Finset.univ.filter (fun i : Fin L => K + 1 ≤ i.val)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      rcases Nat.eq_or_lt_of_le h with h' | h'
      · left; ext; simp [h']
      · right; omega
    · rintro (h | h)
      · rw [h]
      · omega
  rw [this, Finset.sum_insert (by simp)]

theorem tail_le (a : Fin L → ℝ) (ha : Antitone a) (K : ℕ) (hK : K < L) (j : Fin L) (hj : K ≤ j.val) :
    a j ≤ a ⟨K, hK⟩ := ha (show (⟨K, hK⟩ : Fin L) ≤ j from by rw [Fin.le_iff_val_le_val]; exact hj)

theorem first_tail_bound (a : Fin L → ℝ) (ha : IsHardCoeff a) (ϵ : ℝ) (hϵ : 0 < ϵ) (K : ℕ) (hK : K < L)
    (hS : IsSplitArgmin a ϵ K) : a ⟨K, hK⟩ * tailMass a K ≤ ϵ := by
  have h := hS.2 (K + 1) (by omega)
  have hsplit := tail_split a K hK
  have h0 : 0 ≤ tailMass a (K + 1) := Finset.sum_nonneg (fun i _ => (ha.2.1 i).le)
  have ha0 : 0 < a ⟨K, hK⟩ := ha.2.1 _
  push_cast at h
  have h2 : tailMass a K ^ 2 / ϵ ≤ 1 + tailMass a (K + 1) ^ 2 / ϵ := by linarith
  rw [div_le_iff₀ hϵ, add_mul, one_mul, div_mul_cancel₀ _ hϵ.ne'] at h2
  rw [hsplit] at h2 ⊢
  nlinarith

theorem free_sum_lower (a : Fin L → ℝ) (ha : IsHardCoeff a) (K : ℕ) (hK : K < L) (v : Fin L → Option ℤˣ) :
    tailMass a K - numFixed v * a ⟨K, hK⟩ ≤ ∑ j ∈ freeT K v, a j := by
  unfold tailMass freeT numFixed
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun i : Fin L => K ≤ i.val))
    (fun j => v j = none) a
  rw [Finset.filter_filter, Finset.filter_filter] at hsplit
  have hfix : ∑ j ∈ Finset.univ.filter (fun j : Fin L => K ≤ j.val ∧ ¬ v j = none), a j ≤
      (Finset.univ.filter (fun j : Fin L => v j ≠ none)).card * a ⟨K, hK⟩ := by
    calc ∑ j ∈ Finset.univ.filter (fun j : Fin L => K ≤ j.val ∧ ¬ v j = none), a j
        ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin L => K ≤ j.val ∧ ¬ v j = none), a ⟨K, hK⟩ :=
          Finset.sum_le_sum (fun j hj => tail_le a ha.1 K hK j (Finset.mem_filter.mp hj).2.1)
      _ = (Finset.univ.filter (fun j : Fin L => K ≤ j.val ∧ ¬ v j = none)).card * a ⟨K, hK⟩ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Finset.univ.filter (fun j : Fin L => v j ≠ none)).card * a ⟨K, hK⟩ := by
          apply mul_le_mul_of_nonneg_right _ (ha.2.1 _).le
          exact_mod_cast Finset.card_le_card (fun j hj => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj.2)
  linarith

theorem free_sq_le (a : Fin L → ℝ) (K : ℕ) (v : Fin L → Option ℤˣ) :
    ∑ j ∈ freeT K v, a j ^ 2 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin L => K ≤ i.val), a i ^ 2 :=
  Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => by
    simp only [freeT, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj.1)
    (fun j _ _ => sq_nonneg _)

theorem Ybound (ϵ lam η Λ S : ℝ) (hϵ : 0 < ϵ) (hϵ0 : ϵ ≤ 1 / 200) (hlam : 0 < lam) (hη : η = 16 * Real.sqrt ϵ / lam)
    (hΛ1 : 9 / 10 * lam ≤ Λ) (hΛ2 : Λ ≤ lam) (hS : S ≤ ϵ) (y : ℝ) (hy : Real.sin (η * Λ) - S ≤ y) :
    81 * ϵ ≤ y ^ 2 := by
  have hs : 0 < Real.sqrt ϵ := Real.sqrt_pos.mpr hϵ
  have hss : Real.sqrt ϵ ^ 2 = ϵ := Real.sq_sqrt hϵ.le
  have hsle : Real.sqrt ϵ ≤ 1 / 14 := by
    rw [Real.sqrt_le_left (by norm_num)]; nlinarith
  have hηe : η * Λ = 16 * Real.sqrt ϵ * Λ / lam := by rw [hη]; ring
  have hηΛ1 : 72 / 5 * Real.sqrt ϵ ≤ η * Λ := by
    rw [hηe, le_div_iff₀ hlam]; nlinarith
  have hηΛ2 : η * Λ ≤ 16 * Real.sqrt ϵ := by
    rw [hηe, div_le_iff₀ hlam]; nlinarith
  have hpi := Real.pi_gt_three
  have hpi2 := Real.pi_lt_d2
  have hle : η * Λ ≤ Real.pi / 2 := by nlinarith
  have h0 : 0 ≤ η * Λ := by nlinarith
  have hsin := Real.mul_le_sin h0 hle
  have h1 : 2 / Real.pi * (η * Λ) ≥ 9 * Real.sqrt ϵ + ϵ := by
    rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]
    have : ϵ ≤ Real.sqrt ϵ / 14 := by nlinarith
    nlinarith
  have hy9 : 9 * Real.sqrt ϵ ≤ y := by linarith
  have : (9 * Real.sqrt ϵ) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by positivity) hy9 2
  nlinarith

end Tail

end L8

namespace L8
open L9

theorem output_fid_gen {L : ℕ} (ψ : (Fin L → Fin 2) → ℂ) (alg : QueryAlgorithm (Fin L) ℤˣ (Fin L))
    (O : Fin L → ℤˣ) (ρ : Op (Fin L)) :
    (Matrix.vecMulVec ψ (star ψ) * alg.output O ρ).trace.re =
      ∑ r, alg.p r * (Matrix.vecMulVec ψ (star ψ) * ((alg.tree r).run O).apply ρ).trace.re := by
  unfold QueryAlgorithm.output
  rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

theorem wν_none {L : ℕ} (a : Fin L → ℝ) (ϵ : ℝ) (K : ℕ) (ν : ℤˣ) : wν a ϵ K ν (fun _ => none) = 1 / 2 := by
  unfold wν
  have : ∀ j : Fin L, ∑ σ : ℤˣ, biasedSignProb a ϵ K ν j σ * cylR none σ = 1 := by
    intro j
    have hc : ∀ σ, cylR none σ = 1 := fun σ => rfl
    simp only [hc, mul_one]
    exact sum_biased a ϵ K ν j
  rw [Finset.prod_eq_one (fun j _ => this j), mul_one]

theorem numFixed_none {L : ℕ} : numFixed (L := L) (fun _ => none) = 0 := by
  unfold numFixed; simp

end L8

theorem solution :
    ∃ ϵ₀ > (0 : ℝ), ∃ c_t > (0 : ℝ), ∀ (L : ℕ) (a : Fin L → ℝ), IsHardCoeff a →
      ∀ ϵ : ℝ, 0 < ϵ → ϵ < ϵ₀ → ∀ Kstar : ℕ, IsSplitArgmin a ϵ Kstar →
      ∀ (Q : ℕ) (alg : QueryAlgorithm (Fin L) ℤˣ (Fin L)), alg.MakesAtMost Q →
      (∀ ρ : Op (Fin L), IsDensity ρ →
        ∑ s : Fin L → ℤˣ, signDist a ϵ Kstar s *
          traceDist (conjBy (U1q a s) ρ) (alg.output (signOracle s) ρ) ≤ ϵ) →
      c_t * tailMass a Kstar ^ 2 / ϵ ≤ (Q : ℝ) + 1 := by
  refine ⟨1 / 200, by norm_num, 1 / 1024, by norm_num, ?_⟩
  intro L a ha ϵ hϵ hϵ0 K hK Q alg hQ happ
  set lam := tailMass a K with hlamdef
  have hlam0 : 0 ≤ lam := Finset.sum_nonneg (fun i _ => (ha.2.1 i).le)
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  rcases eq_or_lt_of_le hlam0 with hl | hl
  · rw [← hl]; norm_num; positivity
  have hKL : K < L := by
    by_contra h
    push Not at h
    have : lam = 0 := by
      rw [hlamdef]; unfold tailMass
      apply Finset.sum_eq_zero
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      omega
    linarith
  have hsq := Real.sq_sqrt hϵ.le
  have hs0 : 0 < Real.sqrt ϵ := Real.sqrt_pos.mpr hϵ
  by_cases hbig : 1 / 2 ≤ 16 * Real.sqrt ϵ / lam
  · have h1 : lam ≤ 32 * Real.sqrt ϵ := by rw [le_div_iff₀ hl] at hbig; linarith
    have h2 : lam ^ 2 ≤ 1024 * ϵ := by nlinarith
    rw [div_le_iff₀ hϵ]; nlinarith
  push Not at hbig
  by_cases hQbig : lam ^ 2 / (10 * ϵ) ≤ Q
  · have : 1 / 1024 * lam ^ 2 / ϵ ≤ lam ^ 2 / (10 * ϵ) := by
      rw [div_le_div_iff₀ hϵ (by positivity)]; nlinarith [sq_nonneg lam]
    linarith
  push Not at hQbig
  -- main case
  have hη : signBias a ϵ K = 16 * Real.sqrt ϵ / lam := by
    unfold signBias; rw [← hlamdef, if_neg hl.ne', min_eq_left hbig.le]
  have hη0 : 0 ≤ signBias a ϵ K := by rw [hη]; positivity
  have hη1 : signBias a ϵ K ≤ 1 := by rw [hη]; linarith
  have hlam32 : 32 * Real.sqrt ϵ < lam := by
    rw [div_lt_iff₀ hl] at hbig; linarith
  have hapl := L8.first_tail_bound a ha ϵ hϵ K hKL hK
  rw [← hlamdef] at hapl
  have ha'0 : 0 < a ⟨K, hKL⟩ := ha.2.1 _
  have hsle : Real.sqrt ϵ ≤ 1 / 14 := by
    rw [Real.sqrt_le_left (by norm_num)]; nlinarith
  have ha'1 : a ⟨K, hKL⟩ ≤ 1 := by nlinarith
  have htail : ∀ j : Fin L, K ≤ j.val → 0 ≤ a j ∧ a j ≤ 1 := fun j hj =>
    ⟨(ha.2.1 j).le, le_trans (L8.tail_le a ha.1 K hKL j hj) ha'1⟩
  have h5 := (HamSimOptLB.lemma_5 L a ha.1 ha.2.1 ϵ hϵ K hK).1
  have hY : ∀ v : Fin L → Option ℤˣ, L8.numFixed v ≤ Q → 81 * ϵ ≤ (L8.zv a ϵ K v).im ^ 2 := by
    intro v hv
    have hiz := L8.im_zv a ϵ K v hη0 hη1 htail
    have hΛl := L8.free_sum_lower a ha K hKL v
    rw [← hlamdef] at hΛl
    have hΛu : ∑ j ∈ L8.freeT K v, a j ≤ lam := by
      rw [hlamdef]; unfold tailMass
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => by
        simp only [L8.freeT, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj.1)
        (fun j _ _ => (ha.2.1 j).le)
    have hnv : (L8.numFixed v : ℝ) ≤ Q := by exact_mod_cast hv
    have hfix : (L8.numFixed v : ℝ) * a ⟨K, hKL⟩ ≤ lam / 10 := by
      have h1 : (L8.numFixed v : ℝ) * a ⟨K, hKL⟩ ≤ lam ^ 2 / (10 * ϵ) * a ⟨K, hKL⟩ :=
        mul_le_mul_of_nonneg_right (by linarith) ha'0.le
      have h2 : lam ^ 2 / (10 * ϵ) * a ⟨K, hKL⟩ ≤ lam / 10 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      linarith
    have hS := le_trans (L8.free_sq_le a K v) h5
    exact L8.Ybound ϵ lam (signBias a ϵ K) _ _ hϵ hϵ0.le hl hη (by linarith) hΛu hS _ hiz
  -- the error bound from the approximation hypothesis
  have hρ := L8.rhoG_density (L := L) K hKL
  have h1 := happ (L8.rhoG K) hρ
  have h2 : ∀ s, ∑ r, alg.p r * L8.errT a K (alg.tree r) s ≤
      traceDist (conjBy (U1q a s) (L8.rhoG K)) (alg.output (signOracle s) (L8.rhoG K)) := by
    intro s
    have hc : conjBy (U1q a s) (L8.rhoG K) =
        Matrix.vecMulVec (L8.psiG a K s) (star (L8.psiG a K s)) := L8.conjBy_ghz a K hKL s
    rw [hc]
    have ho := L9.output_props alg (signOracle s) (L8.rhoG K) hρ
    have hf := L9.fid_le (L8.psiG a K s) (L8.psiG_unit a K hKL s) _ ho.1 ho.2
    rw [L8.output_fid_gen] at hf
    have e : ∑ r, alg.p r * L8.errT a K (alg.tree r) s =
        1 - ∑ r, alg.p r * (Matrix.vecMulVec (L8.psiG a K s) (star (L8.psiG a K s)) *
          ((alg.tree r).run (signOracle s)).apply (L8.rhoG K)).trace.re := by
      unfold L8.errT
      simp_rw [mul_sub, mul_one]
      rw [Finset.sum_sub_distrib, alg.sum_eq_one]
    rw [e]; exact hf
  have h3 : ∑ s, signDist a ϵ K s * ∑ r, alg.p r * L8.errT a K (alg.tree r) s ≤ ϵ :=
    le_trans (Finset.sum_le_sum (fun s _ =>
      mul_le_mul_of_nonneg_left (h2 s) (L9.signDist_nonneg a ha.2.1 ϵ K s))) h1
  have h4 : ∀ r, (1 - signBias a ϵ K ^ 2) ^ Q * (81 * ϵ) * L8.hf (1 / 2) (1 / 2) ≤
      ∑ s, signDist a ϵ K s * L8.errT a K (alg.tree r) s := by
    intro r
    have := L8.tree8 K hKL a ha.2.1 ϵ hη0 hη1 Q (81 * ϵ) (by positivity) hY (alg.tree r) Q (hQ r)
      (fun _ => none) (by rw [L8.numFixed_none]; omega)
    rw [L8.wν_none, L8.wν_none] at this
    simp_rw [L9.wR_none] at this
    exact this
  have hhf : L8.hf (1 / 2) (1 / 2) = 1 / 4 := by unfold L8.hf; norm_num
  rw [hhf] at h4
  have h6 : (1 - signBias a ϵ K ^ 2) ^ Q * (81 * ϵ) * (1 / 4) ≤ ϵ := by
    have hsw : ∑ s, signDist a ϵ K s * ∑ r, alg.p r * L8.errT a K (alg.tree r) s =
        ∑ r, alg.p r * ∑ s, signDist a ϵ K s * L8.errT a K (alg.tree r) s := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => by ring))
    have hle : (1 - signBias a ϵ K ^ 2) ^ Q * (81 * ϵ) * (1 / 4) ≤
        ∑ r, alg.p r * ∑ s, signDist a ϵ K s * L8.errT a K (alg.tree r) s := by
      calc (1 - signBias a ϵ K ^ 2) ^ Q * (81 * ϵ) * (1 / 4)
          = ∑ r, alg.p r * ((1 - signBias a ϵ K ^ 2) ^ Q * (81 * ϵ) * (1 / 4)) := by
            rw [← Finset.sum_mul, alg.sum_eq_one, one_mul]
        _ ≤ _ := Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left (h4 r) (alg.nonneg r))
    linarith
  have hpow : (1 - signBias a ϵ K ^ 2) ^ Q ≤ 4 / 81 := by nlinarith
  have hbern : 1 + (Q : ℝ) * (-(signBias a ϵ K ^ 2)) ≤ (1 + -(signBias a ϵ K ^ 2)) ^ Q :=
    one_add_mul_le_pow (by nlinarith) Q
  have h7 : (77 / 81 : ℝ) ≤ Q * signBias a ϵ K ^ 2 := by
    rw [← sub_eq_add_neg] at hbern; nlinarith
  rw [hη, div_pow, mul_pow, hsq] at h7
  have h8 : 77 / 81 * lam ^ 2 ≤ Q * (16 ^ 2 * ϵ) := by
    rw [mul_div_assoc', le_div_iff₀ (by positivity)] at h7; linarith
  rw [div_le_iff₀ hϵ]
  nlinarith
