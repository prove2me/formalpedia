-- Prove2me | solution 1 for PDPCPolar.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:09:16.720586+00:00
-- url     : https://prove2.me/submissions/9f991cd5-0497-4e1c-b55f-3e049564a24e

import Mathlib
import Definitions.hex_06.hex_80.Def_ZeroCapacityChannels_Basics
import Definitions.hex_2f.hex_e3.Def_PDPCPolar_Basic
import Definitions.hex_c6.hex_d4.Def_PDPCPolar_PDPC

open Matrix
open scoped ComplexOrder Kronecker

open PDPCPolar
namespace L2Aux

variable {d : ℕ} [hd : Fact d.Prime]

lemma prim : IsPrimitiveRoot (omega d) d := by
  unfold omega
  exact Complex.isPrimitiveRoot_exp d hd.out.ne_zero

lemma omega_pow_mod (n : ℕ) : omega d ^ (n % d) = omega d ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n d]
  rw [pow_add, pow_mul, prim.pow_eq_one, one_pow, mul_one]

lemma omegaPow_add (x y : ZMod d) : omegaPow (x + y) = omegaPow x * omegaPow y := by
  have : NeZero d := ⟨hd.out.ne_zero⟩
  unfold omegaPow
  rw [ZMod.val_add, omega_pow_mod, pow_add]

lemma omegaPow_zero : omegaPow (0 : ZMod d) = 1 := by
  unfold omegaPow; simp

lemma omegaPow_neg (x : ZMod d) : omegaPow (-x) * omegaPow x = 1 := by
  rw [← omegaPow_add, neg_add_cancel, omegaPow_zero]

lemma omegaPow_norm (x : ZMod d) : ‖omegaPow x‖ = 1 := by
  unfold omegaPow
  rw [norm_pow, prim.norm'_eq_one hd.out.ne_zero, one_pow]

lemma omegaPow_star (x : ZMod d) : star (omegaPow x) = omegaPow (-x) := by
  have h1 := omegaPow_neg x
  have h2 : star (omegaPow x) * omegaPow x = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
    have := omegaPow_norm x
    rw [Complex.normSq_eq_norm_sq, this]; simp
  have hne : omegaPow x ≠ 0 := by
    intro h; have := omegaPow_norm x; rw [h, norm_zero] at this; exact zero_ne_one this
  exact mul_right_cancel₀ hne (h2.trans h1.symm)

lemma charsum (k : ZMod d) : ∑ x : ZMod d, omegaPow (x * k) = if k = 0 then (d : ℂ) else 0 := by
  have : NeZero d := ⟨hd.out.ne_zero⟩
  by_cases hk : k = 0
  · subst hk
    simp [omegaPow_zero, ZMod.card]
  · rw [if_neg hk]
    rw [Fintype.sum_equiv (Equiv.mulRight₀ k hk) (fun x => omegaPow (x * k)) (fun y => omegaPow y)
      (fun x => rfl)]
    unfold omegaPow
    have h : ∑ y : ZMod d, omega d ^ y.val = ∑ n ∈ Finset.range d, omega d ^ n := by
      apply Finset.sum_nbij' (fun (y : ZMod d) => (y.val : ℕ)) (fun (n : ℕ) => (n : ZMod d))
      · intro y _; simp [ZMod.val_lt]
      · intro n _; simp
      · intro y _; simp [ZMod.natCast_zmod_val]
      · intro n hn
        simp only [Finset.mem_coe, Finset.mem_range] at hn
        exact ZMod.val_cast_of_lt hn
      · intro y _; rfl
    rw [h]
    exact prim.geom_sum_eq_zero hd.out.one_lt

section cfcs

variable {n : Type} [Fintype n] [DecidableEq n]

lemma f_cont : Continuous (fun x : ℝ => x * Real.logb 2 x) := by
  have : (fun x : ℝ => x * Real.logb 2 x) = fun x => x * Real.log x / Real.log 2 := by
    funext x; simp [Real.logb, mul_div_assoc]
  rw [this]
  exact Real.continuous_mul_log.div_const _

/-- conjugation by a unitary as a star algebra homomorphism -/
noncomputable def conjHom (U : Matrix n n ℂ) (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1) :
    Matrix n n ℂ →⋆ₐ[ℂ] Matrix n n ℂ where
  toFun X := U * X * Uᴴ
  map_one' := by simp [hU2]
  map_mul' X Y := by
    calc U * (X * Y) * Uᴴ = U * X * (Uᴴ * U) * Y * Uᴴ := by rw [hU1]; simp [Matrix.mul_assoc]
      _ = U * X * Uᴴ * (U * Y * Uᴴ) := by simp [Matrix.mul_assoc]
  map_zero' := by simp
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]
  commutes' r := by
    simp only [Algebra.algebraMap_eq_smul_one]
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU2]
  map_star' X := by
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

lemma conjHom_apply (U : Matrix n n ℂ) (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1) (X : Matrix n n ℂ) :
    conjHom U hU1 hU2 X = U * X * Uᴴ := rfl

lemma vn_conj (U : Matrix n n ℂ) (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1) (M : Matrix n n ℂ)
    (hM : IsSelfAdjoint M) :
    ZeroCapacityChannels.vnEntropy (U * M * Uᴴ) = ZeroCapacityChannels.vnEntropy M := by
  unfold ZeroCapacityChannels.vnEntropy
  have hφM : IsSelfAdjoint (U * M * Uᴴ) := by
    have hM' : Mᴴ = M := hM
    unfold IsSelfAdjoint
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hM', Matrix.mul_assoc]
  have hcont : Continuous (conjHom U hU1 hU2) := by
    show Continuous (fun X : Matrix n n ℂ => U * X * Uᴴ)
    fun_prop
  have h := StarAlgHom.map_cfc (conjHom U hU1 hU2) (fun x : ℝ => x * Real.logb 2 x) M
    f_cont.continuousOn hcont hM hφM
  rw [conjHom_apply, conjHom_apply] at h
  rw [← h, Matrix.trace_mul_cycle, hU1, Matrix.one_mul]

/-- `X ↦ I ⊗ X` as a star algebra homomorphism -/
noncomputable def kronHom (m : Type) [Fintype m] [DecidableEq m] :
    Matrix n n ℂ →⋆ₐ[ℂ] Matrix (m × n) (m × n) ℂ where
  toFun X := (1 : Matrix m m ℂ) ⊗ₖ X
  map_one' := Matrix.one_kronecker_one
  map_mul' X Y := by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  map_zero' := Matrix.kronecker_zero _
  map_add' X Y := Matrix.kronecker_add _ _ _
  commutes' r := by
    simp only [Algebra.algebraMap_eq_smul_one]
    rw [Matrix.kronecker_smul, Matrix.one_kronecker_one]
  map_star' X := by
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one]

lemma vn_kron (m : Type) [Fintype m] [DecidableEq m] (M : Matrix n n ℂ) (hM : IsSelfAdjoint M) :
    ZeroCapacityChannels.vnEntropy ((1 : Matrix m m ℂ) ⊗ₖ M) =
      (Fintype.card m : ℝ) * ZeroCapacityChannels.vnEntropy M := by
  unfold ZeroCapacityChannels.vnEntropy
  have hφM : IsSelfAdjoint ((1 : Matrix m m ℂ) ⊗ₖ M) := by
    have hM' : Mᴴ = M := hM
    unfold IsSelfAdjoint
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hM']
  have hcont : Continuous (kronHom (n := n) m) := by
    show Continuous (fun X : Matrix n n ℂ => (1 : Matrix m m ℂ) ⊗ₖ X)
    exact (LinearMap.continuous_of_finiteDimensional
      ((kronHom (n := n) m).toAlgHom.toLinearMap))
  have h := StarAlgHom.map_cfc (kronHom (n := n) m) (fun x : ℝ => x * Real.logb 2 x) M
    f_cont.continuousOn hcont hM hφM
  have e1 : ∀ X : Matrix n n ℂ, kronHom (n := n) m X = (1 : Matrix m m ℂ) ⊗ₖ X := fun X => rfl
  rw [e1, e1] at h
  rw [← h, Matrix.trace_kronecker, Matrix.trace_one]
  simp

lemma vn_smul (c : ℝ) (hc : 0 < c) (M : Matrix n n ℂ) (hM : IsSelfAdjoint M)
    (htr : M.trace = 1) :
    ZeroCapacityChannels.vnEntropy (c • M) =
      c * ZeroCapacityChannels.vnEntropy M - c * Real.logb 2 c := by
  unfold ZeroCapacityChannels.vnEntropy
  have h1 : cfc (fun x : ℝ => x * Real.logb 2 x) (c • M) =
      cfc (fun x : ℝ => (c • x) * Real.logb 2 (c • x)) M :=
    (cfc_comp_smul c (fun x : ℝ => x * Real.logb 2 x) M f_cont.continuousOn hM).symm
  have h2 : (fun x : ℝ => (c • x) * Real.logb 2 (c • x)) =
      fun x => c * (x * Real.logb 2 x) + (c * Real.logb 2 c) * x := by
    funext x
    by_cases hx : x = 0
    · simp [hx]
    · simp only [smul_eq_mul]
      rw [Real.logb_mul hc.ne' hx]
      ring
  rw [h1, h2, cfc_add (a := M) (fun x : ℝ => c * (x * Real.logb 2 x))
    (fun x : ℝ => (c * Real.logb 2 c) * x)
    ((continuous_const.mul f_cont).continuousOn) ((continuous_const.mul continuous_id).continuousOn),
    cfc_const_mul c (fun x : ℝ => x * Real.logb 2 x) M f_cont.continuousOn,
    cfc_const_mul_id (c * Real.logb 2 c) M]
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, htr, Complex.add_re,
    Complex.smul_re, Complex.smul_re]
  simp
  ring

end cfcs

end L2Aux

/-- arXiv:2610.03674v1, Lemma 2 (coherent information decomposition), p. 5.
For an arbitrary state `σ_AB` (`A = ℂ^d`, `d` prime, `B` finite-dimensional), with
`ρ_AB = ∑_{k ∈ F_d} |k⟩⟨k|_A σ_AB |k⟩⟨k|_A` and
`τ_XAB = (1/d) ∑_{x ∈ F_d} |x⟩⟨x|_X ⊗ Z^x_A σ_AB Z^{−x}_A`,
`−H(A|B)_σ = log₂ d − H(A|B)_ρ − H(X|AB)_τ` (6). -/
theorem solution (d : ℕ) [Fact d.Prime] {β : Type} [Fintype β] [DecidableEq β]
    (σ : Matrix (ZMod d × β) (ZMod d × β) ℂ) (hσ : ZeroCapacityChannels.IsDensity σ) :
    let ρ : Matrix (ZMod d × β) (ZMod d × β) ℂ := fun ab ab' => if ab.1 = ab'.1 then σ ab ab' else 0
    let τ : Matrix (ZMod d × (ZMod d × β)) (ZMod d × (ZMod d × β)) ℂ := fun xab xab' =>
      if xab.1 = xab'.1 then ((1 / (d : ℝ) : ℝ) : ℂ) * zConjA xab.1 σ xab.2 xab'.2 else 0
    negCondEnt σ = Real.logb 2 d - condEnt ρ - condEnt τ := by
  intro ρ τ
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : d.Prime).ne_zero
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (Fact.out : d.Prime).pos
  have hσsa : IsSelfAdjoint σ := hσ.1.isHermitian
  have hρB : ZeroCapacityChannels.ptraceLeft ρ = ZeroCapacityChannels.ptraceLeft σ := by
    ext k l
    simp [ZeroCapacityChannels.ptraceLeft, ρ]
  have hτAB : ZeroCapacityChannels.ptraceLeft τ = ρ := by
    ext k l
    simp only [ZeroCapacityChannels.ptraceLeft, Matrix.of_apply, τ, ρ, if_true, zConjA]
    have h1 : ∀ x : ZMod d, ((1 / (d : ℝ) : ℝ) : ℂ) *
        (omegaPow (x * k.1) * σ k l * omegaPow (-(x * l.1))) =
        ((1 / (d : ℝ) : ℝ) : ℂ) * σ k l * omegaPow (x * (k.1 - l.1)) := by
      intro x
      rw [show x * (k.1 - l.1) = x * k.1 + -(x * l.1) by ring, L2Aux.omegaPow_add]
      ring
    simp only [h1]
    rw [← Finset.mul_sum, L2Aux.charsum]
    by_cases hkl : k.1 = l.1
    · rw [if_pos (sub_eq_zero.mpr hkl), if_pos hkl]
      have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : d.Prime).ne_zero
      push_cast
      field_simp
    · rw [if_neg (fun h => hkl (sub_eq_zero.mp h)), if_neg hkl, mul_zero]
  have hτ : ZeroCapacityChannels.vnEntropy τ =
      ZeroCapacityChannels.vnEntropy σ + Real.logb 2 d := by
    set U : Matrix (ZMod d × (ZMod d × β)) (ZMod d × (ZMod d × β)) ℂ :=
      Matrix.diagonal (fun xab => omegaPow (xab.1 * xab.2.1)) with hU
    have hw : ∀ y : ZMod d, star (omegaPow y) * omegaPow y = 1 := by
      intro y; rw [L2Aux.omegaPow_star, L2Aux.omegaPow_neg]
    have hw' : ∀ y : ZMod d, omegaPow y * star (omegaPow y) = 1 := by
      intro y; rw [mul_comm, hw]
    have hU1 : Uᴴ * U = 1 := by
      rw [hU, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
      rw [← Matrix.diagonal_one]
      congr 1
      funext xab
      exact hw _
    have hU2 : U * Uᴴ = 1 := by
      rw [hU, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
      rw [← Matrix.diagonal_one]
      congr 1
      funext xab
      exact hw' _
    set N : Matrix (ZMod d × β) (ZMod d × β) ℂ := (1 / (d : ℝ) : ℝ) • σ with hN
    have hNsa : IsSelfAdjoint N := by
      rw [hN]
      exact IsSelfAdjoint.smul (by simp [IsSelfAdjoint]) hσsa
    have hKsa : IsSelfAdjoint ((1 : Matrix (ZMod d) (ZMod d) ℂ) ⊗ₖ N) := by
      have hN' : Nᴴ = N := hNsa
      unfold IsSelfAdjoint
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        hN']
    have hτeq : τ = U * ((1 : Matrix (ZMod d) (ZMod d) ℂ) ⊗ₖ N) * Uᴴ := by
      ext ⟨x, ab⟩ ⟨x', ab'⟩
      simp only [τ, hU, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal,
        Matrix.kroneckerMap_apply, Matrix.one_apply, zConjA, hN, Matrix.smul_apply, Pi.star_apply,
        L2Aux.omegaPow_star]
      by_cases h : x = x'
      · subst h
        simp only [if_true, one_mul, Complex.real_smul]
        ring
      · simp [h]
    rw [hτeq, L2Aux.vn_conj U hU1 hU2 _ hKsa, L2Aux.vn_kron (ZMod d) N hNsa, hN,
      L2Aux.vn_smul (1 / (d : ℝ)) (by positivity) σ hσsa hσ.2, ZMod.card]
    rw [one_div, Real.logb_inv]
    field_simp
    ring
  unfold negCondEnt condEnt
  rw [hρB, hτAB, hτ]
  ring
