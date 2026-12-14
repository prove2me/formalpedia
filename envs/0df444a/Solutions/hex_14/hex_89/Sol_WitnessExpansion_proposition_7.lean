-- Prove2me | solution 1 for WitnessExpansion.proposition_7
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-14T19:31:02.240166+00:00
-- url     : https://prove2.me/submissions/27a1874e-df7c-41cb-98b1-d0eb794fb87b

import Mathlib
import Definitions.hex_d3.hex_62.Def_WitnessExpansion_Qudit

set_option autoImplicit false

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped ComplexOrder Kronecker

noncomputable section
namespace WitnessExpansion

theorem wp7_omegaPow_add (q : ℕ) [NeZero q] (a b : ZMod q) :
    omegaPow q (a + b) = omegaPow q a * omegaPow q b := by
  unfold omegaPow
  rw [← Complex.exp_add]
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have h1 : (a + b).val + q * ((a.val + b.val) / q) = a.val + b.val := by
    rw [ZMod.val_add]; exact Nat.mod_add_div _ _
  have h2 : (((a+b).val : ℕ) : ℂ) + q * (((a.val + b.val) / q : ℕ) : ℂ) = (a.val : ℂ) + b.val := by
    exact_mod_cast h1
  have : 2 * Real.pi * Complex.I * (((a + b).val : ℂ) / q) =
      2 * Real.pi * Complex.I * ((a.val : ℂ) / q) + 2 * Real.pi * Complex.I * ((b.val : ℂ) / q)
        - (((a.val + b.val) / q : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have hv : (((a+b).val : ℕ) : ℂ) = a.val + b.val - q * (((a.val + b.val) / q : ℕ) : ℂ) := by
      linear_combination h2
    rw [hv]
    field_simp
  rw [this, Complex.exp_sub, Complex.exp_nat_mul_two_pi_mul_I, div_one]

theorem wp7_omegaPow_zero (q : ℕ) [NeZero q] : omegaPow q 0 = 1 := by
  simp [omegaPow]

theorem wp7_zdot_add {n q : ℕ} [NeZero q] (z t s : Qudits n q) :
    zdot z (s + t) = zdot z s + zdot z t := by
  simp [zdot, mul_add, Finset.sum_add_distrib]

theorem wp7_zdot_neg {n q : ℕ} [NeZero q] (z t : Qudits n q) :
    zdot z (-t) = - zdot z t := by
  simp [zdot, Finset.sum_neg_distrib]

theorem wp7_zdot_zero_left {n q : ℕ} [NeZero q] (t : Qudits n q) : zdot 0 t = 0 := by
  simp [zdot]

theorem wp7_weylX_mul {n q : ℕ} [NeZero q] (x y : Qudits n q) :
    weylX x * weylX y = weylX (x + y) := by
  ext s t
  simp only [weylX, Matrix.mul_apply]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases h : s = t + (x + y)
  · simp [h, add_assoc, add_comm x y, add_left_comm]
  · have : ¬ s = t + y + x := by intro h'; apply h; rw [h']; abel
    simp [h, this]

theorem wp7_weylX_zero {n q : ℕ} [NeZero q] : weylX (0 : Qudits n q) = 1 := by
  ext s t
  simp [weylX, Matrix.one_apply]

theorem wp7_star_weylX {n q : ℕ} [NeZero q] (x : Qudits n q) :
    star (weylX x) = weylX (-x) := by
  ext s t
  simp only [weylX, Matrix.star_apply, Matrix.transpose_apply]
  by_cases h : s = t + -x
  · subst h
    simp
  · have : ¬ t = s + x := by intro h'; apply h; rw [h']; abel
    rw [if_neg h, if_neg this]; simp

theorem wp7_weylX_mem {n q : ℕ} [NeZero q] (x : Qudits n q) :
    weylX x ∈ Matrix.unitaryGroup (Qudits n q) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, wp7_star_weylX, wp7_weylX_mul]
  simp [wp7_weylX_zero]

def wp7Xu {n q : ℕ} [NeZero q] (x : Qudits n q) : Matrix.unitaryGroup (Qudits n q) ℂ :=
  ⟨weylX x, wp7_weylX_mem x⟩

theorem wp7_Xu_inv {n q : ℕ} [NeZero q] (x : Qudits n q) : (wp7Xu x)⁻¹ = wp7Xu (-x) := by
  apply Subtype.ext
  simp [wp7Xu, wp7_star_weylX]

theorem wp7_conj {n q : ℕ} [NeZero q] (t z x : Qudits n q) :
    weylX t * weylT z x * weylX (-t) = omegaPow q (-zdot z t) • weylT z x := by
  ext s u
  simp only [weylT, weylZ, weylX, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases h : s = u + x
  · have h' : s = u + -t + x + t := by rw [h]; abel
    rw [if_pos h, if_pos h']
    have e : zdot z (u + -t + x) = zdot z (u + x) + -zdot z t := by
      have : u + -t + x = (u + x) + -t := by abel
      rw [this, wp7_zdot_add, wp7_zdot_neg]
    rw [e, wp7_omegaPow_add]; ring
  · have h' : ¬ s = u + -t + x + t := by intro h''; apply h; rw [h'']; abel
    rw [if_neg h, if_neg h']


theorem wp7_Xu_conj {n q : ℕ} [NeZero q] (t : Qudits n q) (h : Matrix.unitaryGroup (Qudits n q) ℂ)
    (hh : h ∈ hwSet n q) : wp7Xu t * h * (wp7Xu t)⁻¹ ∈ hwSet n q := by
  obtain ⟨a, z, x, hax⟩ := hh
  refine ⟨a + -zdot z t, z, x, ?_⟩
  rw [wp7_Xu_inv]
  show weylX t * (h : Matrix _ _ ℂ) * weylX (-t) = _
  rw [hax, Matrix.mul_smul, Matrix.smul_mul, wp7_conj, smul_smul, wp7_omegaPow_add]

theorem wp7_Xu_mem {n q : ℕ} [NeZero q] (t : Qudits n q) : wp7Xu t ∈ cliffordQ n q := by
  rw [cliffordQ, Subgroup.mem_set_normalizer_iff]
  intro h
  refine ⟨wp7_Xu_conj t h, fun H => ?_⟩
  have := wp7_Xu_conj (-t) _ H
  have e : wp7Xu (-t) = (wp7Xu t)⁻¹ := (wp7_Xu_inv t).symm
  rw [e, inv_inv] at this
  simpa [mul_assoc] using this

theorem wp7_pure_mem {n q : ℕ} [NeZero q] (t : Qudits n q) :
    proj (Pi.single t (1 : ℂ) : Qudits n q → ℂ) ∈ stabPureQ n q := by
  refine ⟨wp7Xu t, wp7_Xu_mem t, ?_⟩
  ext s u
  simp only [wp7Xu, proj, zeroKet, Matrix.mul_apply, Matrix.vecMulVec_apply, weylX, Matrix.star_apply]
  simp [zeroKet, Pi.single_apply, Finset.sum_ite_eq]
  rw [Finset.sum_eq_single (0 : Qudits n q)]
  · simp
  · intro b _ hb; simp [hb]
  · simp


theorem wp7_diag_mem {n q : ℕ} [NeZero q] (l : Qudits n q → ℝ) (h0 : ∀ i, 0 ≤ l i)
    (h1 : ∑ i, l i = 1) :
    (Matrix.diagonal (fun i => (l i : ℂ)) : Matrix (Qudits n q) (Qudits n q) ℂ) ∈ stabQ n q := by
  have hs : (Matrix.diagonal (fun i => (l i : ℂ)) : Matrix (Qudits n q) (Qudits n q) ℂ) =
      ∑ t, l t • proj (Pi.single t (1 : ℂ) : Qudits n q → ℂ) := by
    ext s u
    simp only [Matrix.sum_apply, Matrix.smul_apply, proj, Matrix.vecMulVec_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single s]
    · by_cases h : s = u
      · subst h; simp [Pi.single_apply]
      · simp [h, Pi.single_apply]
    · intro b _ hb
      by_cases h : s = b
      · exact absurd h.symm hb
      · simp [Pi.single_apply, h]
    · simp
  rw [hs]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => h0 i) h1
    (fun i _ => subset_convexHull ℝ _ (wp7_pure_mem i))

end WitnessExpansion

theorem solution (n q : ℕ) [Fact (Nat.Prime q)] (hq : q ≠ 2)
    (ρ : Matrix (WitnessExpansion.Qudits n q) (WitnessExpansion.Qudits n q) ℂ)
    (hρ : WitnessExpansion.IsState ρ) :
    ∃ σ ∈ WitnessExpansion.stabQ n q, σ.charpoly = ρ.charpoly ∧ ∀ k : ℕ, (σ ^ k).trace = (ρ ^ k).trace := by
  have hH := hρ.1.isHermitian
  have h0 : ∀ i, 0 ≤ hH.eigenvalues i := hρ.1.eigenvalues_nonneg
  have h1 : ∑ i, hH.eigenvalues i = 1 := by
    have := hH.trace_eq_sum_eigenvalues
    rw [hρ.2] at this
    have h : ((∑ i, hH.eigenvalues i : ℝ) : ℂ) = 1 := by
      push_cast; exact this.symm
    exact_mod_cast h
  refine ⟨Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)), WitnessExpansion.wp7_diag_mem _ h0 h1, ?_, ?_⟩
  · rw [Matrix.charpoly_diagonal, hH.charpoly_eq]
    rfl
  · intro k
    have e := hH.spectral_theorem
    have e2 : ρ ^ k = (Unitary.conjStarAlgAut ℂ _ hH.eigenvectorUnitary)
        ((Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)) ^ k) := by
      rw [map_pow, ← e]
    rw [e2, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    have hu : star (hH.eigenvectorUnitary : Matrix (WitnessExpansion.Qudits n q) (WitnessExpansion.Qudits n q) ℂ) *
        (hH.eigenvectorUnitary : Matrix (WitnessExpansion.Qudits n q) (WitnessExpansion.Qudits n q) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
    rw [hu, Matrix.one_mul]
    rfl

