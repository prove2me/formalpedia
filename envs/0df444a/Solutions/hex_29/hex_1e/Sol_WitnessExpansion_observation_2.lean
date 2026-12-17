-- Prove2me | solution 1 for WitnessExpansion.observation_2
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-17T12:09:52.157706+00:00
-- url     : https://prove2.me/submissions/e3fec2c4-579d-4b5c-a40c-287e0184a274

import Mathlib
import Definitions.hex_d3.hex_62.Def_WitnessExpansion_Qudit
import Definitions.hex_39.hex_ff.Def_WitnessExpansion_Qubit

set_option autoImplicit false

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped ComplexOrder Kronecker

noncomputable section
namespace WitnessExpansion

open FermiCap.Gaussian Part4

section generic
variable {D : Type} [Fintype D] [DecidableEq D]

theorem pow_spectral (ρ : Matrix D D ℂ) (hρ : ρ.IsHermitian) (k : ℕ) :
    (ρ ^ k).trace = ∑ t, ((hρ.eigenvalues t : ℝ) : ℂ) ^ k := by
  have hU : star (hρ.eigenvectorUnitary : Matrix D D ℂ) * (hρ.eigenvectorUnitary : Matrix D D ℂ) = 1 :=
    Unitary.coe_star_mul_self _
  have key : ∀ m : ℕ, ρ ^ m = (hρ.eigenvectorUnitary : Matrix D D ℂ) *
      (diagonal (fun t => ((hρ.eigenvalues t : ℝ) : ℂ))) ^ m * star (hρ.eigenvectorUnitary : Matrix D D ℂ) := by
    intro m
    induction m with
    | zero =>
      simp only [pow_zero]
      rw [Matrix.mul_one]
      exact (Unitary.coe_mul_star_self _).symm
    | succ m ih =>
      have hspec : ρ = (hρ.eigenvectorUnitary : Matrix D D ℂ) * (diagonal fun t => ((hρ.eigenvalues t : ℝ) : ℂ)) *
          star (hρ.eigenvectorUnitary : Matrix D D ℂ) := by
        have := hρ.spectral_theorem
        simpa [Unitary.conjStarAlgAut_apply, Function.comp_def] using this
      rw [pow_succ, ih]
      calc _ = ((hρ.eigenvectorUnitary : Matrix D D ℂ) * (diagonal fun t => ((hρ.eigenvalues t : ℝ) : ℂ)) ^ m *
            star (hρ.eigenvectorUnitary : Matrix D D ℂ)) * ((hρ.eigenvectorUnitary : Matrix D D ℂ) * (diagonal fun t => ((hρ.eigenvalues t : ℝ) : ℂ)) *
          star (hρ.eigenvectorUnitary : Matrix D D ℂ)) := congrArg _ hspec
        _ = (hρ.eigenvectorUnitary : Matrix D D ℂ) * (diagonal fun t => ((hρ.eigenvalues t : ℝ) : ℂ)) ^ m *
            (star (hρ.eigenvectorUnitary : Matrix D D ℂ) * (hρ.eigenvectorUnitary : Matrix D D ℂ)) *
            (diagonal fun t => ((hρ.eigenvalues t : ℝ) : ℂ)) * star (hρ.eigenvectorUnitary : Matrix D D ℂ) := by
              simp only [Matrix.mul_assoc]
        _ = _ := by rw [hU, Matrix.mul_one, pow_succ]; simp only [Matrix.mul_assoc]
  rw [key k, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hU, Matrix.mul_one, Matrix.diagonal_pow, Matrix.trace_diagonal]
  simp


theorem generic_main (S : Set (Matrix D D ℂ)) (Crit : (ℕ → ℂ) → Prop)
    (hS : ∀ t : D, proj (Pi.single t (1 : ℂ) : D → ℂ) ∈ S)
    (hsound : ∀ ρ : Matrix D D ℂ, IsState ρ → Crit (fun k => (ρ ^ k).trace) → ρ ∉ convexHull ℝ S) :
    ∀ ρ : Matrix D D ℂ, IsState ρ → ¬ Crit (fun k => (ρ ^ k).trace) := by
  intro ρ hρ hC
  have hH := hρ.1.isHermitian
  set lam : D → ℝ := hH.eigenvalues with hlam
  have hnn : ∀ t, 0 ≤ lam t := fun t => hρ.1.eigenvalues_nonneg t
  have hsum : ∑ t, lam t = 1 := by
    have h1 := hH.trace_eq_sum_eigenvalues
    have h2 := hρ.2
    rw [h1] at h2
    have h3 : (((∑ t, lam t : ℝ)) : ℂ) = 1 := by rw [hlam]; push_cast; exact h2
    exact_mod_cast h3
  set σ : Matrix D D ℂ := diagonal (fun t => ((lam t : ℝ) : ℂ)) with hσ
  have hdecomp : σ = ∑ t, lam t • proj (Pi.single t (1 : ℂ) : D → ℂ) := by
    ext i j
    simp only [hσ, Matrix.sum_apply, Matrix.smul_apply, proj, vecMulVec_apply, diagonal_apply]
    by_cases h : i = j
    · subst h
      simp [Pi.single_apply, Finset.sum_ite_eq]
    · simp [h, Pi.single_apply]
  have hmem : σ ∈ convexHull ℝ S := by
    rw [hdecomp]
    exact (convex_convexHull ℝ S).sum_mem (fun t _ => hnn t) hsum
      (fun t _ => subset_convexHull ℝ S (hS t))
  have hstate : IsState σ := by
    refine ⟨?_, ?_⟩
    · rw [hσ]
      refine Matrix.posSemidef_diagonal_iff.mpr (fun t => ?_)
      exact_mod_cast hnn t
    · rw [hσ, Matrix.trace_diagonal]
      exact_mod_cast hsum
  have hmom : (fun k => (ρ ^ k).trace) = (fun k => (σ ^ k).trace) := by
    funext k
    rw [pow_spectral ρ hH k, hσ, Matrix.diagonal_pow, Matrix.trace_diagonal]
    simp [hlam, Pi.pow_apply]
  rw [hmom] at hC
  exact hsound σ hstate hC hmem

end generic

section qudit
variable {n q : ℕ} [NeZero q]

theorem omegaPow_add (a b : ZMod q) : omegaPow q a * omegaPow q b = omegaPow q (a + b) := by
  unfold omegaPow
  rw [← Complex.exp_add]
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hv : (a + b).val + q * ((a.val + b.val) / q) = a.val + b.val := by
    rw [ZMod.val_add]; exact Nat.mod_add_div _ _
  have h1 : (2 * Real.pi * Complex.I * ((a.val : ℂ) / q)) + 2 * Real.pi * Complex.I * ((b.val : ℂ) / q)
      = 2 * Real.pi * Complex.I * (((a + b).val : ℂ) / q) + (((a.val + b.val) / q : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have : ((a.val : ℂ) + b.val) = (a + b).val + q * (((a.val + b.val) / q : ℕ) : ℂ) := by exact_mod_cast hv.symm
    rw [show 2 * Real.pi * Complex.I * ((a.val : ℂ) / q) + 2 * Real.pi * Complex.I * ((b.val : ℂ) / q)
        = (2 * Real.pi * Complex.I / q) * ((a.val : ℂ) + b.val) by ring, this]
    field_simp
  rw [h1, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

theorem zdot_add' (z u t : Qudits n q) : zdot z (u + t) = zdot z u + zdot z t := by
  unfold zdot; simp [mul_add, Finset.sum_add_distrib]

theorem weylX_mul_weylZ (t z : Qudits n q) :
    weylX t * weylZ z = omegaPow q (-(zdot z t)) • (weylZ z * weylX t) := by
  ext s u
  simp only [weylX, weylZ, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, one_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  by_cases h : s = u + t
  · subst h
    simp only [if_true]
    rw [zdot_add', omegaPow_add]
    congr 1
    ring
  · simp [h]

theorem weylX_comm (t x : Qudits n q) : weylX t * weylX x = weylX x * weylX t := by
  ext s u
  simp only [weylX, Matrix.mul_apply]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_eq]
  rw [add_right_comm]


theorem weylX_star_mul (t : Qudits n q) : star (weylX t) * weylX t = 1 := by
  ext s u
  simp [weylX, Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply]
  exact if_congr eq_comm rfl rfl

theorem weylX_mul_star (t : Qudits n q) : weylX t * star (weylX t) = 1 := by
  ext s u
  simp [weylX, Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply]
  simp only [show ∀ j, (u = j + t) = (j = u - t) from fun j => propext (by rw [eq_sub_iff_add_eq, eq_comm])]
  simp


def weylXU (t : Qudits n q) : unitaryGroup (Qudits n q) ℂ :=
  ⟨weylX t, Unitary.mem_iff.mpr ⟨weylX_star_mul t, weylX_mul_star t⟩⟩

theorem star_weylX (t : Qudits n q) : star (weylX t) = weylX (-t) := by
  ext s u
  simp [weylX, Matrix.star_apply]
  by_cases h : u = s + t
  · simp [h]
  · have : ¬ s = u + -t := by
      intro h2; apply h; rw [h2]; simp
    simp [h, this]

theorem weylXU_inv (t : Qudits n q) : (weylXU t)⁻¹ = weylXU (-t) := by
  apply Subtype.ext
  show star (weylX t) = weylX (-t)
  exact star_weylX t

theorem weylX_conj (t z x : Qudits n q) (a : ZMod q) :
    weylX t * (omegaPow q a • weylT z x) * weylX (-t) = omegaPow q (a + -(zdot z t)) • weylT z x := by
  have h1 : weylX t * weylX (-t) = 1 := by
    rw [← star_weylX]; exact weylX_mul_star t
  have h2 : weylX t * weylT z x = omegaPow q (-(zdot z t)) • (weylT z x * weylX t) := by
    unfold weylT
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, weylX_mul_weylZ]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, smul_smul, weylX_comm t x]
    rw [mul_comm]
  simp only [Matrix.mul_smul, Matrix.smul_mul]
  rw [h2]
  simp only [Matrix.smul_mul, Matrix.mul_assoc, h1, Matrix.mul_one, smul_smul]
  rw [mul_comm, omegaPow_add, add_comm]

theorem weylXU_mem_clifford (t : Qudits n q) : weylXU t ∈ cliffordQ n q := by
  have conj : ∀ (t : Qudits n q) (h : unitaryGroup (Qudits n q) ℂ), h ∈ hwSet n q →
      weylXU t * h * weylXU (-t) ∈ hwSet n q := by
    intro t h ⟨a, z, x, hh⟩
    refine ⟨a + -(zdot z t), z, x, ?_⟩
    show weylX t * (h : Matrix _ _ ℂ) * weylX (-t) = _
    rw [hh]; exact weylX_conj t z x a
  rw [cliffordQ, Subgroup.mem_set_normalizer_iff]
  intro h
  constructor
  · intro hh
    have := conj t h hh
    rwa [← weylXU_inv] at this
  · intro hh
    have := conj (-t) _ hh
    rw [neg_neg, ← weylXU_inv] at this
    simpa [mul_assoc] using this


theorem proj_single_mem_stabPureQ (t : Qudits n q) :
    proj (Pi.single t (1 : ℂ) : Qudits n q → ℂ) ∈ stabPureQ n q := by
  refine ⟨weylXU t, weylXU_mem_clifford t, ?_⟩
  show _ = weylX t * proj (zeroKet n q) * star (weylX t)
  ext s u
  simp [weylX, Matrix.mul_apply, Matrix.star_apply, proj, zeroKet, vecMulVec_apply, Pi.single_apply]
  rw [Finset.sum_eq_single (0 : Qudits n q)]
  · simp
  · intro b _ hb; simp [hb]
  · simp

end qudit


section qubit
variable {n : ℕ}

theorem pauliString_mul (σ τ : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    pauliString σ * pauliString τ = pauliString (fun k => σ k * τ k) := by
  ext x y
  simp only [pauliString, Matrix.mul_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  simp [Finset.prod_mul_distrib]

theorem pauliString_star (σ : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    star (pauliString σ) = pauliString (fun k => star (σ k)) := by
  ext x y
  simp [pauliString, Matrix.star_apply, map_prod]

theorem pauliString_smul (s : Fin n → ℂ) (σ : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    pauliString (fun k => s k • σ k) = (∏ k, s k) • pauliString σ := by
  ext x y
  simp [pauliString, Finset.prod_mul_distrib]

theorem pauliString_one : pauliString (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  ext x y
  simp only [pauliString, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp h
    rw [Finset.prod_eq_zero (Finset.mem_univ k)] <;> simp [hk, h]

/-- the single-qubit letter `1` or `X` -/
def xl (b : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ := if b = 0 then 1 else pauliX

theorem xl_mul (b : Fin 2) : xl b * xl b = 1 := by
  fin_cases b <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [xl, pauliX, Matrix.mul_apply, Fin.sum_univ_two])

theorem xl_star (b : Fin 2) : star (xl b) = xl b := by
  fin_cases b <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [xl, pauliX, Matrix.star_apply])

theorem xl_conj (b : Fin 2) (c : Fin 4) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ xl b * pauli1 c * xl b = s • pauli1 c := by
  fin_cases b <;> fin_cases c
  all_goals first
    | (refine ⟨1, Or.inl rfl, ?_⟩
       ext i j; fin_cases i <;> fin_cases j <;> simp [xl, pauli1, pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
       done)
    | (refine ⟨-1, Or.inr rfl, ?_⟩
       ext i j; fin_cases i <;> fin_cases j <;> simp [xl, pauli1, pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
       done)


def xs (t : Qubits n) : Op n := pauliString (fun k => xl (t k))

theorem xs_star (t : Qubits n) : star (xs t) = xs t := by
  unfold xs; rw [pauliString_star]; simp only [xl_star]

theorem xs_mul (t : Qubits n) : xs t * xs t = 1 := by
  unfold xs; rw [pauliString_mul]; simp only [xl_mul]; exact pauliString_one

def xsU (t : Qubits n) : unitaryGroup (Qubits n) ℂ :=
  ⟨xs t, Unitary.mem_iff.mpr ⟨by rw [xs_star]; exact xs_mul t, by rw [xs_star]; exact xs_mul t⟩⟩

theorem xsU_inv (t : Qubits n) : (xsU t)⁻¹ = xsU t := by
  apply Subtype.ext
  show star (xs t) = xs t
  exact xs_star t

theorem sign_prod (s : Fin n → ℂ) (h : ∀ k, s k = 1 ∨ s k = -1) : (∏ k, s k) = 1 ∨ (∏ k, s k) = -1 := by
  refine Finset.prod_induction s (fun p => p = 1 ∨ p = -1) ?_ (Or.inl rfl) (fun k _ => h k)
  rintro a b (rfl | rfl) (rfl | rfl) <;> simp

theorem xs_conj (t : Qubits n) (c : Fin 4) (a : Fin n → Fin 4) :
    xs t * ((Complex.I ^ (c : ℕ)) • pauliOp a) * xs t ∈
      {U : Op n | ∃ (c : Fin 4) (a : Fin n → Fin 4), U = (Complex.I ^ (c : ℕ)) • pauliOp a} := by
  have hs : ∀ k, ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ xl (t k) * pauli1 (a k) * xl (t k) = s • pauli1 (a k) :=
    fun k => xl_conj (t k) (a k)
  choose s hs1 hs2 using hs
  have h1 : xs t * pauliOp a * xs t = (∏ k, s k) • pauliOp a := by
    unfold xs pauliOp
    rw [pauliString_mul, pauliString_mul]
    simp only [hs2]
    exact pauliString_smul s _
  have h2 : xs t * ((Complex.I ^ (c : ℕ)) • pauliOp a) * xs t = (Complex.I ^ (c : ℕ)) • (xs t * pauliOp a * xs t) := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [h2, h1, smul_smul]
  rcases sign_prod s hs1 with h | h
  · exact ⟨c, a, by rw [h, mul_one]⟩
  · refine ⟨c + 2, a, ?_⟩
    rw [h]
    congr 1
    fin_cases c <;> simp [Fin.val_add] <;> norm_num [pow_succ, Complex.I_mul_I] <;> ring_nf <;> simp


theorem xsU_mem_clifford (t : Qubits n) : xsU t ∈ clifford n := by
  have conj : ∀ h : unitaryGroup (Qubits n) ℂ, h ∈ pauliGroupSet n → xsU t * h * xsU t ∈ pauliGroupSet n := by
    intro h ⟨c, a, hh⟩
    have := xs_conj t c a
    rw [← hh] at this
    obtain ⟨c', a', h'⟩ := this
    exact ⟨c', a', h'⟩
  rw [clifford, Subgroup.mem_set_normalizer_iff]
  intro h
  rw [xsU_inv]
  constructor
  · exact conj h
  · intro hh
    have := conj _ hh
    have hg : xsU t * xsU t = 1 := by
      have := mul_inv_cancel (xsU t)
      rwa [xsU_inv] at this
    have e : xsU t * (xsU t * h * xsU t) * xsU t = h := by
      calc xsU t * (xsU t * h * xsU t) * xsU t = (xsU t * xsU t) * h * (xsU t * xsU t) := by
            simp only [mul_assoc]
        _ = h := by rw [hg, one_mul, mul_one]
    rwa [e] at this


theorem proj_single_mem_stabPure (t : Qubits n) :
    proj (Pi.single t (1 : ℂ) : Qubits n → ℂ) ∈ stabPure n := by
  refine ⟨xsU t, xsU_mem_clifford t, ?_⟩
  show _ = xs t * proj (zeroKetQ n) * star (xs t)
  have hcol : ∀ x : Qubits n, xs t x 0 = if x = t then 1 else 0 := by
    intro x
    have hf : ∀ (a b : Fin 2), xl a b 0 = if b = a then 1 else 0 := by
      intro a b; fin_cases a <;> fin_cases b <;> simp [xl, pauliX, Matrix.one_apply] <;> rfl
    simp only [xs, pauliString, Pi.zero_apply, hf]
    by_cases h : x = t
    · subst h; simp
    · obtain ⟨k, hk⟩ := Function.ne_iff.mp h
      rw [Finset.prod_eq_zero (Finset.mem_univ k)] <;> simp [hk, h]
  ext s u
  simp only [Matrix.mul_apply, Matrix.star_apply, proj, zeroKetQ, vecMulVec_apply, Pi.star_apply]
  simp [ite_mul, mul_ite, Finset.sum_ite_eq', hcol, Pi.single_apply]
  by_cases h1 : u = t <;> by_cases h2 : s = t <;> simp [h1, h2]

end qubit

theorem main :
    (∀ (n q : ℕ) [Fact (Nat.Prime q)], q ≠ 2 → ∀ Crit : (ℕ → ℂ) → Prop,
      (∀ ρ : Matrix (Qudits n q) (Qudits n q) ℂ, IsState ρ → Crit (fun k => (ρ ^ k).trace) → ρ ∉ stabQ n q) →
      ∀ ρ : Matrix (Qudits n q) (Qudits n q) ℂ, IsState ρ → ¬ Crit (fun k => (ρ ^ k).trace)) ∧
    (∀ (n : ℕ) (Crit : (ℕ → ℂ) → Prop),
      (∀ ρ : FermiCap.Gaussian.Op n, IsState ρ → Crit (fun k => (ρ ^ k).trace) → ρ ∉ stab n) →
      ∀ ρ : FermiCap.Gaussian.Op n, IsState ρ → ¬ Crit (fun k => (ρ ^ k).trace)) := by
  refine ⟨?_, ?_⟩
  · intro n q _ _ Crit hC
    haveI : NeZero q := ⟨(Fact.out : Nat.Prime q).ne_zero⟩
    exact generic_main (stabPureQ n q) Crit (fun t => proj_single_mem_stabPureQ t) hC
  · intro n Crit hC
    exact generic_main (stabPure n) Crit (fun t => proj_single_mem_stabPure t) hC

end WitnessExpansion

theorem solution :
    (∀ (n q : ℕ) [Fact (Nat.Prime q)], q ≠ 2 → ∀ Crit : (ℕ → ℂ) → Prop,
      (∀ ρ : Matrix (WitnessExpansion.Qudits n q) (WitnessExpansion.Qudits n q) ℂ, WitnessExpansion.IsState ρ → Crit (fun k => (ρ ^ k).trace) → ρ ∉ WitnessExpansion.stabQ n q) →
      ∀ ρ : Matrix (WitnessExpansion.Qudits n q) (WitnessExpansion.Qudits n q) ℂ, WitnessExpansion.IsState ρ → ¬ Crit (fun k => (ρ ^ k).trace)) ∧
    (∀ (n : ℕ) (Crit : (ℕ → ℂ) → Prop),
      (∀ ρ : FermiCap.Gaussian.Op n, WitnessExpansion.IsState ρ → Crit (fun k => (ρ ^ k).trace) → ρ ∉ WitnessExpansion.stab n) →
      ∀ ρ : FermiCap.Gaussian.Op n, WitnessExpansion.IsState ρ → ¬ Crit (fun k => (ρ ^ k).trace)) :=
  WitnessExpansion.main
