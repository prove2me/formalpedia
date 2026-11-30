-- Prove2me | solution 1 for AgnosticTNS.Aux.S23.postselected_states
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:41:25.16746+00:00
-- url     : https://prove2.me/submissions/5014d370-b555-4ae7-bb33-ba408f9fddc7

import Mathlib
import Definitions.hex_1a.hex_ba.Def_AgnosticTNS_ptrace
open Matrix Classical
open scoped ComplexOrder

namespace AgnosticTNS.Aux.S23pf
open AgnosticTNS

section join
variable {n d : ℕ} (A : Finset (Fin n))

/-- glue a configuration of `A` and one of its complement -/
def join (a : ↥A → Fin d) (z : {i // i ∉ A} → Fin d) : Fin n → Fin d :=
  fun i => if h : i ∈ A then a ⟨i, h⟩ else z ⟨i, h⟩

lemma join_restrict (x : Fin n → Fin d) :
    join A (fun a => x a.1) (fun z => x z.1) = x := by
  funext i; unfold join; split_ifs <;> rfl

/-- split a configuration into its `A` part and its complement part -/
def splitE : (Fin n → Fin d) ≃ (↥A → Fin d) × ({i // i ∉ A} → Fin d) where
  toFun x := (fun a => x a.1, fun z => x z.1)
  invFun p := join A p.1 p.2
  left_inv x := join_restrict A x
  right_inv p := by
    obtain ⟨a, z⟩ := p
    ext i
    · simp [join, i.2]
    · simp [join, i.2]

lemma ptrace_eq (Xm : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) (a b : ↥A → Fin d) :
    ptrace A Xm a b = ∑ z : {i // i ∉ A} → Fin d, Xm (join A a z) (join A b z) := by
  unfold ptrace
  simp only [of_apply]
  -- reindex both sums by splitE
  rw [← (splitE A).symm.sum_comp]
  simp_rw [← (splitE A).symm.sum_comp]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · apply Finset.sum_congr rfl; intro z _
    rw [Fintype.sum_prod_type, Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single z]
      · rw [if_pos]; · rfl
        refine ⟨fun i => ?_, fun i => ?_, fun i hi => ?_⟩
        · simp [splitE, join, i.2]
        · simp [splitE, join, i.2]
        · simp [splitE, join, hi]
      · intro z' _ hz'
        rw [if_neg]; intro h
        apply hz'; funext i
        have := h.2.2 i.1 i.2
        simpa [splitE, join, i.2] using this.symm
      · simp
    · intro b' _ hb'
      apply Finset.sum_eq_zero; intro z' _
      rw [if_neg]; intro h
      apply hb'; funext i
      have := h.2.1 i
      simpa [splitE, join, i.2] using this
    · simp
  · intro a' _ ha'
    apply Finset.sum_eq_zero; intro z _
    apply Finset.sum_eq_zero; intro q _
    rw [if_neg]; intro h
    apply ha'; funext i
    have := h.1 i
    simpa [splitE, join, i.2] using this
  · simp

lemma ptrace_eq_sum (Xm : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) :
    ptrace A Xm = ∑ z : {i // i ∉ A} → Fin d,
      Xm.submatrix (fun a => join A a z) (fun a => join A a z) := by
  ext a b
  rw [ptrace_eq, Matrix.sum_apply]; rfl

lemma ptrace_psd {Xm : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ} (h : Xm.PosSemidef) :
    (ptrace A Xm).PosSemidef := by
  rw [ptrace_eq_sum]
  exact posSemidef_sum _ fun z _ => h.submatrix _

lemma trace_ptrace (Xm : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) :
    (ptrace A Xm).trace = Xm.trace := by
  simp only [trace, diag, ptrace_eq]
  rw [← Fintype.sum_prod_type', ← (splitE A).symm.sum_comp]
  rfl

end join


lemma trace_mul_psd_nonneg {ι : Type} [Fintype ι] {X Y : Matrix ι ι ℂ} (hX : X.PosSemidef)
    (hY : Y.PosSemidef) : 0 ≤ (X * Y).trace.re := by
  open scoped MatrixOrder in
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hY.nonneg
  rw [star_eq_conjTranspose, ← mul_assoc, trace_mul_comm, ← mul_assoc]
  exact (Complex.nonneg_iff.1 (hX.mul_mul_conjTranspose_same C).trace_nonneg).1

end AgnosticTNS.Aux.S23pf

open AgnosticTNS AgnosticTNS.Aux.S23pf in
theorem solution {n d : ℕ} (K ρ : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) (A : Finset (Fin n))
    (hρ : ρ.PosSemidef) (htr : ρ.trace.re = 1) (hK : (1 - Kᴴ * K).PosSemidef) :
    (ptrace A (K * ρ * Kᴴ)).PosSemidef ∧
    (ptrace A (K * ρ * Kᴴ)).trace.re = (K * ρ * Kᴴ).trace.re ∧
    0 ≤ (K * ρ * Kᴴ).trace.re ∧ (K * ρ * Kᴴ).trace.re ≤ 1 ∧
    (0 < (K * ρ * Kᴴ).trace.re →
      (((K * ρ * Kᴴ).trace.re⁻¹ : ℝ) • ptrace A (K * ρ * Kᴴ)).PosSemidef ∧
      (((K * ρ * Kᴴ).trace.re⁻¹ : ℝ) • ptrace A (K * ρ * Kᴴ)).trace.re = 1) := by
  set μ := (K * ρ * Kᴴ).trace.re with hμ
  have hpsd : (K * ρ * Kᴴ).PosSemidef := hρ.mul_mul_conjTranspose_same K
  have h1 : (ptrace A (K * ρ * Kᴴ)).PosSemidef := ptrace_psd A hpsd
  have h2 : (ptrace A (K * ρ * Kᴴ)).trace.re = μ := by rw [trace_ptrace]
  have h3 : 0 ≤ μ := (Complex.nonneg_iff.1 hpsd.trace_nonneg).1
  have h4 : μ ≤ 1 := by
    have e : μ = (Kᴴ * K * ρ).trace.re := by
      rw [hμ, Matrix.trace_mul_cycle, Matrix.mul_assoc]
    have h5 := trace_mul_psd_nonneg hK hρ
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re, htr] at h5
    linarith
  refine ⟨h1, h2, h3, h4, fun hpos => ⟨?_, ?_⟩⟩
  · exact h1.smul (by positivity)
  · rw [Matrix.trace_smul]
    rw [show (μ⁻¹ • (ptrace A (K * ρ * Kᴴ)).trace).re = μ⁻¹ * (ptrace A (K * ρ * Kᴴ)).trace.re by
      simp [Complex.smul_re]]
    rw [h2]; field_simp
