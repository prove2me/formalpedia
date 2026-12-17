-- Prove2me | solution 1 for DissipativeQC.Clock.steady_state
-- status  : ACCEPTED   (prove)
-- author  : @malharmanek
-- created : 2026-12-17T10:10:32.581529+00:00
-- url     : https://prove2.me/submissions/830f24a7-b5ee-45dc-b393-7241e77c636d

import Definitions.hex_9d.hex_e9.Def_DissipativeQC_Clock_Model

noncomputable section
open scoped Matrix Kronecker ComplexConjugate ComplexOrder

namespace HistorySteady

open DissipativeQC.Clock Matrix

variable {N T : ℕ}

theorem kron_single_mul (A B : Matrix (Qubits N) (Qubits N) ℂ) (a b c d : Fin (T + 1)) :
    (A ⊗ₖ single a b (1 : ℂ)) * (B ⊗ₖ single c d (1 : ℂ)) =
      if b = c then (A * B) ⊗ₖ single a d (1 : ℂ) else 0 := by
  rw [← Matrix.mul_kronecker_mul]
  split_ifs with h
  · subst h
    rw [single_mul_single_same, one_mul]
  · rw [single_mul_single_of_ne (h := h), Matrix.kronecker_zero]

theorem conjTranspose_kron_single (A : Matrix (Qubits N) (Qubits N) ℂ) (a b : Fin (T + 1)) :
    (A ⊗ₖ single a b (1 : ℂ))ᴴ = Aᴴ ⊗ₖ single b a (1 : ℂ) := by
  rw [Matrix.conjTranspose_kronecker]
  congr 1
  ext i j
  by_cases h1 : b = i <;> by_cases h2 : a = j <;> simp [Matrix.single, h1, h2]

/-- The history projector `|ψ_t⟩⟨ψ_t|`. -/
def P (U : Fin T → Matrix (Qubits N) (Qubits N) ℂ) (t : Fin (T + 1)) :
    Matrix (Qubits N) (Qubits N) ℂ :=
  vecMulVec (histVec U t) (star (histVec U t))

theorem P_herm (U : Fin T → Matrix (Qubits N) (Qubits N) ℂ) (t : Fin (T + 1)) :
    (P U t)ᴴ = P U t := by
  ext i j
  simp [P, vecMulVec, Matrix.conjTranspose_apply, mul_comm]

theorem mul_rho0 (U : Fin T → Matrix (Qubits N) (Qubits N) ℂ)
    (A : Matrix (Qubits N) (Qubits N) ℂ) (a b : Fin (T + 1)) :
    (A ⊗ₖ single a b (1 : ℂ)) * rho0 U = ((T : ℂ) + 1)⁻¹ • ((A * P U b) ⊗ₖ single a b (1 : ℂ)) := by
  rw [rho0, Matrix.mul_smul, Matrix.mul_sum]
  congr 1
  simp only [kron_single_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, P]

theorem rho0_mul (U : Fin T → Matrix (Qubits N) (Qubits N) ℂ)
    (A : Matrix (Qubits N) (Qubits N) ℂ) (a b : Fin (T + 1)) :
    rho0 U * (A ⊗ₖ single a b (1 : ℂ)) = ((T : ℂ) + 1)⁻¹ • ((P U a * A) ⊗ₖ single a b (1 : ℂ)) := by
  rw [rho0, Matrix.smul_mul, Matrix.sum_mul]
  congr 1
  simp only [kron_single_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, P]

theorem gatePrefix_zero (U : Fin T → Matrix (Qubits N) (Qubits N) ℂ) :
    gatePrefix U 0 = 1 := by
  simp [gatePrefix]

theorem prod_reverse_ofFn_succ {M : Type*} [Monoid M] {n : ℕ} (f : Fin (n + 1) → M) :
    (List.ofFn f).reverse.prod =
      f (Fin.last n) * (List.ofFn fun i : Fin n => f i.castSucc).reverse.prod := by
  rw [List.ofFn_succ']
  simp [List.concat_eq_append]

theorem gatePrefix_succ (U : Fin T → Matrix (Qubits N) (Qubits N) ℂ) (t : Fin T) :
    gatePrefix U t.succ = U t * gatePrefix U t.castSucc := by
  unfold gatePrefix
  exact prod_reverse_ofFn_succ (n := t.val) (fun k => U ⟨k.val, lt_of_lt_of_le k.isLt t.isLt⟩)

theorem gatePrefix_unitary (U : Fin T → Matrix (Qubits N) (Qubits N) ℂ)
    (hU : ∀ t, U t ∈ Matrix.unitaryGroup (Qubits N) ℂ) (t : Fin (T + 1)) :
    gatePrefix U t ∈ Matrix.unitaryGroup (Qubits N) ℂ := by
  unfold gatePrefix
  apply Submonoid.list_prod_mem
  intro x hx
  rw [List.mem_reverse, List.mem_ofFn] at hx
  obtain ⟨k, rfl⟩ := hx
  exact hU _

theorem histVec_succ (U : Fin T → Matrix (Qubits N) (Qubits N) ℂ) (t : Fin T) :
    histVec U t.succ = U t *ᵥ histVec U t.castSucc := by
  simp only [histVec, gatePrefix_succ, Matrix.mulVec_mulVec]

theorem P_succ (U : Fin T → Matrix (Qubits N) (Qubits N) ℂ) (t : Fin T) :
    P U t.succ = U t * P U t.castSucc * (U t)ᴴ := by
  simp only [P, histVec_succ, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]

theorem trace_P (U : Fin T → Matrix (Qubits N) (Qubits N) ℂ)
    (hU : ∀ t, U t ∈ Matrix.unitaryGroup (Qubits N) ℂ) (t : Fin (T + 1)) :
    (P U t).trace = 1 := by
  have hG := Matrix.mem_unitaryGroup_iff'.mp (gatePrefix_unitary U hU t)
  rw [P, Matrix.trace_vecMulVec, dotProduct_comm, histVec, Matrix.star_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.star_eq_conjTranspose, hG,
    Matrix.vecMul_one]
  simp [dotProduct, Pi.single_apply]

theorem lower_P0 (U : Fin T → Matrix (Qubits N) (Qubits N) ℂ) (i : Fin N) :
    lowerAt i * P U 0 = 0 := by
  have hv : lowerAt i *ᵥ histVec U 0 = 0 := by
    rw [histVec, gatePrefix_zero, Matrix.one_mulVec]
    ext x
    simp only [Matrix.mulVec, dotProduct, lowerAt, Matrix.of_apply, Pi.single_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, Pi.zero_apply]
    simp
  rw [P, Matrix.mul_vecMulVec, hv, Matrix.zero_vecMulVec]

end HistorySteady

open DissipativeQC.Clock HistorySteady Matrix

theorem solution (N T : ℕ)
    (U : Fin T → Matrix (Qubits N) (Qubits N) ℂ)
    (hU : ∀ t, U t ∈ Matrix.unitaryGroup (Qubits N) ℂ) :
    dqcGen U (rho0 U) = 0 ∧ (rho0 U).PosSemidef ∧ (rho0 U).trace = 1 := by
  set c : ℂ := ((T : ℂ) + 1)⁻¹ with hc
  have hc0 : (0 : ℂ) ≤ c := by
    rw [hc, show ((T : ℂ) + 1)⁻¹ = (((T : ℝ) + 1)⁻¹ : ℝ) by push_cast; rfl]
    exact Complex.zero_le_real.mpr (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · -- every Lindblad term vanishes
    unfold dqcGen lindbladian
    simp only [LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.add_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply]
    apply Finset.sum_eq_zero
    intro k _
    rcases k with i | t
    · -- reset at clock time zero
      simp only [jumpOps, Sum.elim_inl, resetOp]
      have h1 : (lowerAt i ⊗ₖ single (0 : Fin (T + 1)) 0 (1 : ℂ)) * rho0 U = 0 := by
        rw [mul_rho0, lower_P0, Matrix.zero_kronecker, smul_zero]
      have h2 : rho0 U * (lowerAt i ⊗ₖ single (0 : Fin (T + 1)) 0 (1 : ℂ))ᴴ = 0 := by
        rw [conjTranspose_kron_single, rho0_mul]
        have : P U 0 * (lowerAt i)ᴴ = 0 := by
          rw [← P_herm, ← Matrix.conjTranspose_mul, lower_P0, Matrix.conjTranspose_zero]
        rw [this, Matrix.zero_kronecker, smul_zero]
      rw [h2, Matrix.mul_zero, Matrix.mul_assoc, h1, Matrix.mul_zero, ← Matrix.mul_assoc, h2,
        Matrix.zero_mul]
      simp
    · -- a clock step: the two adjacent history components are swapped
      simp only [jumpOps, Sum.elim_inr, stepOp]
      set A := U t with hA
      set s0 : Fin (T + 1) := t.castSucc
      set s1 : Fin (T + 1) := t.succ
      have hne : s0 ≠ s1 := (Fin.castSucc_lt_succ : t.castSucc < t.succ).ne
      have hne' : s1 ≠ s0 := hne.symm
      have hAA : A * Aᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (hU t)
      have hAA' : Aᴴ * A = 1 := Matrix.mem_unitaryGroup_iff'.mp (hU t)
      set L := A ⊗ₖ single s1 s0 (1 : ℂ) + Aᴴ ⊗ₖ single s0 s1 (1 : ℂ) with hL
      have hLh : Lᴴ = L := by
        rw [hL, Matrix.conjTranspose_add, conjTranspose_kron_single, conjTranspose_kron_single,
          Matrix.conjTranspose_conjTranspose]
        exact add_comm _ _
      have hLL : L * L = (1 : Matrix (Qubits N) (Qubits N) ℂ) ⊗ₖ single s1 s1 (1 : ℂ) +
          (1 : Matrix (Qubits N) (Qubits N) ℂ) ⊗ₖ single s0 s0 (1 : ℂ) := by
        rw [hL, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, kron_single_mul, kron_single_mul,
          kron_single_mul, kron_single_mul, if_neg hne, if_pos rfl, if_pos rfl, if_neg hne', hAA,
          hAA']
        abel
      have hρL : rho0 U * L = c • ((P U s1 * A) ⊗ₖ single s1 s0 (1 : ℂ) +
          (P U s0 * Aᴴ) ⊗ₖ single s0 s1 (1 : ℂ)) := by
        rw [hL, Matrix.mul_add, rho0_mul, rho0_mul, smul_add]
      have hLY : ∀ Y : Matrix (Qubits N) (Qubits N) ℂ,
          L * (Y ⊗ₖ single s1 s0 (1 : ℂ)) = (Aᴴ * Y) ⊗ₖ single s0 s0 (1 : ℂ) := fun Y => by
        rw [hL, Matrix.add_mul, kron_single_mul, kron_single_mul, if_neg hne, if_pos rfl, zero_add]
      have hLY' : ∀ Y : Matrix (Qubits N) (Qubits N) ℂ,
          L * (Y ⊗ₖ single s0 s1 (1 : ℂ)) = (A * Y) ⊗ₖ single s1 s1 (1 : ℂ) := fun Y => by
        rw [hL, Matrix.add_mul, kron_single_mul, kron_single_mul, if_pos rfl, if_neg hne', add_zero]
      have hP1 : P U s1 = A * P U s0 * Aᴴ := P_succ U t
      have hP0 : Aᴴ * (P U s1 * A) = P U s0 := by
        rw [hP1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hAA', Matrix.one_mul,
          Matrix.mul_assoc, hAA', Matrix.mul_one]
      have hP1' : A * (P U s0 * Aᴴ) = P U s1 := by rw [hP1, Matrix.mul_assoc]
      have hLρL : L * (rho0 U * L) = c • (P U s0 ⊗ₖ single s0 s0 (1 : ℂ) +
          P U s1 ⊗ₖ single s1 s1 (1 : ℂ)) := by
        rw [hρL, Matrix.mul_smul, Matrix.mul_add, hLY, hLY', hP0, hP1']
      have hLLρ : L * L * rho0 U = c • (P U s1 ⊗ₖ single s1 s1 (1 : ℂ) +
          P U s0 ⊗ₖ single s0 s0 (1 : ℂ)) := by
        rw [hLL, Matrix.add_mul, mul_rho0, mul_rho0, Matrix.one_mul, Matrix.one_mul, smul_add]
      have hρLL : rho0 U * (L * L) = c • (P U s1 ⊗ₖ single s1 s1 (1 : ℂ) +
          P U s0 ⊗ₖ single s0 s0 (1 : ℂ)) := by
        rw [hLL, Matrix.mul_add, rho0_mul, rho0_mul, Matrix.mul_one, Matrix.mul_one, smul_add]
      rw [hLh, hLρL, hLLρ, hρLL, add_comm (P U s0 ⊗ₖ _), ← two_smul ℂ, smul_smul]
      norm_num
  · -- positivity
    rw [rho0]
    refine Matrix.PosSemidef.smul ?_ hc0
    refine Matrix.posSemidef_sum _ fun s _ => ?_
    refine (Matrix.posSemidef_vecMulVec_self_star _).kronecker ?_
    rw [← Matrix.diagonal_single]
    exact Matrix.PosSemidef.diagonal fun j => by
      by_cases h : j = s <;> simp [Pi.single_apply, h]
  · -- unit trace
    rw [rho0, Matrix.trace_smul, Matrix.trace_sum]
    simp only [Matrix.trace_kronecker, Matrix.trace_single_eq_same, mul_one]
    have hPt : ∀ s, (vecMulVec (histVec U s) (star (histVec U s))).trace = 1 :=
      fun s => trace_P U hU s
    simp only [hPt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      smul_eq_mul]
    push_cast
    field_simp
