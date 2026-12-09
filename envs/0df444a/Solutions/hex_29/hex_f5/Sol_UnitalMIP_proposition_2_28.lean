-- Prove2me | solution 1 for UnitalMIP.proposition_2_28
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-09T01:28:14.422687+00:00
-- url     : https://prove2.me/submissions/f217a0e0-f232-4c6f-bcf8-829ce46169d1

import Mathlib
import Definitions.hex_28.hex_d6.Def_UnitalMIP_HasMaxMixedMarginals
import Definitions.hex_43.hex_90.Def_UnitalMIP_canonicalState
import Definitions.hex_a1.hex_ab.Def_UnitalMIP_omegaInf
import Definitions.hex_12.hex_d3.Def_UnitalMIP_pauliString
import Definitions.hex_48.hex_e5.Def_UnitalMIP_rhoMax


/- ============ Lemmas.lean ============ -/

open scoped Matrix ComplexOrder BigOperators
open UnitalMIP
namespace M3
set_option maxHeartbeats 800000

lemma pauli_trace_mul (a b : Fin 2 × Fin 2) :
    (pauli a * pauli b).trace = if a = b then 2 else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [pauli, Matrix.trace, Fin.sum_univ_two] <;> ring

lemma pauli_kron_trace_mul (a b x : Fin 2 × Fin 2) :
    (Matrix.kronecker (pauli a) (pauli b)ᵀ * Matrix.kronecker (pauli x) (pauli x)ᵀ).trace =
    (pauli a * pauli x).trace * ((pauli b)ᵀ * (pauli x)ᵀ).trace := by
  calc
    _ = (Matrix.kronecker (pauli a * pauli x) ((pauli b)ᵀ * (pauli x)ᵀ)).trace :=
      congrArg Matrix.trace (Matrix.mul_kronecker_mul (pauli a) (pauli x) (pauli b)ᵀ (pauli x)ᵀ).symm
    _ = _ := Matrix.trace_kronecker _ _

lemma local_corr (lam : Fin 2 × Fin 2 → ℝ) (a b : Fin 2 × Fin 2) :
    Matrix.trace (Matrix.kronecker (pauli a) (pauli b)ᵀ * canonicalState lam) =
      if a = b then (lam a : ℂ) else 0 := by
  simp only [canonicalState, Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_smul,
    Matrix.trace_sum, smul_eq_mul]
  simp_rw [pauli_kron_trace_mul]
  simp only [← Matrix.transpose_mul, Matrix.trace_transpose, pauli_trace_mul]
  by_cases h : a = b
  · subst b
    simp [Finset.sum_ite_eq', mul_assoc]
    ring
  · simp [h]

lemma corrChannel_canonical (lam : Fin 2 × Fin 2 → ℝ) (s : Fin 2 × Fin 2) :
    corrChannel (canonicalState lam) (pauli s) = (lam s : ℂ) • pauli s := by
  fin_cases s <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [corrChannel, canonicalState, pauli, Matrix.trace, Matrix.mul_apply,
      Matrix.kronecker, Matrix.single, Fin.sum_univ_two, Fintype.sum_prod_type,
      Finset.sum_add_distrib, Finset.mul_sum, Matrix.sum_apply] <;> ring

end M3


/- ============ TensorTrace.lean ============ -/

open scoped Matrix ComplexOrder BigOperators
open UnitalMIP
open M3
namespace M3

lemma sum_four_prod {n : ℕ} {dA dB : Type} [Fintype dA] [Fintype dB]
    (f : Fin n → (dA × dB) → (dA × dB) → ℂ) :
    (∑ p : (Fin n → dA) × (Fin n → dB), ∑ q : (Fin n → dA) × (Fin n → dB),
      ∏ i, f i (p.1 i, p.2 i) (q.1 i, q.2 i)) =
      ∏ i, ∑ x : dA × dB, ∑ y : dA × dB, f i x y := by
  classical
  let e : (((Fin n → dA) × (Fin n → dB)) × ((Fin n → dA) × (Fin n → dB))) ≃
      (Fin n → ((dA × dB) × (dA × dB))) :=
    { toFun := fun z i => ((z.1.1 i, z.1.2 i), (z.2.1 i, z.2.2 i))
      invFun := fun g => ((fun i => (g i).1.1, fun i => (g i).1.2),
        (fun i => (g i).2.1, fun i => (g i).2.2))
      left_inv := by intro z; rfl
      right_inv := by intro g; ext i <;> simp }
  calc
    _ = ∑ z : ((Fin n → dA) × (Fin n → dB)) × ((Fin n → dA) × (Fin n → dB)),
        ∏ i, f i (z.1.1 i, z.1.2 i) (z.2.1 i, z.2.2 i) :=
      (Fintype.sum_prod_type _).symm
    _ = ∑ g : Fin n → ((dA × dB) × (dA × dB)),
        ∏ i, f i (g i).1 (g i).2 := by
      apply Fintype.sum_equiv e
      intro z
      rfl
    _ = ∑ g ∈ Fintype.piFinset (fun _ : Fin n => (Finset.univ : Finset ((dA × dB) × (dA × dB)))),
        ∏ i, f i (g i).1 (g i).2 := by simp
    _ = ∏ i, ∑ z : (dA × dB) × (dA × dB), f i z.1 z.2 := by
      simpa using Finset.sum_prod_piFinset (Finset.univ : Finset ((dA × dB) × (dA × dB)))
        (fun i z => f i z.1 z.2)
    _ = _ := by simp only [Fintype.sum_prod_type]

lemma tensorPowFam_trace_mul {n : ℕ} {dA dB : Type} [Fintype dA] [Fintype dB]
    (σ : Fin n → Matrix (dA × dB) (dA × dB) ℂ)
    (ρ : Matrix (dA × dB) (dA × dB) ℂ) :
    Matrix.trace ((Matrix.of fun p q => ∏ i, σ i (p.1 i, p.2 i) (q.1 i, q.2 i)) * tensorPow ρ n) =
      ∏ i, Matrix.trace (σ i * ρ) := by
  classical
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, tensorPow, Matrix.of_apply]
  simp_rw [← Finset.prod_mul_distrib]
  exact sum_four_prod (fun i x y => σ i x y * ρ y x)

lemma pauliString_kronecker_eq {n : ℕ} (α β : Fin n → Fin 2 × Fin 2) :
    Matrix.kronecker (pauliString α) (pauliString β)ᵀ =
      Matrix.of fun p q => ∏ i,
        Matrix.kronecker (pauli (α i)) (pauli (β i))ᵀ
          (p.1 i, p.2 i) (q.1 i, q.2 i) := by
  ext p q
  simp [Matrix.kronecker, pauliString, ← Finset.prod_mul_distrib]

lemma canonical_tensor_corr (lam : Fin 2 × Fin 2 → ℝ) (n : ℕ)
    (α β : Fin n → Fin 2 × Fin 2) :
    Matrix.trace (Matrix.kronecker (pauliString α) (pauliString β)ᵀ *
        tensorPow (canonicalState lam) n) =
      if α = β then ∏ i, ((lam (α i) : ℝ) : ℂ) else 0 := by
  classical
  rw [pauliString_kronecker_eq, tensorPowFam_trace_mul]
  simp_rw [local_corr]
  by_cases h : α = β
  · subst β
    simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

end M3


/- ============ Game.lean ============ -/

open scoped Matrix ComplexOrder BigOperators
open UnitalMIP
open M3
namespace M3

lemma sum_pair_prod {n : ℕ} {dA dB : Type} [Fintype dA] [Fintype dB]
    (f : Fin n → (dA × dB) → ℂ) :
    (∑ r : (Fin n → dA) × (Fin n → dB), ∏ i, f i (r.1 i, r.2 i)) =
      ∏ i, ∑ x, f i x := by
  classical
  let e : ((Fin n → dA) × (Fin n → dB)) ≃ (Fin n → dA × dB) :=
    { toFun := fun r i => (r.1 i, r.2 i)
      invFun := fun g => (fun i => (g i).1, fun i => (g i).2)
      left_inv := by intro r; rfl
      right_inv := by intro g; ext i <;> simp }
  calc
    _ = ∑ g : Fin n → dA × dB, ∏ i, f i (g i) := by
      apply Fintype.sum_equiv e
      intro r
      rfl
    _ = ∑ g ∈ Fintype.piFinset (fun _ : Fin n => (Finset.univ : Finset (dA × dB))),
        ∏ i, f i (g i) := by simp
    _ = _ := Finset.sum_prod_piFinset Finset.univ f

lemma tensorPow_mul {n : ℕ} {dA dB : Type} [Fintype dA] [Fintype dB]
    (A B : Matrix (dA × dB) (dA × dB) ℂ) :
    tensorPow (A * B) n = tensorPow A n * tensorPow B n := by
  classical
  ext p q
  simp only [tensorPow, Matrix.of_apply, Matrix.mul_apply]
  simp_rw [← Finset.prod_mul_distrib]
  symm
  exact sum_pair_prod (fun i z => A (p.1 i, p.2 i) z * B z (q.1 i, q.2 i))

lemma tensorPow_one_qubit {n : ℕ} :
    tensorPow (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) n = 1 := by
  classical
  ext p q
  simp only [tensorPow, Matrix.of_apply]
  by_cases h : p = q
  · subst q
    simp [Matrix.one_apply]
  · rw [Matrix.one_apply, if_neg h]
    by_cases h1 : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := fun h2 => h (Prod.ext h1 h2)
      obtain ⟨i, hi⟩ := Function.ne_iff.mp h2
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [Matrix.one_apply, hi]
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp h1
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [Matrix.one_apply, hi]

lemma tensorPow_conjTranspose {n : ℕ} {dA dB : Type} [Fintype dA] [Fintype dB]
    (A : Matrix (dA × dB) (dA × dB) ℂ) :
    (tensorPow A n)ᴴ = tensorPow Aᴴ n := by
  classical
  ext p q
  simp [tensorPow, Matrix.conjTranspose_apply, map_prod]

lemma kronPow_mul {n : ℕ} (U V : Matrix (Fin 2) (Fin 2) ℂ) :
    kronPow (U * V) = (kronPow U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) * kronPow V := by
  classical
  ext x y
  simp only [kronPow, Matrix.of_apply, Matrix.mul_apply]
  simp_rw [← Finset.prod_mul_distrib]
  symm
  simpa using Finset.sum_prod_piFinset (Finset.univ : Finset (Fin 2))
    (fun i z => U (x i) z * V z (y i))

lemma kronPow_one {n : ℕ} :
    kronPow (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) := by
  classical
  ext x y
  simp only [kronPow, Matrix.of_apply]
  by_cases h : x = y
  · subst y
    simp [Matrix.one_apply]
  · rw [Matrix.one_apply, if_neg h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [Matrix.one_apply, hi]

lemma kronPow_conjTranspose {n : ℕ} (U : Matrix (Fin 2) (Fin 2) ℂ) :
    (kronPow U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)ᴴ = kronPow Uᴴ := by
  classical
  ext x y
  simp [kronPow, Matrix.conjTranspose_apply, map_prod]

lemma kronPow_transpose {n : ℕ} (U : Matrix (Fin 2) (Fin 2) ℂ) :
    (kronPow U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)ᵀ = kronPow Uᵀ := by
  classical
  ext x y
  simp [kronPow]

lemma kronPow_map_star {n : ℕ} (U : Matrix (Fin 2) (Fin 2) ℂ) :
    kronPow (U.map (starRingEnd ℂ)) =
      (kronPow U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ).map star := by
  classical
  ext x y
  simp [kronPow, map_prod]

lemma kronecker_kronPow {n : ℕ} (U V : Matrix (Fin 2) (Fin 2) ℂ) :
    tensorPow (Matrix.kronecker U V) n =
      Matrix.kronecker (kronPow U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (kronPow V) := by
  classical
  ext p q
  simp [tensorPow, kronPow, Matrix.kronecker, ← Finset.prod_mul_distrib]

lemma kronPow_mem_unitary {n : ℕ} {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    (kronPow U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) ∈
      Matrix.unitaryGroup (Fin n → Fin 2) ℂ := by
  constructor
  · rw [Matrix.star_eq_conjTranspose, kronPow_conjTranspose, ← kronPow_mul]
    rw [show Uᴴ * U = 1 from (Matrix.mem_unitaryGroup_iff'.mp hU), kronPow_one]
  · rw [Matrix.star_eq_conjTranspose, kronPow_conjTranspose, ← kronPow_mul]
    rw [show U * Uᴴ = 1 from (Matrix.mem_unitaryGroup_iff.mp hU), kronPow_one]

lemma tensorPow_mem_unitary {n : ℕ} {W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) :
    tensorPow W n ∈ Matrix.unitaryGroup ((Fin n → Fin 2) × (Fin n → Fin 2)) ℂ := by
  constructor
  · rw [Matrix.star_eq_conjTranspose, tensorPow_conjTranspose, ← tensorPow_mul]
    rw [show Wᴴ * W = 1 from (Matrix.mem_unitaryGroup_iff'.mp hW), tensorPow_one_qubit]
  · rw [Matrix.star_eq_conjTranspose, tensorPow_conjTranspose, ← tensorPow_mul]
    rw [show W * Wᴴ = 1 from (Matrix.mem_unitaryGroup_iff.mp hW), tensorPow_one_qubit]

lemma tensorPow_transport {ψ ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    {UA UB : Matrix (Fin 2) (Fin 2) ℂ}
    (h : Matrix.kronecker UA UB * ψ * (Matrix.kronecker UA UB)ᴴ = ρ) (n : ℕ) :
    tensorPow ρ n =
      Matrix.kronecker (kronPow UA : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (kronPow UB) *
        tensorPow ψ n *
        (Matrix.kronecker (kronPow UA : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (kronPow UB))ᴴ := by
  rw [← h, tensorPow_mul, tensorPow_mul, ← tensorPow_conjTranspose, kronecker_kronPow]

lemma bob_conjugate_transpose {n : ℕ} (UB : Matrix (Fin 2) (Fin 2) ℂ)
    (B : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    (kronPow (UB.map (starRingEnd ℂ)) * B * (kronPow (UB.map (starRingEnd ℂ)))ᴴ)ᵀ =
      (kronPow UB : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) * Bᵀ * (kronPow UB)ᴴ := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul]
  rw [Matrix.conjTranspose_transpose, ← kronPow_map_star]
  simp only [Matrix.map_map]
  have hconj : UB.map ((starRingEnd ℂ : ℂ → ℂ) ∘ (starRingEnd ℂ : ℂ → ℂ)) = UB := by
    ext i j
    simp
  rw [hconj, kronPow_transpose, kronPow_conjTranspose]
  have htrans : (UB.map (starRingEnd ℂ))ᵀ = UBᴴ := by rfl
  rw [htrans, Matrix.mul_assoc]

end M3


/- ============ Value.lean ============ -/

open scoped Matrix MatrixOrder ComplexOrder BigOperators
open UnitalMIP
open M3
namespace M3

lemma povm_conjugate {n : ℕ} {X A : Type} [Fintype A]
    (SA : X → MIPRE.POVM A (Fin n → Fin 2))
    {U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ) :
    (∀ x, (∀ a, (U * povmMats SA x a * Uᴴ).PosSemidef) ∧
      ∑ a, U * povmMats SA x a * Uᴴ = 1) := by
  intro x
  constructor
  · intro a
    have h := (SA x).nonneg a
    change (0 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) ≤ povmMats SA x a at h
    rw [Matrix.le_iff, sub_zero] at h
    exact h.mul_mul_conjTranspose_same U
  · have hnorm : ∑ a, povmMats SA x a = 1 := by
      simpa [povmMats] using congrArg
        (fun M : selfAdjoint (Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) =>
          (M : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)) (SA x).normalized
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, hnorm, Matrix.mul_one]
    exact Matrix.mem_unitaryGroup_iff.mp hU

lemma trace_simultaneous_conjugation {d : Type} [Fintype d] [DecidableEq d]
    (W A ρ : Matrix d d ℂ) (hW : W ∈ Matrix.unitaryGroup d ℂ) :
    Matrix.trace ((W * A * Wᴴ) * (W * ρ * Wᴴ)) = Matrix.trace (A * ρ) := by
  have hleft : Wᴴ * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hW
  calc
    _ = Matrix.trace (W * (A * ρ) * Wᴴ) := by
      rw [show (W * A * Wᴴ) * (W * ρ * Wᴴ) = W * (A * ρ) * Wᴴ by
        calc
          _ = W * A * (Wᴴ * W) * ρ * Wᴴ := by noncomm_ring
          _ = _ := by rw [hleft]; noncomm_ring]
    _ = Matrix.trace (Wᴴ * (W * (A * ρ))) := by
      exact Matrix.trace_mul_comm _ _
    _ = _ := by rw [← Matrix.mul_assoc, hleft, Matrix.one_mul]

lemma kronecker_conjugates {dA dB : Type} [Fintype dA] [Fintype dB]
    (U : Matrix dA dA ℂ) (V : Matrix dB dB ℂ)
    (A : Matrix dA dA ℂ) (B : Matrix dB dB ℂ) :
    Matrix.kronecker (U * A * Uᴴ) (V * B * Vᴴ) =
      Matrix.kronecker U V * Matrix.kronecker A B * (Matrix.kronecker U V)ᴴ := by
  have h₁ := Matrix.mul_kronecker_mul U A V B
  have h₂ := Matrix.mul_kronecker_mul (U * A) Uᴴ (V * B) Vᴴ
  have hc : Matrix.kronecker Uᴴ Vᴴ = (Matrix.kronecker U V)ᴴ :=
    (Matrix.conjTranspose_kronecker U V).symm
  calc
    _ = Matrix.kronecker (U * A) (V * B) * Matrix.kronecker Uᴴ Vᴴ := h₂
    _ = (Matrix.kronecker U V * Matrix.kronecker A B) * Matrix.kronecker Uᴴ Vᴴ :=
      congrArg (fun Z => Z * Matrix.kronecker Uᴴ Vᴴ) h₁
    _ = _ := by rw [hc, Matrix.mul_assoc]

lemma transformed_povm_and_val
    {ψ ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    {UA UB : Matrix (Fin 2) (Fin 2) ℂ}
    (hUA : UA ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hUB : UB ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (h : Matrix.kronecker UA UB * ψ * (Matrix.kronecker UA UB)ᴴ = ρ) :
    ∀ (X Y A B : Type) [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
      (G : MIPRE.Game X Y A B) (n : ℕ), 1 ≤ n →
      ∀ (SA : X → MIPRE.POVM A (Fin n → Fin 2)) (SB : Y → MIPRE.POVM B (Fin n → Fin 2)),
        let C : X → A → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ := fun x a =>
          kronPow UA * povmMats SA x a * (kronPow UA)ᴴ
        let D : Y → B → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ := fun y b =>
          kronPow (UB.map (starRingEnd ℂ)) * povmMats SB y b *
            (kronPow (UB.map (starRingEnd ℂ)))ᴴ
        (∀ x, (∀ a, (C x a).PosSemidef) ∧ ∑ a, C x a = 1) ∧
        (∀ y, (∀ b, (D y b).PosSemidef) ∧ ∑ b, D y b = 1) ∧
        val G (tensorPow ρ n) C D =
          val G (tensorPow ψ n) (povmMats SA) (povmMats SB) := by
  intro X Y A B _ _ _ _ G n _ SA SB
  dsimp only
  have hUBconj : UB.map (starRingEnd ℂ) ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    Matrix.map_star_mem_unitaryGroup_iff.mpr hUB
  refine ⟨povm_conjugate SA (kronPow_mem_unitary hUA),
    povm_conjugate SB (kronPow_mem_unitary hUBconj), ?_⟩
  have hWlocal : Matrix.kronecker UA UB ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ :=
    Matrix.kronecker_mem_unitary hUA hUB
  have hWn : Matrix.kronecker
      (kronPow UA : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (kronPow UB) ∈
      Matrix.unitaryGroup ((Fin n → Fin 2) × (Fin n → Fin 2)) ℂ := by
    rw [← kronecker_kronPow]
    exact tensorPow_mem_unitary hWlocal
  unfold val
  dsimp only
  simp_rw [bob_conjugate_transpose]
  simp_rw [kronecker_conjugates]
  simp_rw [tensorPow_transport h n]
  simp_rw [trace_simultaneous_conjugation _ _ _ hWn]

end M3


/- ============ V_Canonical.lean ============ -/

open scoped Matrix Kronecker ComplexOrder BigOperators

namespace UnitalMIP

@[simp] lemma pauli_zero : pauli 0 = 1 := by
  simp [pauli]

lemma pauli_eq_X : pauli (1, 0) = !![0, 1; 1, 0] := by
  simp [pauli]

lemma pauli_eq_Z : pauli (0, 1) = !![1, 0; 0, -1] := by
  simp [pauli]

lemma pauli_eq_Y : pauli (1, 1) = !![0, -Complex.I; Complex.I, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]

@[simp] lemma pauli_hermitian (s : Fin 2 × Fin 2) : (pauli s)ᴴ = pauli s := by
  rcases s with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    ext k l <;> fin_cases k <;> fin_cases l <;>
      simp [pauli, Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

@[simp] lemma trace_pauli_mul_pauli (s t : Fin 2 × Fin 2) :
    Matrix.trace (pauli s * pauli t) = if s = t then 2 else 0 := by
  rcases s with ⟨i, j⟩
  rcases t with ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [pauli, Matrix.trace, Matrix.mul_apply,
      Fin.sum_univ_two] <;> ring

lemma trace_kronecker_mul_kronecker {d : Type} [Fintype d] [DecidableEq d]
    (A B C E : Matrix d d ℂ) :
    Matrix.trace (Matrix.kronecker A B * Matrix.kronecker C E) =
      Matrix.trace (A * C) * Matrix.trace (B * E) := by
  change Matrix.trace ((A ⊗ₖ B) * (C ⊗ₖ E)) = _
  rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]

lemma trace_pauliPair_mul_pauliPair (a b s t : Fin 2 × Fin 2) :
    Matrix.trace (Matrix.kronecker (pauli a) (pauli b)ᵀ *
      Matrix.kronecker (pauli s) (pauli t)ᵀ) =
        if a = s ∧ b = t then 4 else 0 := by
  rw [trace_kronecker_mul_kronecker, ← Matrix.transpose_mul,
    trace_pauli_mul_pauli, Matrix.trace_transpose, trace_pauli_mul_pauli]
  by_cases has : a = s <;> by_cases hbt : b = t <;> simp [has, hbt, eq_comm] <;> norm_num

abbrev G₂ := Fin 2 × Fin 2

noncomputable def pauliPair (p : G₂ × G₂) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.kronecker (pauli p.1) (pauli p.2)ᵀ

lemma trace_pauliPair_self (p q : G₂ × G₂) :
    Matrix.trace (pauliPair p * pauliPair q) = if p = q then 4 else 0 := by
  rcases p with ⟨a, b⟩
  rcases q with ⟨s, t⟩
  simp only [pauliPair, Prod.mk.injEq]
  rw [trace_pauliPair_mul_pauliPair]

lemma pauliPair_linearIndependent : LinearIndependent ℂ pauliPair := by
  rw [Fintype.linearIndependent_iff]
  intro c hc p
  have h := congrArg (fun M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ =>
    Matrix.trace (pauliPair p * M)) hc
  simp only [Matrix.mul_zero, Matrix.trace_zero] at h
  rw [Matrix.mul_sum] at h
  rw [Matrix.trace_sum] at h
  simp_rw [Matrix.mul_smul, Matrix.trace_smul, trace_pauliPair_self] at h
  simp only [mul_ite, mul_zero, smul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, mul_eq_mul_left_iff, OfNat.ofNat_ne_zero, or_false] at h
  exact (mul_eq_zero.mp h).resolve_right (by norm_num)

noncomputable def pauliPairBasis : Module.Basis (G₂ × G₂) ℂ
    (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :=
  basisOfLinearIndependentOfCardEqFinrank pauliPair_linearIndependent (by
    simp [Module.finrank_matrix])

@[simp] lemma pauliPairBasis_apply (p : G₂ × G₂) : pauliPairBasis p = pauliPair p := by
  rw [pauliPairBasis, coe_basisOfLinearIndependentOfCardEqFinrank]

lemma pauliPairBasis_repr (ψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (p : G₂ × G₂) :
    pauliPairBasis.repr ψ p =
      (1 / 4 : ℂ) * Matrix.trace (pauliPair p * ψ) := by
  have h : (4 : ℂ) * pauliPairBasis.repr ψ p = Matrix.trace (pauliPair p * ψ) := by
    calc
      (4 : ℂ) * pauliPairBasis.repr ψ p =
          ∑ q, pauliPairBasis.repr ψ q * Matrix.trace (pauliPair p * pauliPair q) := by
            simp [trace_pauliPair_self, mul_comm]
      _ = Matrix.trace (pauliPair p * ∑ q, pauliPairBasis.repr ψ q • pauliPair q) := by
            rw [Matrix.mul_sum, Matrix.trace_sum]
            simp_rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      _ = Matrix.trace (pauliPair p * ∑ q, pauliPairBasis.repr ψ q • pauliPairBasis q) := by
            simp only [pauliPairBasis_apply]
      _ = Matrix.trace (pauliPair p * ψ) := by rw [pauliPairBasis.sum_repr]
  calc
    pauliPairBasis.repr ψ p = (1 / 4 : ℂ) * (4 * pauliPairBasis.repr ψ p) := by ring
    _ = _ := by rw [h]

noncomputable def twoQubitExpansion (c : G₂ → G₂ → ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (1 / 4 : ℂ) • ∑ p : G₂ × G₂, c p.1 p.2 • pauliPair p

noncomputable def twoQubitCoeff (ψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (a b : G₂) : ℂ :=
  Matrix.trace (Matrix.kronecker (pauli a) (pauli b)ᵀ * ψ)

lemma twoQubitExpansion_twoQubitCoeff
    (ψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    twoQubitExpansion (twoQubitCoeff ψ) = ψ := by
  rw [twoQubitExpansion]
  change (1 / 4 : ℂ) • ∑ p : G₂ × G₂, twoQubitCoeff ψ p.1 p.2 • pauliPair p = ψ
  rw [Finset.smul_sum]
  simp_rw [smul_smul]
  change ∑ p : G₂ × G₂, ((1 / 4 : ℂ) * twoQubitCoeff ψ p.1 p.2) • pauliPair p = ψ
  have heq (p : G₂ × G₂) : (1 / 4 : ℂ) * twoQubitCoeff ψ p.1 p.2 = pauliPairBasis.repr ψ p := by
    rw [pauliPairBasis_repr]
    rfl
  simp_rw [heq, ← pauliPairBasis_apply]
  exact pauliPairBasis.sum_repr ψ

lemma pauliPair_hermitian (p : G₂ × G₂) : (pauliPair p)ᴴ = pauliPair p := by
  rw [pauliPair]
  change (((pauli p.1) ⊗ₖ (pauli p.2)ᵀ)ᴴ) = (pauli p.1) ⊗ₖ (pauli p.2)ᵀ
  rw [Matrix.conjTranspose_kronecker, pauli_hermitian]
  congr 1
  rcases p with ⟨a, b⟩
  simp only
  rcases b with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    ext k l <;> fin_cases k <;> fin_cases l <;>
      simp [pauli, Matrix.conjTranspose_apply, Matrix.transpose_apply,
        Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma twoQubitCoeff_re_of_hermitian {ψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hψ : ψᴴ = ψ) (a b : G₂) :
    ((twoQubitCoeff ψ a b).re : ℂ) = twoQubitCoeff ψ a b := by
  apply Complex.conj_eq_iff_re.mp
  change star (Matrix.trace (pauliPair (a, b) * ψ)) = Matrix.trace (pauliPair (a, b) * ψ)
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, pauliPair_hermitian, hψ]
  exact Matrix.trace_mul_comm ψ (pauliPair (a, b))

lemma trace_kronecker_one_right (A : Matrix (Fin 2) (Fin 2) ℂ)
    (ψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix.trace (Matrix.kronecker A 1 * ψ) = Matrix.trace (A * traceRight ψ) := by
  change Matrix.trace ((A ⊗ₖ 1) * ψ) = _
  simp [Matrix.trace, Matrix.mul_apply, Matrix.kronecker, Matrix.kroneckerMap,
    traceRight, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply,
    Finset.mul_sum, Finset.sum_mul]
  ring

lemma trace_kronecker_one_left (B : Matrix (Fin 2) (Fin 2) ℂ)
    (ψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix.trace (Matrix.kronecker 1 Bᵀ * ψ) =
      Matrix.trace (B * (QAlgorithms.traceLeft ψ)ᵀ) := by
  change Matrix.trace ((1 ⊗ₖ Bᵀ) * ψ) = _
  simp [Matrix.trace, Matrix.mul_apply, Matrix.kronecker, Matrix.kroneckerMap,
    QAlgorithms.traceLeft, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply,
    Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  ring

@[simp] lemma trace_pauli (a : G₂) : Matrix.trace (pauli a) = if a = 0 then 2 else 0 := by
  have h := trace_pauli_mul_pauli a 0
  simpa using h

lemma twoQubitCoeff_zero_zero {ψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (ht : Matrix.trace ψ = 1) : twoQubitCoeff ψ 0 0 = 1 := by
  change Matrix.trace (pauliPair (0, 0) * ψ) = 1
  simp [pauliPair]
  exact ht

lemma twoQubitCoeff_right_zero {ψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hmm : HasMaxMixedMarginals ψ) (a : G₂) (ha : a ≠ 0) :
    twoQubitCoeff ψ a 0 = 0 := by
  change Matrix.trace (Matrix.kronecker (pauli a) (pauli 0)ᵀ * ψ) = 0
  rw [pauli_zero, Matrix.transpose_one, trace_kronecker_one_right, hmm.1]
  simp [trace_pauli, ha, ntr]

lemma twoQubitCoeff_left_zero {ψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hmm : HasMaxMixedMarginals ψ) (b : G₂) (hb : b ≠ 0) :
    twoQubitCoeff ψ 0 b = 0 := by
  change Matrix.trace (Matrix.kronecker (pauli 0) (pauli b)ᵀ * ψ) = 0
  rw [pauli_zero, trace_kronecker_one_left, hmm.2]
  simp [trace_pauli, hb, ntr]

 def SupportedCorrelation (c : G₂ → G₂ → ℝ) : Prop :=
  c 0 0 = 1 ∧ (∀ a, a ≠ 0 → c a 0 = 0) ∧ (∀ b, b ≠ 0 → c 0 b = 0)

lemma exists_supportedCorrelation_expansion
    (ψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hψ : QAlgorithms.IsDensityMatrix ψ) (hmm : HasMaxMixedMarginals ψ) :
    ∃ c : G₂ → G₂ → ℝ, SupportedCorrelation c ∧
      twoQubitExpansion (fun a b => (c a b : ℂ)) = ψ := by
  let c : G₂ → G₂ → ℝ := fun a b => (twoQubitCoeff ψ a b).re
  have hc (a b : G₂) : ((c a b : ℝ) : ℂ) = twoQubitCoeff ψ a b :=
    twoQubitCoeff_re_of_hermitian hψ.1.1 a b
  have h00 : c 0 0 = 1 := by
    apply Complex.ofReal_injective
    rw [hc, twoQubitCoeff_zero_zero hψ.2]
    simp
  have hr (a : G₂) (ha : a ≠ 0) : c a 0 = 0 := by
    simp [c, twoQubitCoeff_right_zero hmm a ha]
  have hl (b : G₂) (hb : b ≠ 0) : c 0 b = 0 := by
    simp [c, twoQubitCoeff_left_zero hmm b hb]
  refine ⟨c, ⟨h00, hr, hl⟩, ?_⟩
  have heq : (fun a b => ((c a b : ℝ) : ℂ)) = twoQubitCoeff ψ := by
    funext a b
    exact hc a b
  rw [heq, twoQubitExpansion_twoQubitCoeff]

lemma mapStar_unitary {V : Matrix (Fin 2) (Fin 2) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    V.map (starRingEnd ℂ) ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hV ⊢
  have hh := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M.map (starRingEnd ℂ)) hV
  have h1 : (Vᴴ).map (starRingEnd ℂ) = Vᵀ := by
    ext i j
    simp [Matrix.conjTranspose_apply]
  have h2 : (V.map (starRingEnd ℂ))ᴴ = Vᵀ := by
    ext i j
    simp [Matrix.conjTranspose_apply]
  rw [Matrix.map_mul, h1] at hh
  simp at hh
  rw [h2]
  exact hh

lemma mapStar_conj_transpose (V P : Matrix (Fin 2) (Fin 2) ℂ) :
    V.map (starRingEnd ℂ) * Pᵀ * (V.map (starRingEnd ℂ))ᴴ =
      (V * P * Vᴴ)ᵀ := by
  have h1 : V.map (starRingEnd ℂ) = Vᴴᵀ := (Matrix.conjTranspose_transpose V).symm
  have h2 : (V.map (starRingEnd ℂ))ᴴ = Vᵀ := by
    ext i j
    simp [Matrix.conjTranspose_apply]
  rw [h2, h1]
  simp only [Matrix.transpose_mul, Matrix.conjTranspose_transpose, Matrix.mul_assoc]

end UnitalMIP


/- ============ V_RhoMax.lean ============ -/

open scoped Matrix ComplexOrder BigOperators
open Finset

namespace UnitalMIP

lemma pauli_expand (X : Matrix (Fin 2) (Fin 2) ℂ) :
    X = ∑ s : Fin 2 × Fin 2, ntr (pauli s * X) • pauli s := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ntr, pauli, Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two] <;> ring_nf <;> try simp only [Complex.I_sq] <;> ring

lemma pauli_hermitian_v_rhomax (s : Fin 2 × Fin 2) : (pauli s)ᴴ = pauli s := by
  fin_cases s <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
    ring_nf <;> try simp only [Complex.I_sq] <;> ring

lemma ntr_pauli_orthonormal (s t : Fin 2 × Fin 2) :
    ntr ((pauli s)ᴴ * pauli t) = if s = t then 1 else 0 := by
  fin_cases s <;> fin_cases t <;>
    simp [ntr, pauli, Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two] <;>
    ring_nf <;> try simp only [Complex.I_sq] <;> ring

noncomputable def pauliSign (s : Fin 2 × Fin 2) : ℂ :=
  if s = (1, 1) then -1 else 1

lemma pauli_transpose (s : Fin 2 × Fin 2) :
    (pauli s)ᵀ = pauliSign s • pauli s := by
  fin_cases s <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli, pauliSign, Matrix.transpose_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
    ring_nf <;> try simp only [Complex.I_sq] <;> ring

lemma pauliSign_ne_zero (s : Fin 2 × Fin 2) : pauliSign s ≠ 0 := by
  fin_cases s <;> simp [pauliSign]

lemma pauliSign_sq (s : Fin 2 × Fin 2) : pauliSign s ^ 2 = 1 := by
  fin_cases s <;> simp [pauliSign]

lemma pauliSign_abs (s : Fin 2 × Fin 2) : ‖pauliSign s‖ = 1 := by
  fin_cases s <;> simp [pauliSign]

lemma ntr_pauli_parseval (X : Matrix (Fin 2) (Fin 2) ℂ) :
    ntr (Xᴴ * X) = ∑ s : Fin 2 × Fin 2, (Complex.normSq (ntr (pauli s * X)) : ℂ) := by
  apply Complex.ext <;>
    simp [ntr, pauli, Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Complex.normSq_apply] <;>
    ring_nf <;> try simp only [Complex.I_sq] <;> ring

lemma ntr_pauli_parseval_re (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (ntr (Xᴴ * X)).re = ∑ s : Fin 2 × Fin 2, Complex.normSq (ntr (pauli s * X)) := by
  rw [ntr_pauli_parseval]
  simp

lemma trace_hermitian_mul_conjTranspose {P Y : Matrix (Fin 2) (Fin 2) ℂ}
    (hP : Pᴴ = P) : Matrix.trace (P * Yᴴ) = star (Matrix.trace (P * Y)) := by
  calc
    Matrix.trace (P * Yᴴ) = Matrix.trace (Pᴴ * Yᴴ) := by rw [hP]
    _ = Matrix.trace ((Y * P)ᴴ) := by rw [Matrix.conjTranspose_mul]
    _ = star (Matrix.trace (Y * P)) := Matrix.trace_conjTranspose _
    _ = star (Matrix.trace (P * Y)) := by rw [Matrix.trace_mul_comm]

lemma trace_eq_two_ntr (X : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.trace X = 2 * ntr X := by
  simp [ntr]

lemma trace_canonicalState_kronecker (lam : Fin 2 × Fin 2 → ℝ)
    (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.trace (canonicalState lam * Matrix.kronecker X Yᴴ) =
      ∑ s : Fin 2 × Fin 2, (lam s : ℂ) * pauliSign s *
        ntr (pauli s * X) * star (ntr (pauli s * Y)) := by
  simp only [canonicalState, Matrix.smul_mul, Matrix.sum_mul, Matrix.trace_sum,
    Matrix.trace_smul, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  simp only [Matrix.kronecker]
  rw [← Matrix.mul_kronecker_mul (pauli s) X (pauli s)ᵀ Yᴴ,
    Matrix.trace_kronecker, pauli_transpose,
    Matrix.smul_mul, Matrix.trace_smul, trace_hermitian_mul_conjTranspose (pauli_hermitian s),
    trace_eq_two_ntr, trace_eq_two_ntr]
  simp only [star_mul, star_ofNat, smul_eq_mul]
  ring

lemma pauliCoord_zero {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : ntr X = 0) :
    ntr (pauli 0 * X) = 0 := by
  simpa [pauli] using hX

lemma normalized_pauliCoords {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : ntr X = 0) (hnorm : nnorm2 X = 1) :
    ∑ s ∈ (Finset.univ.erase 0 : Finset (Fin 2 × Fin 2)),
      Complex.normSq (ntr (pauli s * X)) = 1 := by
  have hall : ∑ s : Fin 2 × Fin 2, Complex.normSq (ntr (pauli s * X)) = 1 := by
    rw [← ntr_pauli_parseval_re]
    exact Real.sqrt_eq_one.mp hnorm
  have h := (Finset.univ : Finset (Fin 2 × Fin 2)).sum_erase_add
    (fun s => Complex.normSq (ntr (pauli s * X))) (Finset.mem_univ 0)
  rw [pauliCoord_zero hX] at h
  simp only [map_zero, add_zero] at h
  exact h.trans hall

lemma trace_canonicalState_kronecker_erase (lam : Fin 2 × Fin 2 → ℝ)
    {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : ntr X = 0) (Y : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.trace (canonicalState lam * Matrix.kronecker X Yᴴ) =
      ∑ s ∈ (Finset.univ.erase 0 : Finset (Fin 2 × Fin 2)),
        (lam s : ℂ) * pauliSign s * ntr (pauli s * X) * star (ntr (pauli s * Y)) := by
  rw [trace_canonicalState_kronecker]
  have h := (Finset.univ : Finset (Fin 2 × Fin 2)).sum_erase_add
    (fun s => (lam s : ℂ) * pauliSign s * ntr (pauli s * X) * star (ntr (pauli s * Y)))
    (Finset.mem_univ 0)
  rw [pauliCoord_zero hX] at h
  simp only [mul_zero, zero_mul, add_zero] at h
  exact h.symm

noncomputable def rhoBound (lam : Fin 2 × Fin 2 → ℝ) : ℝ :=
  max (max |lam (1, 0)| |lam (0, 1)|) |lam (1, 1)|

lemma rhoBound_nonneg (lam : Fin 2 × Fin 2 → ℝ) : 0 ≤ rhoBound lam := by
  unfold rhoBound
  positivity

lemma abs_lam_le_rhoBound (lam : Fin 2 × Fin 2 → ℝ) {s : Fin 2 × Fin 2}
    (hs : s ≠ 0) : |lam s| ≤ rhoBound lam := by
  fin_cases s <;> simp_all [rhoBound]

lemma norm_trace_canonicalState_le (lam : Fin 2 × Fin 2 → ℝ)
    {X Y : Matrix (Fin 2) (Fin 2) ℂ} (hX : ntr X = 0) (hY : ntr Y = 0)
    (hXN : nnorm2 X = 1) (hYN : nnorm2 Y = 1) :
    ‖Matrix.trace (canonicalState lam * Matrix.kronecker X Yᴴ)‖ ≤ rhoBound lam := by
  rw [trace_canonicalState_kronecker_erase lam hX]
  have hX1 : ∑ s ∈ (Finset.univ.erase 0 : Finset (Fin 2 × Fin 2)),
      ‖ntr (pauli s * X)‖ ^ 2 = 1 := by
    simpa only [Complex.normSq_eq_norm_sq] using normalized_pauliCoords hX hXN
  have hY1 : ∑ s ∈ (Finset.univ.erase 0 : Finset (Fin 2 × Fin 2)),
      ‖ntr (pauli s * Y)‖ ^ 2 = 1 := by
    simpa only [Complex.normSq_eq_norm_sq] using normalized_pauliCoords hY hYN
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ.erase 0 : Finset (Fin 2 × Fin 2))
    (fun s => ‖ntr (pauli s * X)‖) (fun s => ‖ntr (pauli s * Y)‖)
  rw [hX1, hY1, mul_one] at hcs
  have hsum_nonneg : 0 ≤ ∑ s ∈ (Finset.univ.erase 0 : Finset (Fin 2 × Fin 2)),
      ‖ntr (pauli s * X)‖ * ‖ntr (pauli s * Y)‖ := by
    positivity
  have hsum_le : ∑ s ∈ (Finset.univ.erase 0 : Finset (Fin 2 × Fin 2)),
      ‖ntr (pauli s * X)‖ * ‖ntr (pauli s * Y)‖ ≤ 1 := by
    nlinarith
  calc
    ‖∑ s ∈ (Finset.univ.erase 0 : Finset (Fin 2 × Fin 2)),
        (lam s : ℂ) * pauliSign s * ntr (pauli s * X) * star (ntr (pauli s * Y))‖
        ≤ ∑ s ∈ (Finset.univ.erase 0 : Finset (Fin 2 × Fin 2)),
          ‖(lam s : ℂ) * pauliSign s * ntr (pauli s * X) * star (ntr (pauli s * Y))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ s ∈ (Finset.univ.erase 0 : Finset (Fin 2 × Fin 2)),
          rhoBound lam * (‖ntr (pauli s * X)‖ * ‖ntr (pauli s * Y)‖) := by
      apply Finset.sum_le_sum
      intro s hs
      have hs0 : s ≠ 0 := (Finset.mem_erase.mp hs).1
      calc
        ‖(lam s : ℂ) * pauliSign s * ntr (pauli s * X) * star (ntr (pauli s * Y))‖ =
            |lam s| * (‖ntr (pauli s * X)‖ * ‖ntr (pauli s * Y)‖) := by
          simp [norm_mul, pauliSign_abs, mul_assoc]
        _ ≤ rhoBound lam * (‖ntr (pauli s * X)‖ * ‖ntr (pauli s * Y)‖) :=
          mul_le_mul_of_nonneg_right (abs_lam_le_rhoBound lam hs0) (by positivity)
    _ = rhoBound lam * ∑ s ∈ (Finset.univ.erase 0 : Finset (Fin 2 × Fin 2)),
          (‖ntr (pauli s * X)‖ * ‖ntr (pauli s * Y)‖) := by
      rw [Finset.mul_sum]
    _ ≤ rhoBound lam * 1 := mul_le_mul_of_nonneg_left hsum_le (rhoBound_nonneg lam)
    _ = rhoBound lam := mul_one _

lemma ntr_pauli_mul (s t : Fin 2 × Fin 2) :
    ntr (pauli s * pauli t) = if s = t then 1 else 0 := by
  rw [← pauli_hermitian s, ntr_pauli_orthonormal]

lemma ntr_pauli_eq_zero {s : Fin 2 × Fin 2} (hs : s ≠ 0) : ntr (pauli s) = 0 := by
  fin_cases s <;> simp_all [ntr, pauli, Matrix.trace, Matrix.mul_apply]

lemma nnorm2_pauli (s : Fin 2 × Fin 2) : nnorm2 (pauli s) = 1 := by
  have h : ntr ((pauli s)ᴴ * pauli s) = 1 := by
    simpa using ntr_pauli_orthonormal s s
  rw [nnorm2, h]
  simp

lemma trace_canonicalState_pauli (lam : Fin 2 × Fin 2 → ℝ) (t : Fin 2 × Fin 2) :
    Matrix.trace (canonicalState lam * Matrix.kronecker (pauli t) (pauli t)ᴴ) =
      (lam t : ℂ) * pauliSign t := by
  rw [trace_canonicalState_kronecker]
  simp [ntr_pauli_mul]

lemma abs_lam_mem_rhoSet (lam : Fin 2 × Fin 2 → ℝ) {t : Fin 2 × Fin 2} (ht : t ≠ 0) :
    |lam t| ∈ {r : ℝ | ∃ (X Y : Matrix (Fin 2) (Fin 2) ℂ),
      ntr X = 0 ∧ ntr Y = 0 ∧ nnorm2 X = 1 ∧ nnorm2 Y = 1 ∧
      r = ‖Matrix.trace (canonicalState lam * Matrix.kronecker X Yᴴ)‖} := by
  refine ⟨pauli t, pauli t, ntr_pauli_eq_zero ht, ntr_pauli_eq_zero ht,
    nnorm2_pauli t, nnorm2_pauli t, ?_⟩
  rw [trace_canonicalState_pauli]
  simp [norm_mul, pauliSign_abs]

/-- On a diagonal two-qubit canonical state, quantum maximal correlation is the
largest absolute nontrivial Pauli coefficient. -/
theorem rhoMax_canonicalState (lam : Fin 2 × Fin 2 → ℝ) :
    rhoMax (canonicalState lam) = rhoBound lam := by
  let S : Set ℝ := {r : ℝ | ∃ (X Y : Matrix (Fin 2) (Fin 2) ℂ),
    ntr X = 0 ∧ ntr Y = 0 ∧ nnorm2 X = 1 ∧ nnorm2 Y = 1 ∧
    r = ‖Matrix.trace (canonicalState lam * Matrix.kronecker X Yᴴ)‖}
  change sSup S = rhoBound lam
  have hub : ∀ r ∈ S, r ≤ rhoBound lam := by
    rintro r ⟨X, Y, hX, hY, hXN, hYN, rfl⟩
    exact norm_trace_canonicalState_le lam hX hY hXN hYN
  have hb : BddAbove S := ⟨rhoBound lam, hub⟩
  have hnon : S.Nonempty := by
    refine ⟨|lam (1, 0)|, ?_⟩
    exact abs_lam_mem_rhoSet lam (by decide)
  apply le_antisymm
  · exact csSup_le hnon hub
  · have h10 : |lam (1, 0)| ≤ sSup S := le_csSup hb (abs_lam_mem_rhoSet lam (by decide))
    have h01 : |lam (0, 1)| ≤ sSup S := le_csSup hb (abs_lam_mem_rhoSet lam (by decide))
    have h11 : |lam (1, 1)| ≤ sSup S := le_csSup hb (abs_lam_mem_rhoSet lam (by decide))
    exact max_le (max_le h10 h01) h11

lemma ntr_unitary_conjugation (X U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U * Uᴴ = 1) : ntr (Uᴴ * X * U) = ntr X := by
  unfold ntr
  congr 1
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]

lemma nnorm2_unitary_conjugation (X U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U * Uᴴ = 1) : nnorm2 (Uᴴ * X * U) = nnorm2 X := by
  unfold nnorm2
  have hm : (Uᴴ * X * U)ᴴ * (Uᴴ * X * U) = Uᴴ * (Xᴴ * X) * U := by
    calc
      (Uᴴ * X * U)ᴴ * (Uᴴ * X * U) = Uᴴ * Xᴴ * (U * Uᴴ) * X * U := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        noncomm_ring
      _ = Uᴴ * (Xᴴ * X) * U := by rw [hU]; simp [Matrix.mul_assoc]
  rw [hm, ntr_unitary_conjugation _ _ hU]

lemma trace_local_unitary_value (U V X Y : Matrix (Fin 2) (Fin 2) ℂ)
    (ψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix.trace ((Matrix.kronecker U V * ψ * (Matrix.kronecker U V)ᴴ) *
        Matrix.kronecker X Yᴴ) =
      Matrix.trace (ψ * Matrix.kronecker (Uᴴ * X * U) (Vᴴ * Y * V)ᴴ) := by
  have hk : (Matrix.kronecker U V)ᴴ * Matrix.kronecker X Yᴴ * Matrix.kronecker U V =
      Matrix.kronecker (Uᴴ * X * U) (Vᴴ * Y * V)ᴴ := by
    simp only [Matrix.kronecker, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp only [Matrix.mul_assoc]
  calc
    Matrix.trace ((Matrix.kronecker U V * ψ * (Matrix.kronecker U V)ᴴ) *
        Matrix.kronecker X Yᴴ) =
      Matrix.trace (Matrix.kronecker U V *
        (ψ * (Matrix.kronecker U V)ᴴ * Matrix.kronecker X Yᴴ)) := by
          apply congrArg Matrix.trace
          noncomm_ring
    _ = Matrix.trace ((ψ * (Matrix.kronecker U V)ᴴ * Matrix.kronecker X Yᴴ) *
        Matrix.kronecker U V) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (ψ * ((Matrix.kronecker U V)ᴴ * Matrix.kronecker X Yᴴ *
        Matrix.kronecker U V)) := by
          apply congrArg Matrix.trace
          noncomm_ring
    _ = _ := by rw [hk]

lemma rhoMax_local_unitary (ψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    {U V : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    rhoMax (Matrix.kronecker U V * ψ * (Matrix.kronecker U V)ᴴ) = rhoMax ψ := by
  have hU1 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hU2 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hV1 : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hV
  have hV2 : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  unfold rhoMax
  apply congrArg sSup
  apply Set.Subset.antisymm
  · rintro r ⟨X, Y, hX, hY, hXN, hYN, rfl⟩
    refine ⟨Uᴴ * X * U, Vᴴ * Y * V,
      (ntr_unitary_conjugation X U hU1).trans hX, (ntr_unitary_conjugation Y V hV1).trans hY,
      (nnorm2_unitary_conjugation X U hU1).trans hXN, (nnorm2_unitary_conjugation Y V hV1).trans hYN, ?_⟩
    rw [trace_local_unitary_value]
  · rintro r ⟨X, Y, hX, hY, hXN, hYN, rfl⟩
    have hU1' : Uᴴ * (Uᴴ)ᴴ = 1 := by simpa using hU2
    have hV1' : Vᴴ * (Vᴴ)ᴴ = 1 := by simpa using hV2
    refine ⟨U * X * Uᴴ, V * Y * Vᴴ, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using (ntr_unitary_conjugation X Uᴴ hU1').trans hX
    · simpa using (ntr_unitary_conjugation Y Vᴴ hV1').trans hY
    · simpa using (nnorm2_unitary_conjugation X Uᴴ hU1').trans hXN
    · simpa using (nnorm2_unitary_conjugation Y Vᴴ hV1').trans hYN
    · rw [trace_local_unitary_value]
      have hx : Uᴴ * (U * X * Uᴴ) * U = X := by
        calc
          Uᴴ * (U * X * Uᴴ) * U = (Uᴴ * U) * X * (Uᴴ * U) := by noncomm_ring
          _ = X := by rw [hU2]; simp
      have hy : Vᴴ * (V * Y * Vᴴ) * V = Y := by
        calc
          Vᴴ * (V * Y * Vᴴ) * V = (Vᴴ * V) * Y * (Vᴴ * V) := by noncomm_ring
          _ = Y := by rw [hV2]; simp
      rw [hx, hy]

/-- Transfer the canonical-state `rhoMax` computation back across the local-unitary
canonical-form equality. -/
theorem rhoMax_eq_of_canonical (ψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    {UA UB : Matrix (Fin 2) (Fin 2) ℂ} {lam : Fin 2 × Fin 2 → ℝ}
    (hUA : UA ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hUB : UB ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (h : Matrix.kronecker UA UB * ψ * (Matrix.kronecker UA UB)ᴴ = canonicalState lam) :
    rhoMax ψ = max (max |lam (1, 0)| |lam (0, 1)|) |lam (1, 1)| := by
  have hi := rhoMax_local_unitary ψ hUA hUB
  rw [h, rhoMax_canonicalState] at hi
  exact hi.symm

end UnitalMIP


/- ============ SingularValueDecomposition.lean ============ -/

open scoped InnerProductSpace Matrix BigOperators

noncomputable section

namespace RealSVD

variable {n : Type*} [Fintype n] [DecidableEq n]

abbrev gram (T : Matrix n n ℝ) : Matrix n n ℝ := Tᴴ * T

abbrev gramHermitian (T : Matrix n n ℝ) : (gram T).IsHermitian :=
  Matrix.isHermitian_conjTranspose_mul_self T

noncomputable def rightBasis (T : Matrix n n ℝ) :
    OrthonormalBasis n ℝ (EuclideanSpace ℝ n) :=
  (gramHermitian T).eigenvectorBasis

noncomputable def sigma (T : Matrix n n ℝ) (i : n) : ℝ :=
  Real.sqrt ((gramHermitian T).eigenvalues i)

lemma sigma_nonneg (T : Matrix n n ℝ) (i : n) : 0 ≤ sigma T i :=
  Real.sqrt_nonneg _

lemma sigma_sq (T : Matrix n n ℝ) (i : n) :
    sigma T i ^ 2 = (gramHermitian T).eigenvalues i :=
  Real.sq_sqrt (Matrix.eigenvalues_conjTranspose_mul_self_nonneg T i)

noncomputable def rawLeft (T : Matrix n n ℝ) (i : n) : EuclideanSpace ℝ n :=
  if sigma T i = 0 then 0 else
    (sigma T i)⁻¹ • T.toEuclideanLin (rightBasis T i)

lemma gram_mulVec_rightBasis (T : Matrix n n ℝ) (j : n) :
    gram T *ᵥ (rightBasis T j).ofLp =
      (gramHermitian T).eigenvalues j • (rightBasis T j).ofLp :=
  (gramHermitian T).mulVec_eigenvectorBasis j

lemma gram_apply_rightBasis (T : Matrix n n ℝ) (j : n) :
    (LinearMap.adjoint T.toEuclideanLin ∘ₗ T.toEuclideanLin) (rightBasis T j) =
      (gramHermitian T).eigenvalues j • rightBasis T j := by
  rw [LinearMap.comp_apply, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  ext k
  have h := congrFun (gram_mulVec_rightBasis T j) k
  simpa only [Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp, ← Matrix.mulVec_mulVec,
    WithLp.ofLp_smul, Pi.smul_apply, RCLike.real_smul_eq_coe_smul] using h

lemma inner_image_image (T : Matrix n n ℝ) (i j : n) :
    inner ℝ (T.toEuclideanLin (rightBasis T i)) (T.toEuclideanLin (rightBasis T j)) =
      (gramHermitian T).eigenvalues j * inner ℝ (rightBasis T i) (rightBasis T j) := by
  rw [← LinearMap.adjoint_inner_right]
  change inner ℝ (rightBasis T i)
    ((LinearMap.adjoint T.toEuclideanLin ∘ₗ T.toEuclideanLin) (rightBasis T j)) = _
  rw [gram_apply_rightBasis, inner_smul_right]

lemma orthonormal_rawLeft (T : Matrix n n ℝ) :
    Orthonormal ℝ (({i | sigma T i ≠ 0} : Set n).domRestrict (rawLeft T)) := by
  rw [orthonormal_iff_ite]
  rintro ⟨i, hi⟩ ⟨j, hj⟩
  change sigma T i ≠ 0 at hi
  change sigma T j ≠ 0 at hj
  simp only [Set.domRestrict_apply, rawLeft, if_neg hi, if_neg hj,
    real_inner_smul_left, real_inner_smul_right, inner_image_image,
    orthonormal_iff_ite.mp (rightBasis T).orthonormal]
  by_cases hij : i = j
  · subst j
    simp only [if_pos rfl]
    field_simp
    nlinarith [sigma_sq T i]
  · have hij' : (⟨i, hi⟩ : {i | sigma T i ≠ 0}) ≠ ⟨j, hj⟩ := by
      intro h
      exact hij (congrArg Subtype.val h)
    simp [hij, hij']

noncomputable def leftBasis (T : Matrix n n ℝ) :
    OrthonormalBasis n ℝ (EuclideanSpace ℝ n) :=
  Classical.choose ((orthonormal_rawLeft T).exists_orthonormalBasis_extension_of_card_eq
    (by simp))

lemma leftBasis_eq_rawLeft (T : Matrix n n ℝ) {i : n} (hi : sigma T i ≠ 0) :
    leftBasis T i = rawLeft T i :=
  Classical.choose_spec
    ((orthonormal_rawLeft T).exists_orthonormalBasis_extension_of_card_eq (by simp)) i hi

lemma image_rightBasis (T : Matrix n n ℝ) (i : n) :
    T.toEuclideanLin (rightBasis T i) = sigma T i • leftBasis T i := by
  by_cases hi : sigma T i = 0
  · have hl : (gramHermitian T).eigenvalues i = 0 := by
      rw [← sigma_sq T i, hi]
      norm_num
    have hzero : T.toEuclideanLin (rightBasis T i) = 0 := by
      rw [← LinearMap.mem_ker, ← LinearMap.ker_adjoint_comp_self, LinearMap.mem_ker,
        gram_apply_rightBasis, hl, zero_smul]
    simp [hi, hzero]
  · rw [leftBasis_eq_rawLeft T hi, rawLeft, if_neg hi, smul_smul]
    simp [hi]

/-- Rank-aware singular value decomposition, expressed using orthonormal bases. -/
theorem exists_singularValueDecomposition (T : Matrix n n ℝ) :
    ∃ (U V : OrthonormalBasis n ℝ (EuclideanSpace ℝ n)) (s : n → ℝ),
      (∀ i, 0 ≤ s i) ∧ ∀ i, T.toEuclideanLin (V i) = s i • U i := by
  exact ⟨leftBasis T, rightBasis T, sigma T, sigma_nonneg T, image_rightBasis T⟩

end RealSVD

namespace RealSVD

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Matrix whose columns are the vectors of an orthonormal basis. -/
noncomputable def basisMatrix (b : OrthonormalBasis n ℝ (EuclideanSpace ℝ n)) : Matrix n n ℝ :=
  (EuclideanSpace.basisFun n ℝ).toBasis.toMatrix b.toBasis

lemma basisMatrix_apply (b : OrthonormalBasis n ℝ (EuclideanSpace ℝ n)) (i j : n) :
    basisMatrix b i j = (b j).ofLp i := by
  rfl

lemma basisMatrix_mem_unitary (b : OrthonormalBasis n ℝ (EuclideanSpace ℝ n)) :
    basisMatrix b ∈ Matrix.unitaryGroup n ℝ :=
  (EuclideanSpace.basisFun n ℝ).toMatrix_orthonormalBasis_mem_unitary b

lemma basisMatrix_mulVec_single (b : OrthonormalBasis n ℝ (EuclideanSpace ℝ n))
    (j : n) (x : ℝ) : basisMatrix b *ᵥ Pi.single j x = x • (b j).ofLp := by
  rw [Matrix.mulVec_single]
  ext i
  simp [basisMatrix_apply, mul_comm]

lemma mul_basisMatrix (T : Matrix n n ℝ) :
    T * basisMatrix (rightBasis T) =
      basisMatrix (leftBasis T) * Matrix.diagonal (sigma T) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← Matrix.mulVec_mulVec, basisMatrix_mulVec_single]
  rw [← Matrix.mulVec_mulVec, Matrix.diagonal_mulVec_single, basisMatrix_mulVec_single]
  simp only [mul_one, one_smul]
  simpa only [Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_smul] using
    congrArg WithLp.ofLp (image_rightBasis T j)

/-- Matrix-form real singular value decomposition, including rank-deficient matrices. -/
theorem exists_matrix_singularValueDecomposition (T : Matrix n n ℝ) :
    ∃ U V : Matrix n n ℝ, ∃ s : n → ℝ,
      U ∈ Matrix.unitaryGroup n ℝ ∧ V ∈ Matrix.unitaryGroup n ℝ ∧
      (∀ i, 0 ≤ s i) ∧ T = U * Matrix.diagonal s * Vᵀ := by
  let U := basisMatrix (leftBasis T)
  let V := basisMatrix (rightBasis T)
  have hU : U ∈ Matrix.unitaryGroup n ℝ := basisMatrix_mem_unitary _
  have hV : V ∈ Matrix.unitaryGroup n ℝ := basisMatrix_mem_unitary _
  refine ⟨U, V, sigma T, hU, hV, sigma_nonneg T, ?_⟩
  have hVV : V * Vᵀ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hV
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  calc
    T = T * 1 := by simp
    _ = T * (V * Vᵀ) := by rw [hVV]
    _ = (T * V) * Vᵀ := by rw [Matrix.mul_assoc]
    _ = (U * Matrix.diagonal (sigma T)) * Vᵀ := by rw [mul_basisMatrix T]
    _ = U * Matrix.diagonal (sigma T) * Vᵀ := rfl

end RealSVD


open scoped InnerProductSpace Matrix BigOperators

noncomputable section

namespace RealSVD

variable {n : ℕ} [NeZero n]

/-- SVD with both orthogonal factors orientation-corrected to determinant one.
Singular values may be signed; this is the form needed for an SO(3) lift. -/
theorem exists_oriented_svd_orthonormalBases (T : Matrix (Fin n) (Fin n) ℝ) :
    ∃ d : Fin n → ℝ, ∃ u v : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)),
      u.toBasis.orientation = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation ∧
      v.toBasis.orientation = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation ∧
      ∀ i, T.toEuclideanLin (v i) = d i • u i := by
  obtain ⟨u, v, d, hd, hT⟩ := exists_singularValueDecomposition T
  let o : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n) :=
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation
  let u' := u.adjustToOrientation o
  let v' := v.adjustToOrientation o
  have hu : u'.toBasis.orientation = o := u.orientation_adjustToOrientation o
  have hv : v'.toBasis.orientation = o := v.orientation_adjustToOrientation o
  have hi (i : Fin n) : ∃ e : ℝ, T.toEuclideanLin (v' i) = e • u' i := by
    dsimp only [u', v']
    rcases u.adjustToOrientation_apply_eq_or_eq_neg o i with hui | hui <;>
      rcases v.adjustToOrientation_apply_eq_or_eq_neg o i with hvi | hvi
    · exact ⟨d i, by rw [hui, hvi]; exact hT i⟩
    · refine ⟨-d i, ?_⟩
      rw [hui, hvi, map_neg, hT]
      simp
    · refine ⟨-d i, ?_⟩
      rw [hui, hvi]
      rw [hT i]
      simp
    · refine ⟨d i, ?_⟩
      rw [hui, hvi, map_neg, hT]
      simp
  choose d' hd' using hi
  exact ⟨d', u', v', hu, hv, hd'⟩

lemma mul_basisMatrix_of_bases (T : Matrix (Fin n) (Fin n) ℝ)
    (u v : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (d : Fin n → ℝ)
    (h : ∀ i, T.toEuclideanLin (v i) = d i • u i) :
    T * basisMatrix v = basisMatrix u * Matrix.diagonal d := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← Matrix.mulVec_mulVec, basisMatrix_mulVec_single]
  rw [← Matrix.mulVec_mulVec, Matrix.diagonal_mulVec_single, basisMatrix_mulVec_single]
  simp only [mul_one, one_smul]
  simpa only [Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_smul] using
    congrArg WithLp.ofLp (h j)

lemma basisMatrix_det_eq_one {u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))}
    (hu : u.toBasis.orientation = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation) :
    (basisMatrix u).det = 1 := by
  have h := (EuclideanSpace.basisFun (Fin n) ℝ).det_to_matrix_orthonormalBasis_of_same_orientation
    u hu.symm
  simpa only [basisMatrix, Module.Basis.det_apply, OrthonormalBasis.coe_toBasis] using h

/-- Matrix SVD with both factors in SO(n), allowing signed diagonal entries. -/
theorem exists_special_matrix_singularValueDecomposition (T : Matrix (Fin n) (Fin n) ℝ) :
    ∃ U V : Matrix (Fin n) (Fin n) ℝ, ∃ d : Fin n → ℝ,
      U ∈ Matrix.unitaryGroup (Fin n) ℝ ∧ V ∈ Matrix.unitaryGroup (Fin n) ℝ ∧
      U.det = 1 ∧ V.det = 1 ∧ T = U * Matrix.diagonal d * Vᵀ := by
  obtain ⟨d, u, v, hu, hv, hT⟩ := exists_oriented_svd_orthonormalBases T
  let U := basisMatrix u
  let V := basisMatrix v
  have hU : U ∈ Matrix.unitaryGroup (Fin n) ℝ := basisMatrix_mem_unitary _
  have hV : V ∈ Matrix.unitaryGroup (Fin n) ℝ := basisMatrix_mem_unitary _
  refine ⟨U, V, d, hU, hV, basisMatrix_det_eq_one hu, basisMatrix_det_eq_one hv, ?_⟩
  have hVV : V * Vᵀ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hV
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  calc
    T = T * 1 := by simp
    _ = T * (V * Vᵀ) := by rw [hVV]
    _ = (T * V) * Vᵀ := by rw [Matrix.mul_assoc]
    _ = (U * Matrix.diagonal d) * Vᵀ := by rw [mul_basisMatrix_of_bases T u v d hT]
    _ = U * Matrix.diagonal d * Vᵀ := rfl


end RealSVD


/- ============ Assembly.lean ============ -/

open scoped Matrix Kronecker ComplexOrder BigOperators

namespace UnitalMIP

noncomputable section

lemma sum_kronecker_left {ι : Type} [Fintype ι]
    (A : ι → Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.kroneckerMap (fun x y : ℂ => x * y) (∑ i, A i) B =
      ∑ i, Matrix.kroneckerMap (fun x y : ℂ => x * y) (A i) B := by
  change (Matrix.kroneckerBilinear (R := ℂ) (∑ i, A i)) B = _
  rw [LinearMap.map_sum₂]
  rfl

lemma sum_kronecker_right {ι : Type} [Fintype ι]
    (A : Matrix (Fin 2) (Fin 2) ℂ) (B : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.kroneckerMap (fun x y : ℂ => x * y) A (∑ i, B i) =
      ∑ i, Matrix.kroneckerMap (fun x y : ℂ => x * y) A (B i) := by
  change (Matrix.kroneckerBilinear (R := ℂ) A) (∑ i, B i) = _
  rw [map_sum]
  rfl

lemma conj_pauliPair_of_conjugation
    (UA UB : Matrix (Fin 2) (Fin 2) ℂ)
    (A B : G₂ → G₂ → ℝ)
    (hA : ∀ s, UA * pauli s * UAᴴ = ∑ r, (A r s : ℂ) • pauli r)
    (hB : ∀ t, UB * (pauli t)ᵀ * UBᴴ = ∑ r, (B r t : ℂ) • (pauli r)ᵀ)
    (s t : G₂) :
    Matrix.kronecker UA UB * pauliPair (s, t) * (Matrix.kronecker UA UB)ᴴ =
      ∑ r, ∑ u, ((A r s * B u t : ℝ) : ℂ) • pauliPair (r, u) := by
  change (UA ⊗ₖ UB) * ((pauli s) ⊗ₖ (pauli t)ᵀ) * (UA ⊗ₖ UB)ᴴ = _
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, hA, hB]
  rw [sum_kronecker_left]
  simp_rw [sum_kronecker_right, Matrix.smul_kronecker, Matrix.kronecker_smul,
    smul_smul]
  simp only [pauliPair, Complex.ofReal_mul]
  rfl


noncomputable def transformedCorrelation (c : G₂ → G₂ → ℝ)
    (A B : G₂ → G₂ → ℝ) (r u : G₂) : ℝ :=
  ∑ p : G₂ × G₂, c p.1 p.2 * A r p.1 * B u p.2

lemma conj_twoQubitExpansion_of_conjugation
    (c : G₂ → G₂ → ℝ)
    (UA UB : Matrix (Fin 2) (Fin 2) ℂ)
    (A B : G₂ → G₂ → ℝ)
    (hA : ∀ s, UA * pauli s * UAᴴ = ∑ r, (A r s : ℂ) • pauli r)
    (hB : ∀ t, UB * (pauli t)ᵀ * UBᴴ = ∑ r, (B r t : ℂ) • (pauli r)ᵀ) :
    Matrix.kronecker UA UB * twoQubitExpansion (fun s t => (c s t : ℂ)) *
        (Matrix.kronecker UA UB)ᴴ =
      twoQubitExpansion (fun r u => (transformedCorrelation c A B r u : ℂ)) := by
  simp only [twoQubitExpansion, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sum, Matrix.sum_mul]
  simp_rw [conj_pauliPair_of_conjugation UA UB A B hA hB]
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [transformedCorrelation]
  conv_rhs => rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r hr
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u hu
  push_cast
  rw [Finset.mul_sum, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro p hp
  congr 1
  ring


lemma twoQubitExpansion_diagonal (lam : G₂ → ℝ) :
    twoQubitExpansion (fun r u => (((if r = u then lam r else 0) : ℝ) : ℂ)) =
      canonicalState lam := by
  rw [twoQubitExpansion, canonicalState]
  congr 1
  rw [Fintype.sum_prod_type]
  simp [pauliPair]

theorem canonical_lu_of_expansion
    (ψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (c : G₂ → G₂ → ℝ)
    (hexp : twoQubitExpansion (fun s t => (c s t : ℂ)) = ψ)
    (UA UB : Matrix (Fin 2) (Fin 2) ℂ)
    (hUA : UA ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hUB : UB ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (A B : G₂ → G₂ → ℝ)
    (hA : ∀ s, UA * pauli s * UAᴴ = ∑ r, (A r s : ℂ) • pauli r)
    (hB : ∀ t, UB * (pauli t)ᵀ * UBᴴ = ∑ r, (B r t : ℂ) • (pauli r)ᵀ)
    (lam : G₂ → ℝ) (hlam : lam 0 = 1)
    (hdiag : ∀ r u, transformedCorrelation c A B r u =
      if r = u then lam r else 0) :
    ∃ UA ∈ Matrix.unitaryGroup (Fin 2) ℂ, ∃ UB ∈ Matrix.unitaryGroup (Fin 2) ℂ,
    ∃ lam : Fin 2 × Fin 2 → ℝ, lam 0 = 1 ∧
      Matrix.kronecker UA UB * ψ * (Matrix.kronecker UA UB)ᴴ =
        canonicalState lam := by
  refine ⟨UA, hUA, UB, hUB, lam, hlam, ?_⟩
  rw [← hexp, conj_twoQubitExpansion_of_conjugation c UA UB A B hA hB]
  have hfun : (fun r u => (transformedCorrelation c A B r u : ℂ)) =
      (fun r u => (((if r = u then lam r else 0) : ℝ) : ℂ)) := by
    funext r u
    rw [hdiag r u]
  rw [hfun, twoQubitExpansion_diagonal]


theorem canonical_lu_of_conjugation
    (ψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hψ : QAlgorithms.IsDensityMatrix ψ) (hmm : HasMaxMixedMarginals ψ)
    (UA UB : Matrix (Fin 2) (Fin 2) ℂ)
    (hUA : UA ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hUB : UB ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (A B : G₂ → G₂ → ℝ)
    (hA : ∀ s, UA * pauli s * UAᴴ = ∑ r, (A r s : ℂ) • pauli r)
    (hB : ∀ t, UB * (pauli t)ᵀ * UBᴴ = ∑ r, (B r t : ℂ) • (pauli r)ᵀ)
    (lam : G₂ → ℝ) (hlam : lam 0 = 1)
    (hdiag : ∀ r u,
      transformedCorrelation (fun a b => (twoQubitCoeff ψ a b).re) A B r u =
        if r = u then lam r else 0) :
    ∃ UA ∈ Matrix.unitaryGroup (Fin 2) ℂ, ∃ UB ∈ Matrix.unitaryGroup (Fin 2) ℂ,
    ∃ lam : Fin 2 × Fin 2 → ℝ, lam 0 = 1 ∧
      Matrix.kronecker UA UB * ψ * (Matrix.kronecker UA UB)ᴴ =
        canonicalState lam := by
  let c : G₂ → G₂ → ℝ := fun a b => (twoQubitCoeff ψ a b).re
  have hc (a b : G₂) : ((c a b : ℝ) : ℂ) = twoQubitCoeff ψ a b :=
    twoQubitCoeff_re_of_hermitian hψ.1.1 a b
  have hexp : twoQubitExpansion (fun a b => (c a b : ℂ)) = ψ := by
    have hfun : (fun a b => ((c a b : ℝ) : ℂ)) = twoQubitCoeff ψ := by
      funext a b
      exact hc a b
    rw [hfun, twoQubitExpansion_twoQubitCoeff]
  apply canonical_lu_of_expansion ψ c hexp UA UB hUA hUB A B hA hB lam hlam
  exact hdiag


lemma conjTranspose_sum_pauli_of_conjugation
    (V : Matrix (Fin 2) (Fin 2) ℂ) (B : G₂ → G₂ → ℝ)
    (hB : ∀ t, V * pauli t * Vᴴ = ∑ r, (B r t : ℂ) • pauli r) (t : G₂) :
    V.map (starRingEnd ℂ) * (pauli t)ᵀ * (V.map (starRingEnd ℂ))ᴴ =
      ∑ r, (B r t : ℂ) • (pauli r)ᵀ := by
  rw [mapStar_conj_transpose, hB]
  ext i j
  simp [Matrix.sum_apply, Finset.sum_apply, Matrix.transpose_apply]


theorem canonical_lu_of_nontransposed_conjugation
    (ψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (c : G₂ → G₂ → ℝ)
    (hexp : twoQubitExpansion (fun s t => (c s t : ℂ)) = ψ)
    (UA VB : Matrix (Fin 2) (Fin 2) ℂ)
    (hUA : UA ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hVB : VB ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (A B : G₂ → G₂ → ℝ)
    (hA : ∀ s, UA * pauli s * UAᴴ = ∑ r, (A r s : ℂ) • pauli r)
    (hB : ∀ t, VB * pauli t * VBᴴ = ∑ r, (B r t : ℂ) • pauli r)
    (lam : G₂ → ℝ) (hlam : lam 0 = 1)
    (hdiag : ∀ r u, transformedCorrelation c A B r u =
      if r = u then lam r else 0) :
    ∃ UA ∈ Matrix.unitaryGroup (Fin 2) ℂ, ∃ UB ∈ Matrix.unitaryGroup (Fin 2) ℂ,
    ∃ lam : Fin 2 × Fin 2 → ℝ, lam 0 = 1 ∧
      Matrix.kronecker UA UB * ψ * (Matrix.kronecker UA UB)ᴴ =
        canonicalState lam := by
  exact canonical_lu_of_expansion ψ c hexp UA (VB.map (starRingEnd ℂ)) hUA
    (mapStar_unitary hVB) A B hA (conjTranspose_sum_pauli_of_conjugation VB B hB)
    lam hlam hdiag

lemma real_unitary_transpose_mul_self {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℝ) (hU : U ∈ Matrix.unitaryGroup n ℝ) : Uᵀ * U = 1 := by
  have h := (Matrix.mem_unitaryGroup_iff').mp hU
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

lemma det_sq_eq_one_of_real_unitary {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℝ) (hU : U ∈ Matrix.unitaryGroup n ℝ) :
    (Matrix.det U) ^ 2 = 1 := by
  have h := congrArg Matrix.det ((Matrix.mem_unitaryGroup_iff').mp hU)
  simpa [Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose,
    pow_two] using h

lemma det_det_smul_transpose (U : Matrix (Fin 3) (Fin 3) ℝ)
    (h : (Matrix.det U) ^ 2 = 1) : Matrix.det ((Matrix.det U) • Uᵀ) = 1 := by
  rw [Matrix.det_smul, Matrix.det_transpose]
  simp only [Fintype.card_fin]
  calc
    Matrix.det U ^ 3 * Matrix.det U = (Matrix.det U ^ 2) ^ 2 := by ring
    _ = 1 := by rw [h]; norm_num

lemma det_smul_transpose_of_real_unitary (U : Matrix (Fin 3) (Fin 3) ℝ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℝ) : Matrix.det ((Matrix.det U) • Uᵀ) = 1 :=
  det_det_smul_transpose U (det_sq_eq_one_of_real_unitary U hU)


lemma signed_svd_diagonal {n : Type} [Fintype n] [DecidableEq n]
    (T U V : Matrix n n ℝ) (s : n → ℝ) (α β : ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hT : T = U * Matrix.diagonal s * Vᵀ) :
    (α • Uᵀ) * T * (β • Vᵀ)ᵀ = (α * β) • Matrix.diagonal s := by
  rw [Matrix.transpose_smul, Matrix.transpose_transpose, hT]
  have hassoc :
      (α • Uᵀ) * (U * Matrix.diagonal s * Vᵀ) * (β • V) =
        (α * β) • ((Uᵀ * U) * Matrix.diagonal s * (Vᵀ * V)) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    · ring
    · noncomm_ring
  rw [hassoc, hU, hV]
  simp


lemma real_unitary_smul_of_sq_eq_one {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℝ) (α : ℝ) (hU : U ∈ Matrix.unitaryGroup n ℝ)
    (hα : α ^ 2 = 1) : α • U ∈ Matrix.unitaryGroup n ℝ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hUtU := real_unitary_transpose_mul_self U hU
  have hα' : α * α = 1 := by rw [← pow_two]; exact hα
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hUtU, hα']

lemma det_smul_transpose_mem_real_unitary (U : Matrix (Fin 3) (Fin 3) ℝ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℝ) :
    (Matrix.det U) • Uᵀ ∈ Matrix.unitaryGroup (Fin 3) ℝ := by
  apply real_unitary_smul_of_sq_eq_one Uᵀ (Matrix.det U)
  · exact Matrix.transpose_mem_unitaryGroup_iff.mpr hU
  · simpa [Matrix.det_transpose] using det_sq_eq_one_of_real_unitary U hU

lemma det_signed_svd_diagonal {n : Type} [Fintype n] [DecidableEq n]
    (T U V : Matrix n n ℝ) (s : n → ℝ)
    (hU : U ∈ Matrix.unitaryGroup n ℝ) (hV : V ∈ Matrix.unitaryGroup n ℝ)
    (hT : T = U * Matrix.diagonal s * Vᵀ) :
    ((Matrix.det U) • Uᵀ) * T * ((Matrix.det V) • Vᵀ)ᵀ =
      (Matrix.det U * Matrix.det V) • Matrix.diagonal s :=
  signed_svd_diagonal T U V s (Matrix.det U) (Matrix.det V)
    (real_unitary_transpose_mul_self U hU) (real_unitary_transpose_mul_self V hV) hT

end
end UnitalMIP


/- ============ Lift.lean ============ -/

open scoped Matrix ComplexConjugate BigOperators

namespace UnitalMIP

/-- The standard two-by-two complex representation of a real quaternion. -/
noncomputable def qU (w x y z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(w : ℂ) - z * Complex.I, -y - x * Complex.I;
     y - x * Complex.I, (w : ℂ) + z * Complex.I]

noncomputable def qX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
noncomputable def qY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
noncomputable def qZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

lemma qU_unitary {w x y z : ℝ} (h : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    qU w x y z ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qU, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Complex.ext_iff] <;> constructor <;> ring_nf <;> nlinarith [h]

lemma qU_conj_X {w x y z : ℝ} (h : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    qU w x y z * qX * (qU w x y z)ᴴ =
      ((1 - 2 * (y ^ 2 + z ^ 2) : ℝ) : ℂ) • qX +
      ((2 * (x * y + w * z) : ℝ) : ℂ) • qY +
      ((2 * (x * z - w * y) : ℝ) : ℂ) • qZ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qU, qX, qY, qZ, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Complex.ext_iff, ← Complex.ofReal_pow] <;>
    constructor <;> ring_nf <;> nlinarith [h]


lemma qU_conj_Y {w x y z : ℝ} (h : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    qU w x y z * qY * (qU w x y z)ᴴ =
      ((2 * (x * y - w * z) : ℝ) : ℂ) • qX +
      ((1 - 2 * (x ^ 2 + z ^ 2) : ℝ) : ℂ) • qY +
      ((2 * (y * z + w * x) : ℝ) : ℂ) • qZ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qU, qX, qY, qZ, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Complex.ext_iff, ← Complex.ofReal_pow] <;>
    constructor <;> ring_nf <;> nlinarith [h]

lemma qU_conj_Z {w x y z : ℝ} (h : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    qU w x y z * qZ * (qU w x y z)ᴴ =
      ((2 * (x * z + w * y) : ℝ) : ℂ) • qX +
      ((2 * (y * z - w * x) : ℝ) : ℂ) • qY +
      ((1 - 2 * (x ^ 2 + y ^ 2) : ℝ) : ℂ) • qZ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qU, qX, qY, qZ, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Complex.ext_iff, ← Complex.ofReal_pow] <;>
    constructor <;> ring_nf <;> nlinarith [h]


lemma so3_quaternion_polynomials {a b c d e f g h i : ℝ}
    (hc1 : a ^ 2 + d ^ 2 + g ^ 2 = 1)
    (hc2 : b ^ 2 + e ^ 2 + h ^ 2 = 1)
    (hc3 : c ^ 2 + f ^ 2 + i ^ 2 = 1)
    (hr1 : a ^ 2 + b ^ 2 + c ^ 2 = 1)
    (hr2 : d ^ 2 + e ^ 2 + f ^ 2 = 1)
    (hr3 : g ^ 2 + h ^ 2 + i ^ 2 = 1)
    (ha00 : e * i - f * h = a)
    (ha11 : a * i - c * g = e)
    (ha22 : a * e - b * d = i)
    (hc12 : a * b + d * e + g * h = 0)
    (hc13 : a * c + d * f + g * i = 0)
    (hc23 : b * c + e * f + h * i = 0)
    (hr12 : a * d + b * e + c * f = 0)
    (hr13 : a * g + b * h + c * i = 0)
    (hr23 : d * g + e * h + f * i = 0)
    (ha01 : -(b * i) + c * h = d)
    (ha02 : b * f - c * e = g)
    (ha10 : -(d * i) + f * g = b)
    (ha12 : -(a * f) + c * d = h)
    (ha20 : d * h - e * g = c)
    (ha21 : -(a * h) + b * g = f) :
    (1 + a + e + i) ^ 2 + (h - f) ^ 2 + (c - g) ^ 2 + (d - b) ^ 2 =
        4 * (1 + a + e + i) ∧
    2 * (1 + a + e + i) * (1 - a) = (c - g) ^ 2 + (d - b) ^ 2 ∧
    2 * (1 + a + e + i) * (1 - e) = (h - f) ^ 2 + (d - b) ^ 2 ∧
    2 * (1 + a + e + i) * (1 - i) = (h - f) ^ 2 + (c - g) ^ 2 ∧
    (1 + a + e + i) * (b + d) = (h - f) * (c - g) ∧
    (1 + a + e + i) * (c + g) = (h - f) * (d - b) ∧
    (1 + a + e + i) * (f + h) = (c - g) * (d - b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith only [hc1, hc2, hc3, ha00, ha11, ha22]
  · nlinarith only [hc1, hr1, ha11, ha22]
  · nlinarith only [hc2, hr2, ha00, ha22]
  · nlinarith only [hc3, hr3, ha00, ha11]
  · nlinarith only [hc12, hr12, ha01, ha10]
  · nlinarith only [hc13, hr13, ha02, ha20]
  · nlinarith only [hc23, hr23, ha12, ha21]


/-- Active three-dimensional rotation represented by a unit quaternion. -/
def quatRotate (w x y z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 - 2 * (y ^ 2 + z ^ 2), 2 * (x * y - w * z), 2 * (x * z + w * y);
     2 * (x * y + w * z), 1 - 2 * (x ^ 2 + z ^ 2), 2 * (y * z - w * x);
     2 * (x * z - w * y), 2 * (y * z + w * x), 1 - 2 * (x ^ 2 + y ^ 2)]

lemma exists_unit_quaternion_of_polynomials {a b c d e f g h i : ℝ}
    (hp : (1 + a + e + i) ^ 2 + (h - f) ^ 2 + (c - g) ^ 2 + (d - b) ^ 2 =
        4 * (1 + a + e + i) ∧
      2 * (1 + a + e + i) * (1 - a) = (c - g) ^ 2 + (d - b) ^ 2 ∧
      2 * (1 + a + e + i) * (1 - e) = (h - f) ^ 2 + (d - b) ^ 2 ∧
      2 * (1 + a + e + i) * (1 - i) = (h - f) ^ 2 + (c - g) ^ 2 ∧
      (1 + a + e + i) * (b + d) = (h - f) * (c - g) ∧
      (1 + a + e + i) * (c + g) = (h - f) * (d - b) ∧
      (1 + a + e + i) * (f + h) = (c - g) * (d - b))
    (hne : 1 + a + e + i ≠ 0) :
    ∃ w x y z : ℝ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 1 ∧
      quatRotate w x y z = !![a, b, c; d, e, f; g, h, i] := by
  obtain ⟨hp0, hp1, hp2, hp3, hp4, hp5, hp6⟩ := hp
  let D : ℝ := 1 + a + e + i
  have hDnn : 0 ≤ D := by
    dsimp [D]
    nlinarith only [hp0, sq_nonneg (1 + a + e + i), sq_nonneg (h - f),
      sq_nonneg (c - g), sq_nonneg (d - b)]
  have hDpos : 0 < D := by
    apply lt_of_le_of_ne hDnn
    exact Ne.symm hne
  let r : ℝ := Real.sqrt D
  have hr2 : r ^ 2 = D := Real.sq_sqrt hDnn
  have hr : r ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hDpos)
  refine ⟨r / 2, (h - f) / (2 * r), (c - g) / (2 * r), (d - b) / (2 * r), ?_, ?_⟩
  · have hr2' : r ^ 2 = 1 + a + e + i := hr2
    field_simp [hr]
    nlinarith
  · have hr2' : r ^ 2 = 1 + a + e + i := hr2
    rw [← hr2'] at hp0 hp1 hp2 hp3 hp4 hp5 hp6
    ext k l
    fin_cases k <;> fin_cases l <;> simp [quatRotate] <;>
      field_simp [hr] <;> nlinarith only [hp1, hp2, hp3, hp4, hp5, hp6]


lemma adjugate_eq_transpose_of_mem_SO3 {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) : R.adjugate = Rᵀ := by
  have hc : Rᵀ * R = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hR.1
  have hd : R.det = 1 := hR.2
  calc
    R.adjugate = 1 * R.adjugate := by simp
    _ = (Rᵀ * R) * R.adjugate := by rw [hc]
    _ = Rᵀ * (R * R.adjugate) := by rw [Matrix.mul_assoc]
    _ = Rᵀ * (R.det • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by rw [Matrix.mul_adjugate]
    _ = Rᵀ := by rw [hd]; simp

set_option maxHeartbeats 400000 in
lemma exists_unit_quaternion_SO3_of_trace_ne {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hne : 1 + R 0 0 + R 1 1 + R 2 2 ≠ 0) :
    ∃ w x y z : ℝ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 1 ∧ quatRotate w x y z = R := by
  have hc : Rᵀ * R = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hR.1
  have hr : R * Rᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hR.1
  have ha := adjugate_eq_transpose_of_mem_SO3 hR
  have centry (k l : Fin 3) := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M k l) hc
  have rentry (k l : Fin 3) := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M k l) hr
  have aentry (k l : Fin 3) := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M k l) ha
  have hp := so3_quaternion_polynomials
    (a := R 0 0) (b := R 0 1) (c := R 0 2)
    (d := R 1 0) (e := R 1 1) (f := R 1 2)
    (g := R 2 0) (h := R 2 1) (i := R 2 2)
    (by simpa [Matrix.mul_apply, Fin.sum_univ_three, ← pow_two] using centry 0 0)
    (by simpa [Matrix.mul_apply, Fin.sum_univ_three, ← pow_two] using centry 1 1)
    (by simpa [Matrix.mul_apply, Fin.sum_univ_three, ← pow_two] using centry 2 2)
    (by simpa [Matrix.mul_apply, Fin.sum_univ_three, ← pow_two] using rentry 0 0)
    (by simpa [Matrix.mul_apply, Fin.sum_univ_three, ← pow_two] using rentry 1 1)
    (by simpa [Matrix.mul_apply, Fin.sum_univ_three, ← pow_two] using rentry 2 2)
    (by simpa [Matrix.adjugate_fin_three] using aentry 0 0)
    (by simpa [Matrix.adjugate_fin_three] using aentry 1 1)
    (by simpa [Matrix.adjugate_fin_three] using aentry 2 2)
    (by simpa [Matrix.mul_apply, Fin.sum_univ_three, ← pow_two] using centry 0 1)
    (by simpa [Matrix.mul_apply, Fin.sum_univ_three, ← pow_two] using centry 0 2)
    (by simpa [Matrix.mul_apply, Fin.sum_univ_three, ← pow_two] using centry 1 2)
    (by simpa [Matrix.mul_apply, Fin.sum_univ_three, ← pow_two] using rentry 0 1)
    (by simpa [Matrix.mul_apply, Fin.sum_univ_three, ← pow_two] using rentry 0 2)
    (by simpa [Matrix.mul_apply, Fin.sum_univ_three, ← pow_two] using rentry 1 2)
    (by simpa [Matrix.adjugate_fin_three] using aentry 0 1)
    (by simpa [Matrix.adjugate_fin_three] using aentry 0 2)
    (by simpa [Matrix.adjugate_fin_three] using aentry 1 0)
    (by simpa [Matrix.adjugate_fin_three] using aentry 1 2)
    (by simpa [Matrix.adjugate_fin_three] using aentry 2 0)
    (by simpa [Matrix.adjugate_fin_three] using aentry 2 1)
  obtain ⟨w, x, y, z, hn, hq⟩ := exists_unit_quaternion_of_polynomials hp hne
  refine ⟨w, x, y, z, hn, hq.trans ?_⟩
  ext k l
  fin_cases k <;> fin_cases l <;> rfl


/-- Pauli axes in the order $X,Y,Z$. -/
def axis3 : Fin 3 → Fin 2 × Fin 2 := ![(1, 0), (1, 1), (0, 1)]

lemma qU_conj_axis {w x y z : ℝ} (h : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (s : Fin 3) :
    qU w x y z * pauli (axis3 s) * (qU w x y z)ᴴ =
      ∑ t : Fin 3, ((quatRotate w x y z t s : ℝ) : ℂ) • pauli (axis3 t) := by
  fin_cases s
  · simpa [axis3, quatRotate, Fin.sum_univ_three, qX, qY, qZ,
      pauli_eq_X, pauli_eq_Y, pauli_eq_Z] using qU_conj_X h
  · simpa [axis3, quatRotate, Fin.sum_univ_three, qX, qY, qZ,
      pauli_eq_X, pauli_eq_Y, pauli_eq_Z] using qU_conj_Y h
  · simpa [axis3, quatRotate, Fin.sum_univ_three, qX, qY, qZ,
      pauli_eq_X, pauli_eq_Y, pauli_eq_Z] using qU_conj_Z h

/-- A unitary implementing a real rotation on the ordered Pauli basis. -/
def PauliRep (U : Matrix (Fin 2) (Fin 2) ℂ) (R : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∀ s : Fin 3, U * pauli (axis3 s) * Uᴴ =
    ∑ t : Fin 3, ((R t s : ℝ) : ℂ) • pauli (axis3 t)

lemma exists_pauliRep_SO3_of_trace_ne {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hne : 1 + R 0 0 + R 1 1 + R 2 2 ≠ 0) :
    ∃ U ∈ Matrix.unitaryGroup (Fin 2) ℂ, PauliRep U R := by
  obtain ⟨w, x, y, z, hn, hr⟩ := exists_unit_quaternion_SO3_of_trace_ne hR hne
  refine ⟨qU w x y z, qU_unitary hn, ?_⟩
  intro s
  rw [qU_conj_axis hn s, hr]

set_option maxHeartbeats 400000 in
lemma PauliRep_comp {U V : Matrix (Fin 2) (Fin 2) ℂ}
    {R S : Matrix (Fin 3) (Fin 3) ℝ}
    (hU : PauliRep U R) (hV : PauliRep V S) : PauliRep (V * U) (S * R) := by
  intro s
  calc
    (V * U) * pauli (axis3 s) * (V * U)ᴴ =
        V * (U * pauli (axis3 s) * Uᴴ) * Vᴴ := by
          simp only [Matrix.conjTranspose_mul]
          noncomm_ring
    _ = V * (∑ t : Fin 3, ((R t s : ℝ) : ℂ) • pauli (axis3 t)) * Vᴴ := by rw [hU]
    _ = ∑ t : Fin 3, ((R t s : ℝ) : ℂ) • (V * pauli (axis3 t) * Vᴴ) := by
          rw [Matrix.mul_sum, Matrix.sum_mul]
          simp_rw [Matrix.mul_smul, Matrix.smul_mul]
    _ = ∑ t : Fin 3, ((R t s : ℝ) : ℂ) •
          (∑ u : Fin 3, ((S u t : ℝ) : ℂ) • pauli (axis3 u)) := by
            apply Finset.sum_congr rfl
            intro t _
            rw [hV t]
    _ = ∑ u : Fin 3, (((S * R) u s : ℝ) : ℂ) • pauli (axis3 u) := by
          simp only [Fin.sum_univ_three, Matrix.mul_apply, Finset.smul_sum,
            Finset.sum_smul, smul_smul]
          push_cast
          module


lemma qU_pauliRep {w x y z : ℝ} (h : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    PauliRep (qU w x y z) (quatRotate w x y z) := qU_conj_axis h

noncomputable def piX : Matrix (Fin 3) (Fin 3) ℝ := quatRotate 0 1 0 0
noncomputable def piY : Matrix (Fin 3) (Fin 3) ℝ := quatRotate 0 0 1 0
noncomputable def piZ : Matrix (Fin 3) (Fin 3) ℝ := quatRotate 0 0 0 1

lemma piX_SO : piX ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  refine ⟨?_, ?_⟩
  · change piX ∈ Matrix.orthogonalGroup (Fin 3) ℝ
    rw [Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [piX, quatRotate, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  · simp [piX, quatRotate, Matrix.det_fin_three, Fin.sum_univ_succ] <;> norm_num

lemma piY_SO : piY ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  refine ⟨?_, ?_⟩
  · change piY ∈ Matrix.orthogonalGroup (Fin 3) ℝ
    rw [Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [piY, quatRotate, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  · simp [piY, quatRotate, Matrix.det_fin_three, Fin.sum_univ_succ] <;> norm_num

lemma piZ_SO : piZ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  refine ⟨?_, ?_⟩
  · change piZ ∈ Matrix.orthogonalGroup (Fin 3) ℝ
    rw [Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [piZ, quatRotate, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  · simp [piZ, quatRotate, Matrix.det_fin_three, Fin.sum_univ_succ] <;> norm_num

lemma piX_sq : piX * piX = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [piX, quatRotate, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
lemma piY_sq : piY * piY = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [piY, quatRotate, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
lemma piZ_sq : piZ * piZ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [piZ, quatRotate, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

lemma exists_piX_rep : ∃ U ∈ Matrix.unitaryGroup (Fin 2) ℂ, PauliRep U piX :=
  ⟨qU 0 1 0 0, qU_unitary (by norm_num), qU_pauliRep (by norm_num)⟩
lemma exists_piY_rep : ∃ U ∈ Matrix.unitaryGroup (Fin 2) ℂ, PauliRep U piY :=
  ⟨qU 0 0 1 0, qU_unitary (by norm_num), qU_pauliRep (by norm_num)⟩
lemma exists_piZ_rep : ∃ U ∈ Matrix.unitaryGroup (Fin 2) ℂ, PauliRep U piZ :=
  ⟨qU 0 0 0 1, qU_unitary (by norm_num), qU_pauliRep (by norm_num)⟩

lemma exists_pauliRep_SO3_of_pi_left {S R : Matrix (Fin 3) (Fin 3) ℝ}
    (hS : S ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hdecomp : S * (S * R) = R)
    (hV : ∃ V ∈ Matrix.unitaryGroup (Fin 2) ℂ, PauliRep V S)
    (hne : 1 + (S * R) 0 0 + (S * R) 1 1 + (S * R) 2 2 ≠ 0) :
    ∃ U ∈ Matrix.unitaryGroup (Fin 2) ℂ, PauliRep U R := by
  obtain ⟨V, hVm, hV⟩ := hV
  obtain ⟨U, hUm, hU⟩ := exists_pauliRep_SO3_of_trace_ne (mul_mem hS hR) hne
  refine ⟨V * U, mul_mem hVm hUm, ?_⟩
  have hc := PauliRep_comp hU hV
  rwa [hdecomp] at hc

lemma trace_piX_mul (R : Matrix (Fin 3) (Fin 3) ℝ)
    (ht : 1 + R 0 0 + R 1 1 + R 2 2 = 0) :
    1 + (piX * R) 0 0 + (piX * R) 1 1 + (piX * R) 2 2 = 2 * (1 + R 0 0) := by
  simp [piX, quatRotate, Matrix.mul_apply, Fin.sum_univ_three]
  nlinarith
lemma trace_piY_mul (R : Matrix (Fin 3) (Fin 3) ℝ)
    (ht : 1 + R 0 0 + R 1 1 + R 2 2 = 0) :
    1 + (piY * R) 0 0 + (piY * R) 1 1 + (piY * R) 2 2 = 2 * (1 + R 1 1) := by
  simp [piY, quatRotate, Matrix.mul_apply, Fin.sum_univ_three]
  nlinarith
lemma trace_piZ_mul (R : Matrix (Fin 3) (Fin 3) ℝ)
    (ht : 1 + R 0 0 + R 1 1 + R 2 2 = 0) :
    1 + (piZ * R) 0 0 + (piZ * R) 1 1 + (piZ * R) 2 2 = 2 * (1 + R 2 2) := by
  simp [piZ, quatRotate, Matrix.mul_apply, Fin.sum_univ_three]
  nlinarith

/-- The double cover $SU(2)\to SO(3)$, in the ordered Pauli basis. -/
lemma exists_pauliRep_SO3 {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ∃ U ∈ Matrix.unitaryGroup (Fin 2) ℂ, PauliRep U R := by
  by_cases hne : 1 + R 0 0 + R 1 1 + R 2 2 ≠ 0
  · exact exists_pauliRep_SO3_of_trace_ne hR hne
  have ht : 1 + R 0 0 + R 1 1 + R 2 2 = 0 := not_ne_iff.mp hne
  by_cases hx : R 0 0 = -1
  · by_cases hy : R 1 1 = -1
    · have hz : R 2 2 ≠ -1 := by
        intro hz
        apply hne
        rw [hx, hy, hz]
        norm_num
      apply exists_pauliRep_SO3_of_pi_left piZ_SO hR
        (by rw [← Matrix.mul_assoc, piZ_sq, Matrix.one_mul]) exists_piZ_rep
      rw [trace_piZ_mul R ht]
      exact mul_ne_zero (by norm_num) (by intro h; apply hz; linarith)
    · apply exists_pauliRep_SO3_of_pi_left piY_SO hR
        (by rw [← Matrix.mul_assoc, piY_sq, Matrix.one_mul]) exists_piY_rep
      rw [trace_piY_mul R ht]
      exact mul_ne_zero (by norm_num) (by intro h; apply hy; linarith)
  · apply exists_pauliRep_SO3_of_pi_left piX_SO hR
      (by rw [← Matrix.mul_assoc, piX_sq, Matrix.one_mul]) exists_piX_rep
    rw [trace_piX_mul R ht]
    exact mul_ne_zero (by norm_num) (by intro h; apply hx; linarith)

end UnitalMIP


/- ============ BlockAssembly.lean ============ -/

open scoped Matrix Kronecker ComplexOrder BigOperators

namespace UnitalMIP

noncomputable section

/-- The three nonidentity Pauli labels in the order X, Z, Y. -/
noncomputable def pauli3 : Fin 3 → G₂ := axis3

def pauliFromOption : Option (Fin 3) → G₂
  | none => 0
  | some i => pauli3 i

def pauliToOption (s : G₂) : Option (Fin 3) :=
  if s = 0 then none else if s = (1, 0) then some 0 else
    if s = (1, 1) then some 1 else some 2

def pauliOptionEquiv : G₂ ≃ Option (Fin 3) where
  toFun := pauliToOption
  invFun := pauliFromOption
  left_inv := by
    rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [pauliToOption, pauliFromOption, pauli3, axis3] <;> rfl
  right_inv := by
    intro o
    cases o with
    | none => simp [pauliToOption, pauliFromOption]
    | some i => fin_cases i <;> simp [pauliToOption, pauliFromOption, pauli3, axis3]

@[simp] lemma pauliToOption_zero : pauliToOption 0 = none := by
  simp [pauliToOption]

@[simp] lemma pauliToOption_pauli3 (i : Fin 3) :
    pauliToOption (pauli3 i) = some i := by
  fin_cases i <;> simp [pauliToOption, pauli3, axis3]

lemma pauli3_injective : Function.Injective pauli3 := by
  intro i j h
  have := congrArg pauliToOption h
  simpa using this

lemma pauli_eq_zero_or_pauli3 (s : G₂) : s = 0 ∨ ∃ i, s = pauli3 i := by
  rcases s with ⟨i, j⟩
  fin_cases i <;> fin_cases j
  · exact Or.inl rfl
  · exact Or.inr ⟨2, by rfl⟩
  · exact Or.inr ⟨0, by rfl⟩
  · exact Or.inr ⟨1, by rfl⟩

/-- Extend a rotation of the three nonidentity Paulis by the identity on `pauli 0`. -/
def extendedRotation (R : Matrix (Fin 3) (Fin 3) ℝ) : G₂ → G₂ → ℝ :=
  fun r s => match pauliToOption r, pauliToOption s with
    | none, none => 1
    | some i, some j => R i j
    | _, _ => 0

lemma sum_extendedRotation_zero (R : Matrix (Fin 3) (Fin 3) ℝ) :
    (∑ r, (extendedRotation R r 0 : ℂ) • pauli r) = pauli 0 := by
  calc
    (∑ r, (extendedRotation R r 0 : ℂ) • pauli r) =
        ∑ o : Option (Fin 3),
          (extendedRotation R (pauliFromOption o) 0 : ℂ) • pauli (pauliFromOption o) := by
      apply Fintype.sum_equiv pauliOptionEquiv
      intro r
      have hinv : pauliFromOption (pauliToOption r) = r := pauliOptionEquiv.left_inv r
      rw [show pauliOptionEquiv r = pauliToOption r from rfl, hinv]
    _ = pauli 0 := by
      rw [Fintype.sum_option]
      simp [extendedRotation, pauliFromOption]

lemma sum_extendedRotation_pauli3 (R : Matrix (Fin 3) (Fin 3) ℝ) (j : Fin 3) :
    (∑ r, (extendedRotation R r (pauli3 j) : ℂ) • pauli r) =
      ∑ i, (R i j : ℂ) • pauli (pauli3 i) := by
  calc
    (∑ r, (extendedRotation R r (pauli3 j) : ℂ) • pauli r) =
        ∑ o : Option (Fin 3),
          (extendedRotation R (pauliFromOption o) (pauli3 j) : ℂ) •
            pauli (pauliFromOption o) := by
      apply Fintype.sum_equiv pauliOptionEquiv
      intro r
      have hinv : pauliFromOption (pauliToOption r) = r := pauliOptionEquiv.left_inv r
      rw [show pauliOptionEquiv r = pauliToOption r from rfl, hinv]
    _ = ∑ i, (R i j : ℂ) • pauli (pauli3 i) := by
      rw [Fintype.sum_option]
      simp [extendedRotation, pauliFromOption]

lemma extendedRotation_pauli_conjugation
    (U : Matrix (Fin 2) (Fin 2) ℂ) (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hR : ∀ j, U * pauli (pauli3 j) * Uᴴ =
      ∑ i, (R i j : ℂ) • pauli (pauli3 i)) (s : G₂) :
    U * pauli s * Uᴴ = ∑ r, (extendedRotation R r s : ℂ) • pauli r := by
  rcases pauli_eq_zero_or_pauli3 s with hs | ⟨j, rfl⟩
  · subst s
    have hUU : U * Uᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hU)
    calc
      U * pauli 0 * Uᴴ = pauli 0 := by simp [hUU]
      _ = ∑ r, (extendedRotation R r 0 : ℂ) • pauli r :=
        (sum_extendedRotation_zero R).symm
  · rw [hR j, ← sum_extendedRotation_pauli3 R j]


lemma pauli3_ne_zero (i : Fin 3) : pauli3 i ≠ 0 := by
  fin_cases i <;> simp [pauli3, axis3]

noncomputable def correlation3 (c : G₂ → G₂ → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => c (pauli3 i) (pauli3 j)

lemma transformedCorrelation_extended_option (c : G₂ → G₂ → ℝ)
    (R S : Matrix (Fin 3) (Fin 3) ℝ) (r u : G₂) :
    transformedCorrelation c (extendedRotation R) (extendedRotation S) r u =
      ∑ os : Option (Fin 3), ∑ ot : Option (Fin 3),
        c (pauliFromOption os) (pauliFromOption ot) *
          extendedRotation R r (pauliFromOption os) *
            extendedRotation S u (pauliFromOption ot) := by
  rw [transformedCorrelation]
  conv_rhs => rw [← Fintype.sum_prod_type (fun o : Option (Fin 3) × Option (Fin 3) =>
    c (pauliFromOption o.1) (pauliFromOption o.2) *
      extendedRotation R r (pauliFromOption o.1) *
        extendedRotation S u (pauliFromOption o.2))]
  apply Fintype.sum_equiv (pauliOptionEquiv.prodCongr pauliOptionEquiv)
  rintro ⟨s, t⟩
  have hs : pauliFromOption (pauliToOption s) = s := pauliOptionEquiv.left_inv s
  have ht : pauliFromOption (pauliToOption t) = t := pauliOptionEquiv.left_inv t
  change c s t * extendedRotation R r s * extendedRotation S u t = _
  rw [show (pauliOptionEquiv.prodCongr pauliOptionEquiv) (s, t) =
    (pauliToOption s, pauliToOption t) from rfl]
  simp only
  rw [hs, ht]

lemma transformedCorrelation_extended_zero_zero (c : G₂ → G₂ → ℝ)
    (R S : Matrix (Fin 3) (Fin 3) ℝ) (hc : SupportedCorrelation c) :
    transformedCorrelation c (extendedRotation R) (extendedRotation S) 0 0 = 1 := by
  rw [transformedCorrelation_extended_option]
  simp [Fintype.sum_option, extendedRotation, pauliFromOption, hc.1]

lemma transformedCorrelation_extended_zero_pauli3 (c : G₂ → G₂ → ℝ)
    (R S : Matrix (Fin 3) (Fin 3) ℝ) (hc : SupportedCorrelation c) (j : Fin 3) :
    transformedCorrelation c (extendedRotation R) (extendedRotation S) 0 (pauli3 j) = 0 := by
  rw [transformedCorrelation_extended_option]
  simp [Fintype.sum_option, extendedRotation, pauliFromOption]
  apply Finset.sum_eq_zero
  intro x _
  rw [hc.2.2 _ (pauli3_ne_zero x), zero_mul]

lemma transformedCorrelation_extended_pauli3_zero (c : G₂ → G₂ → ℝ)
    (R S : Matrix (Fin 3) (Fin 3) ℝ) (hc : SupportedCorrelation c) (i : Fin 3) :
    transformedCorrelation c (extendedRotation R) (extendedRotation S) (pauli3 i) 0 = 0 := by
  rw [transformedCorrelation_extended_option]
  simp [Fintype.sum_option, extendedRotation, pauliFromOption]
  apply Finset.sum_eq_zero
  intro x _
  rw [hc.2.1 _ (pauli3_ne_zero x), zero_mul]

lemma transformedCorrelation_extended_pauli3_pauli3 (c : G₂ → G₂ → ℝ)
    (R S : Matrix (Fin 3) (Fin 3) ℝ) (hc : SupportedCorrelation c) (i j : Fin 3) :
    transformedCorrelation c (extendedRotation R) (extendedRotation S) (pauli3 i) (pauli3 j) =
      (R * correlation3 c * Sᵀ) i j := by
  rw [transformedCorrelation_extended_option]
  simp [Fintype.sum_option, extendedRotation, pauliFromOption, correlation3,
    Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
    hc.2.1, hc.2.2, pauli3_ne_zero]
  ring

end
end UnitalMIP


/- ============ CanonicalLU.lean ============ -/

open scoped Matrix Kronecker ComplexOrder BigOperators

namespace UnitalMIP

noncomputable section

set_option maxHeartbeats 400000 in
theorem canonical_lu (ψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hψ : QAlgorithms.IsDensityMatrix ψ) (hmm : HasMaxMixedMarginals ψ) :
    ∃ UA ∈ Matrix.unitaryGroup (Fin 2) ℂ, ∃ UB ∈ Matrix.unitaryGroup (Fin 2) ℂ,
    ∃ lam : Fin 2 × Fin 2 → ℝ, lam 0 = 1 ∧
      Matrix.kronecker UA UB * ψ * (Matrix.kronecker UA UB)ᴴ = canonicalState lam := by
  obtain ⟨c, hc, hexp⟩ := exists_supportedCorrelation_expansion ψ hψ hmm
  obtain ⟨U, V, d, hU, hV, hUd, hVd, hT⟩ :=
    RealSVD.exists_special_matrix_singularValueDecomposition (correlation3 c)
  have hUso : Uᵀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    refine ⟨Matrix.transpose_mem_unitaryGroup_iff.mpr hU, ?_⟩
    simpa using hUd
  have hVso : Vᵀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    refine ⟨Matrix.transpose_mem_unitaryGroup_iff.mpr hV, ?_⟩
    simpa using hVd
  obtain ⟨UA, hUAm, hUA⟩ := exists_pauliRep_SO3 hUso
  obtain ⟨VB, hVBm, hVB⟩ := exists_pauliRep_SO3 hVso
  have hA : ∀ s, UA * pauli s * UAᴴ =
      ∑ r, (extendedRotation Uᵀ r s : ℂ) • pauli r := by
    apply extendedRotation_pauli_conjugation UA Uᵀ hUAm
    simpa only [PauliRep, pauli3] using hUA
  have hB : ∀ s, VB * pauli s * VBᴴ =
      ∑ r, (extendedRotation Vᵀ r s : ℂ) • pauli r := by
    apply extendedRotation_pauli_conjugation VB Vᵀ hVBm
    simpa only [PauliRep, pauli3] using hVB
  have hUV : Uᵀ * correlation3 c * (Vᵀ)ᵀ = Matrix.diagonal d := by
    have h := signed_svd_diagonal (correlation3 c) U V d 1 1
      (real_unitary_transpose_mul_self U hU) (real_unitary_transpose_mul_self V hV) hT
    simpa using h
  let lam : G₂ → ℝ := fun s => match pauliToOption s with
    | none => 1
    | some i => d i
  have hlam0 : lam 0 = 1 := by simp [lam]
  have hlam3 (i : Fin 3) : lam (pauli3 i) = d i := by simp [lam]
  apply canonical_lu_of_nontransposed_conjugation ψ c hexp UA VB hUAm hVBm
    (extendedRotation Uᵀ) (extendedRotation Vᵀ) hA hB lam hlam0
  intro r u
  rcases pauli_eq_zero_or_pauli3 r with hr | ⟨i, rfl⟩
  · subst r
    rcases pauli_eq_zero_or_pauli3 u with hu | ⟨j, rfl⟩
    · subst u
      rw [transformedCorrelation_extended_zero_zero c Uᵀ Vᵀ hc]
      simp [hlam0]
    · rw [transformedCorrelation_extended_zero_pauli3 c Uᵀ Vᵀ hc j]
      have hp : (0 : G₂) ≠ pauli3 j := Ne.symm (pauli3_ne_zero j)
      simp [hp]
  · rcases pauli_eq_zero_or_pauli3 u with hu | ⟨j, rfl⟩
    · subst u
      rw [transformedCorrelation_extended_pauli3_zero c Uᵀ Vᵀ hc i]
      simp [pauli3_ne_zero]
    · rw [transformedCorrelation_extended_pauli3_pauli3 c Uᵀ Vᵀ hc i j, hUV]
      by_cases hij : i = j
      · subst j
        simp [hlam3]
      · have hp : pauli3 i ≠ pauli3 j := fun h => hij (pauli3_injective h)
        simp [Matrix.diagonal_apply, hij, hp]

end
end UnitalMIP



/- ============ Integration.lean ============ -/

open scoped Matrix ComplexOrder BigOperators

/-- The five banked consequences of the local-unitary canonical form.  The only
input left open is precisely the statement of `canonical_lu`. -/
theorem assemble_proposition_2_28
    (canonical_lu : ∀ (ψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
      QAlgorithms.IsDensityMatrix ψ → UnitalMIP.HasMaxMixedMarginals ψ →
      ∃ UA ∈ Matrix.unitaryGroup (Fin 2) ℂ, ∃ UB ∈ Matrix.unitaryGroup (Fin 2) ℂ,
      ∃ lam : Fin 2 × Fin 2 → ℝ, lam 0 = 1 ∧
        Matrix.kronecker UA UB * ψ * (Matrix.kronecker UA UB)ᴴ = UnitalMIP.canonicalState lam)
    (ψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hψ : QAlgorithms.IsDensityMatrix ψ) (hmm : UnitalMIP.HasMaxMixedMarginals ψ) :
    ∃ UA ∈ Matrix.unitaryGroup (Fin 2) ℂ, ∃ UB ∈ Matrix.unitaryGroup (Fin 2) ℂ,
    ∃ lam : Fin 2 × Fin 2 → ℝ, lam 0 = 1 ∧
      Matrix.kronecker UA UB * ψ * (Matrix.kronecker UA UB)ᴴ = UnitalMIP.canonicalState lam ∧
      (∀ n : ℕ, 1 ≤ n → ∀ α β : Fin n → Fin 2 × Fin 2,
        Matrix.trace (Matrix.kronecker (UnitalMIP.pauliString α) (UnitalMIP.pauliString β)ᵀ *
            UnitalMIP.tensorPow (UnitalMIP.canonicalState lam) n) =
          if α = β then ∏ i, ((lam (α i) : ℝ) : ℂ) else 0) ∧
      (∀ s : Fin 2 × Fin 2, UnitalMIP.corrChannel (UnitalMIP.canonicalState lam)
          (UnitalMIP.pauli s) = (lam s : ℂ) • UnitalMIP.pauli s) ∧
      UnitalMIP.rhoMax ψ = max (max |lam (1, 0)| |lam (0, 1)|) |lam (1, 1)| ∧
      (∀ (X Y A B : Type) [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
        (G : MIPRE.Game X Y A B) (n : ℕ), 1 ≤ n →
        ∀ (SA : X → MIPRE.POVM A (Fin n → Fin 2)) (SB : Y → MIPRE.POVM B (Fin n → Fin 2)),
          let C : X → A → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ := fun x a =>
            UnitalMIP.kronPow UA * UnitalMIP.povmMats SA x a * (UnitalMIP.kronPow UA)ᴴ
          let D : Y → B → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ := fun y b =>
            UnitalMIP.kronPow (UB.map (starRingEnd ℂ)) * UnitalMIP.povmMats SB y b *
              (UnitalMIP.kronPow (UB.map (starRingEnd ℂ)))ᴴ
          (∀ x, (∀ a, (C x a).PosSemidef) ∧ ∑ a, C x a = 1) ∧
          (∀ y, (∀ b, (D y b).PosSemidef) ∧ ∑ b, D y b = 1) ∧
          UnitalMIP.val G (UnitalMIP.tensorPow (UnitalMIP.canonicalState lam) n) C D =
            UnitalMIP.val G (UnitalMIP.tensorPow ψ n) (UnitalMIP.povmMats SA) (UnitalMIP.povmMats SB)) := by
  obtain ⟨UA, hUA, UB, hUB, lam, hlam0, hstate⟩ := canonical_lu ψ hψ hmm
  refine ⟨UA, hUA, UB, hUB, lam, hlam0, hstate, ?_, ?_, ?_, ?_⟩
  · intro n _hn α β
    exact M3.canonical_tensor_corr lam n α β
  · intro s
    exact M3.corrChannel_canonical lam s
  · exact UnitalMIP.rhoMax_eq_of_canonical ψ hUA hUB hstate
  · exact M3.transformed_povm_and_val hUA hUB hstate



/- ============ Solution.lean ============ -/

open scoped Matrix ComplexOrder
open UnitalMIP

theorem solution (ψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hψ : QAlgorithms.IsDensityMatrix ψ) (hmm : HasMaxMixedMarginals ψ) :
    ∃ UA ∈ Matrix.unitaryGroup (Fin 2) ℂ, ∃ UB ∈ Matrix.unitaryGroup (Fin 2) ℂ,
    ∃ lam : Fin 2 × Fin 2 → ℝ, lam 0 = 1 ∧
      Matrix.kronecker UA UB * ψ * (Matrix.kronecker UA UB)ᴴ = canonicalState lam ∧
      (∀ n : ℕ, 1 ≤ n → ∀ α β : Fin n → Fin 2 × Fin 2,
        Matrix.trace (Matrix.kronecker (pauliString α) (pauliString β)ᵀ *
            tensorPow (canonicalState lam) n) =
          if α = β then ∏ i, ((lam (α i) : ℝ) : ℂ) else 0) ∧
      (∀ s : Fin 2 × Fin 2, corrChannel (canonicalState lam) (pauli s) = (lam s : ℂ) • pauli s) ∧
      rhoMax ψ = max (max |lam (1, 0)| |lam (0, 1)|) |lam (1, 1)| ∧
      (∀ (X Y A B : Type) [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
        (G : MIPRE.Game X Y A B) (n : ℕ), 1 ≤ n →
        ∀ (SA : X → MIPRE.POVM A (Fin n → Fin 2)) (SB : Y → MIPRE.POVM B (Fin n → Fin 2)),
          let C : X → A → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ := fun x a =>
            kronPow UA * povmMats SA x a * (kronPow UA)ᴴ
          let D : Y → B → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ := fun y b =>
            kronPow (UB.map (starRingEnd ℂ)) * povmMats SB y b *
              (kronPow (UB.map (starRingEnd ℂ)))ᴴ
          (∀ x, (∀ a, (C x a).PosSemidef) ∧ ∑ a, C x a = 1) ∧
          (∀ y, (∀ b, (D y b).PosSemidef) ∧ ∑ b, D y b = 1) ∧
          val G (tensorPow (canonicalState lam) n) C D =
            val G (tensorPow ψ n) (povmMats SA) (povmMats SB)) := by
  exact assemble_proposition_2_28 UnitalMIP.canonical_lu ψ hψ hmm


