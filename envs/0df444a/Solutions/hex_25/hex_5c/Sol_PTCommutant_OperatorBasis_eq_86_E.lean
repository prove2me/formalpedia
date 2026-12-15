-- Prove2me | solution 1 for PTCommutant.OperatorBasis.eq_86_E
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:25:54.252103+00:00
-- url     : https://prove2.me/submissions/962ea8d3-5a7d-4be9-aebd-b1c4c7172e07

import Mathlib
import Definitions.hex_46.hex_8c.Def_PTCommutant_OperatorBasis_Model

open PTCommutant.OperatorBasis QAlgorithms.Schur

noncomputable def E3R {m : ℕ} (F : IrrepFamily m) (α : F.ι) (σ : Equiv.Perm (Fin m)) :
    Matrix (Fin (F.dim α)) (Fin (F.dim α)) ℂ := (F.rep α σ).map Complex.ofReal

lemma E3R_mul {m : ℕ} (F : IrrepFamily m) (α : F.ι) (σ τ : Equiv.Perm (Fin m)) :
    E3R F α (σ * τ) = E3R F α σ * E3R F α τ := by
  unfold E3R
  rw [map_mul]
  exact Matrix.map_mul (f := Complex.ofRealHom)

lemma E3R_one {m : ℕ} (F : IrrepFamily m) (α : F.ι) : E3R F α 1 = 1 := by
  unfold E3R
  rw [map_one]
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

lemma E3_schur_scalar {m : ℕ} (F : IrrepFamily m) (α : F.ι)
    (T : Matrix (Fin (F.dim α)) (Fin (F.dim α)) ℂ)
    (h : ∀ τ, E3R F α τ * T = T * E3R F α τ) : ∃ c : ℂ, T = c • 1 := by
  have : Nonempty (Fin (F.dim α)) := ⟨⟨0, F.dim_pos α⟩⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (Matrix.toLin' T)
  refine ⟨c, ?_⟩
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  let W : Submodule ℂ (Fin (F.dim α) → ℂ) := LinearMap.ker (Matrix.toLin' (T - c • 1))
  have hW : ∀ σ, ∀ w ∈ W, ((F.rep α σ).map Complex.ofReal).mulVec w ∈ W := by
    intro σ w hw
    have hw' : (T - c • 1).mulVec w = 0 := by
      have := hw
      simp only [W, LinearMap.mem_ker, Matrix.toLin'_apply] at this
      exact this
    have hcomm : (T - c • 1) * E3R F α σ = E3R F α σ * (T - c • 1) := by
      simp [sub_mul, mul_sub, h]
    show (Matrix.toLin' (T - c • 1)) _ = 0
    rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec]
    have := hcomm
    unfold E3R at this
    rw [this, ← Matrix.mulVec_mulVec, hw', Matrix.mulVec_zero]
  rcases F.irred α W hW with h0 | h1
  · exfalso
    apply hv.2
    have : v ∈ W := by
      have := hv.apply_eq_smul
      simp only [W, LinearMap.mem_ker]
      rw [Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      have h2 : T.mulVec v = c • v := by simpa using this
      rw [h2, sub_self]
    rw [h0] at this
    simpa using this
  · have : ∀ w, (T - c • 1).mulVec w = 0 := by
      intro w
      have : w ∈ W := by rw [h1]; trivial
      simp only [W, LinearMap.mem_ker, Matrix.toLin'_apply] at this
      exact this
    have h3 : T - c • 1 = 0 := by
      ext i j
      have := congrFun (this (Pi.single j 1)) i
      simpa [Matrix.mulVec_single_one] using this
    exact sub_eq_zero.mp h3

noncomputable def E3T {m : ℕ} (F : IrrepFamily m) (α β : F.ι)
    (X : Matrix (Fin (F.dim β)) (Fin (F.dim α)) ℂ) : Matrix (Fin (F.dim β)) (Fin (F.dim α)) ℂ :=
  ∑ σ : Equiv.Perm (Fin m), E3R F β σ * X * E3R F α σ⁻¹

lemma E3T_comm {m : ℕ} (F : IrrepFamily m) (α β : F.ι)
    (X : Matrix (Fin (F.dim β)) (Fin (F.dim α)) ℂ) (τ : Equiv.Perm (Fin m)) :
    E3R F β τ * E3T F α β X = E3T F α β X * E3R F α τ := by
  unfold E3T
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ ?_
  intro σ
  simp only [Equiv.coe_mulLeft]
  have e : E3R F α (τ*σ)⁻¹ * E3R F α τ = E3R F α σ⁻¹ := by
    rw [← E3R_mul]; congr 1; group
  have e2 : E3R F β τ * E3R F β σ = E3R F β (τ*σ) := (E3R_mul F β τ σ).symm
  show E3R F β τ * (E3R F β σ * X * E3R F α σ⁻¹) = E3R F β (τ * σ) * X * E3R F α (τ * σ)⁻¹ * E3R F α τ
  rw [← e2]
  simp only [Matrix.mul_assoc]
  rw [e]

lemma E3T_entry {m : ℕ} (F : IrrepFamily m) (α β : F.ι) (a : Fin (F.dim β)) (b : Fin (F.dim α))
    (k : Fin (F.dim β)) (l : Fin (F.dim α)) :
    E3T F α β (Matrix.single a b 1) k l =
      ∑ σ : Equiv.Perm (Fin m), ((F.rep β σ k a : ℝ) : ℂ) * ((F.rep α σ⁻¹ b l : ℝ) : ℂ) := by
  unfold E3T
  rw [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp [E3R, Matrix.mul_apply, Matrix.single_apply, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', ite_mul]

lemma E3_part2 {m : ℕ} (F : IrrepFamily m) (α β : F.ι) (h : α ≠ β)
    (i j : Fin (F.dim α)) (k p : Fin (F.dim β)) :
    ∑ σ : Equiv.Perm (Fin m), F.rep α σ i j * F.rep β (σ⁻¹) k p = 0 := by
  have hT := F.inequiv β α (Ne.symm h) (E3T F β α (Matrix.single j k 1)) (by
    intro σ
    exact (E3T_comm F β α _ σ).symm)
  have := E3T_entry F β α j k i p
  rw [hT] at this
  have h2 : ((∑ σ : Equiv.Perm (Fin m), F.rep α σ i j * F.rep β (σ⁻¹) k p : ℝ) : ℂ) = 0 := by
    push_cast
    simpa using this.symm
  exact_mod_cast h2

lemma E3_part1 {m : ℕ} (F : IrrepFamily m) (α : F.ι) (i j k p : Fin (F.dim α)) :
    (1 / (m.factorial : ℝ)) * ∑ σ : Equiv.Perm (Fin m), F.rep α σ i j * F.rep α (σ⁻¹) k p =
        if i = p ∧ j = k then 1 / (F.dim α : ℝ) else 0 := by
  obtain ⟨c, hc⟩ := E3_schur_scalar F α (E3T F α α (Matrix.single j k 1)) (E3T_comm F α α _)
  have htr : Matrix.trace (E3T F α α (Matrix.single j k 1)) = (m.factorial : ℂ) * (if j = k then 1 else 0) := by
    unfold E3T
    rw [Matrix.trace_sum]
    have : ∀ σ : Equiv.Perm (Fin m), Matrix.trace (E3R F α σ * Matrix.single j k (1:ℂ) * E3R F α σ⁻¹) =
        if j = k then 1 else 0 := by
      intro σ
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← E3R_mul]
      simp only [inv_mul_cancel, E3R_one, Matrix.one_mul]
      by_cases hjk : j = k
      · subst hjk; simp [Matrix.trace_single_eq_same]
      · simp [Matrix.trace_single_eq_of_ne (h := hjk), hjk]
    simp [this, Fintype.card_perm]
  rw [hc] at htr
  simp only [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at htr
  have hd : (F.dim α : ℂ) ≠ 0 := by exact_mod_cast (F.dim_pos α).ne'
  have hm : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
  have hc' : c = (m.factorial : ℂ) * (if j = k then 1 else 0) / (F.dim α) := by
    rw [eq_div_iff hd]; exact htr
  have := E3T_entry F α α j k i p
  rw [hc] at this
  have h2 : ((∑ σ : Equiv.Perm (Fin m), F.rep α σ i j * F.rep α (σ⁻¹) k p : ℝ) : ℂ)
      = (m.factorial : ℂ) * (if i = p ∧ j = k then (1 / (F.dim α : ℂ)) else 0) := by
    push_cast
    rw [← this, hc']
    by_cases h1 : i = p <;> by_cases h2 : j = k <;> simp [h1, h2, div_eq_mul_inv]
  have h3 : (∑ σ : Equiv.Perm (Fin m), F.rep α σ i j * F.rep α (σ⁻¹) k p : ℝ)
      = (m.factorial : ℝ) * (if i = p ∧ j = k then (1 / (F.dim α : ℝ)) else 0) := by
    apply Complex.ofReal_injective
    rw [h2]; push_cast
    split_ifs <;> simp [div_eq_mul_inv]
  rw [h3]
  have : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
  field_simp

theorem E3_eq139 {m : ℕ} (F : IrrepFamily m) :
    (∀ (α : F.ι) (i j k p : Fin (F.dim α)),
      (1 / (m.factorial : ℝ)) * ∑ σ : Equiv.Perm (Fin m), F.rep α σ i j * F.rep α (σ⁻¹) k p =
        if i = p ∧ j = k then 1 / (F.dim α : ℝ) else 0) ∧
    (∀ (α β : F.ι), α ≠ β → ∀ (i j : Fin (F.dim α)) (k p : Fin (F.dim β)),
      ∑ σ : Equiv.Perm (Fin m), F.rep α σ i j * F.rep β (σ⁻¹) k p = 0) :=
  ⟨fun α i j k p => E3_part1 F α i j k p, fun α β h i j k p => E3_part2 F α β h i j k p⟩

lemma E3_rep_inv {m : ℕ} (F : IrrepFamily m) (α : F.ι) (σ : Equiv.Perm (Fin m)) (k p : Fin (F.dim α)) :
    F.rep α σ⁻¹ k p = F.rep α σ p k := by
  have h1 : F.rep α σ⁻¹ * F.rep α σ = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have h2 := (Matrix.mem_orthogonalGroup_iff (Fin (F.dim α)) ℝ).mp (F.orth α σ)
  have h3 : F.rep α σ⁻¹ = (F.rep α σ).transpose := by
    calc F.rep α σ⁻¹ = F.rep α σ⁻¹ * (F.rep α σ * (F.rep α σ).transpose) := by rw [h2, Matrix.mul_one]
      _ = (F.rep α σ).transpose := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  rw [h3]
  rfl

lemma E3_mat_ext {ι : Type*} [Fintype ι] [DecidableEq ι] (M N : Matrix ι ι ℂ) (S : Set (ι → ℂ))
    (hS : Submodule.span ℂ S = ⊤) (h : ∀ v ∈ S, M.mulVec v = N.mulVec v) : M = N := by
  have : Matrix.toLin' M = Matrix.toLin' N :=
    LinearMap.ext_on hS (fun v hv => by simpa [Matrix.toLin'_apply] using h v hv)
  exact Matrix.toLin'.injective this

lemma E3_vecMulVec_mulVec {ι : Type*} [Fintype ι] (a b w : ι → ℂ) :
    (Matrix.vecMulVec a b).mulVec w = (b ⬝ᵥ w) • a := by
  ext x
  simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.mul_sum, Finset.sum_mul, mul_comm, mul_left_comm]

lemma E3_EOp_mulVec {m d : ℕ} {F : IrrepFamily m} (B : SchurBasis F d) (α : F.ι)
    (i j : Fin (F.dim α)) (s : B.R α) (l : Fin (F.dim α)) :
    (EOp B α i j).mulVec (B.vec α s l) = if j = l then B.vec α s i else 0 := by
  unfold EOp
  rw [Matrix.sum_mulVec]
  simp_rw [E3_vecMulVec_mulVec, B.orth_same]
  by_cases h : j = l <;> simp [h]

lemma E3_EOp_mulVec' {m d : ℕ} {F : IrrepFamily m} (B : SchurBasis F d) (α β : F.ι) (h : α ≠ β)
    (i j : Fin (F.dim α)) (s : B.R β) (l : Fin (F.dim β)) :
    (EOp B α i j).mulVec (B.vec β s l) = 0 := by
  unfold EOp
  rw [Matrix.sum_mulVec]
  simp_rw [E3_vecMulVec_mulVec, B.orth_diff α β h]
  simp

lemma E3_rhs_mulVec {m d : ℕ} {F : IrrepFamily m} (B : SchurBasis F d) (α β : F.ι)
    (i j : Fin (F.dim α)) (s : B.R β) (l : Fin (F.dim β)) :
    (((F.dim α : ℂ) / (m.factorial : ℂ)) •
        ∑ σ : Equiv.Perm (Fin m), ((F.rep α σ i j : ℝ) : ℂ) • tensorPermutation d m σ).mulVec
        (B.vec β s l) =
      ∑ k : Fin (F.dim β), (((F.dim α : ℂ) / (m.factorial : ℂ)) *
        ∑ σ : Equiv.Perm (Fin m), ((F.rep α σ i j : ℝ) : ℂ) * ((F.rep β σ k l : ℝ) : ℂ)) •
          B.vec β s k := by
  rw [Matrix.smul_mulVec, Matrix.sum_mulVec]
  simp_rw [Matrix.smul_mulVec, B.equivariant]
  simp_rw [Finset.smul_sum, smul_smul, Finset.mul_sum, Finset.sum_smul]
  rw [Finset.sum_comm]

theorem E3_eq86 {m d : ℕ} (F : IrrepFamily m) (B : SchurBasis F d) (α : F.ι)
    (i j : Fin (F.dim α)) :
    EOp B α i j =
      ((F.dim α : ℂ) / (m.factorial : ℂ)) •
        ∑ σ : Equiv.Perm (Fin m), ((F.rep α σ i j : ℝ) : ℂ) • tensorPermutation d m σ := by
  apply E3_mat_ext _ _ _ B.complete
  rintro v ⟨⟨β, s, l⟩, rfl⟩
  simp only
  rw [E3_rhs_mulVec]
  by_cases hαβ : α = β
  · subst hαβ
    rw [E3_EOp_mulVec]
    have hco : ∀ k : Fin (F.dim α), ((F.dim α : ℂ) / (m.factorial : ℂ)) *
        ∑ σ : Equiv.Perm (Fin m), ((F.rep α σ i j : ℝ) : ℂ) * ((F.rep α σ k l : ℝ) : ℂ) =
        if i = k ∧ j = l then 1 else 0 := by
      intro k
      have h1 := (E3_eq139 F).1 α i j l k
      have e : ∀ σ : Equiv.Perm (Fin m), F.rep α σ⁻¹ l k = F.rep α σ k l := fun σ => E3_rep_inv F α σ l k
      simp only [e] at h1
      have hd : (F.dim α : ℂ) ≠ 0 := by exact_mod_cast (F.dim_pos α).ne'
      have hm : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
      have h3 := congrArg (fun x : ℝ => (x : ℂ)) h1
      push_cast at h3
      have : ((F.dim α : ℂ) / (m.factorial : ℂ)) *
          ∑ σ : Equiv.Perm (Fin m), ((F.rep α σ i j : ℝ) : ℂ) * ((F.rep α σ k l : ℝ) : ℂ) =
          (F.dim α : ℂ) * (1 / (m.factorial : ℂ) *
          ∑ σ : Equiv.Perm (Fin m), ((F.rep α σ i j : ℝ) : ℂ) * ((F.rep α σ k l : ℝ) : ℂ)) := by ring
      rw [this, h3]
      split_ifs
      · push_cast; field_simp
      · simp
    simp only [hco]
    by_cases h : j = l <;> simp [h, ite_smul]
  · rw [E3_EOp_mulVec' B α β hαβ]
    symm
    apply Finset.sum_eq_zero
    intro k _
    have h1 := (E3_eq139 F).2 α β hαβ i j l k
    have e : ∀ σ : Equiv.Perm (Fin m), F.rep β σ⁻¹ l k = F.rep β σ k l := fun σ => E3_rep_inv F β σ l k
    simp only [e] at h1
    have h3 := congrArg (fun x : ℝ => (x : ℂ)) h1
    push_cast at h3
    rw [h3]; simp

theorem solution {m d : ℕ} (F : IrrepFamily m) (B : SchurBasis F d) (α : F.ι)
    (i j : Fin (F.dim α)) :
    EOp B α i j =
      ((F.dim α : ℂ) / (m.factorial : ℂ)) •
        ∑ σ : Equiv.Perm (Fin m), ((F.rep α σ i j : ℝ) : ℂ) • tensorPermutation d m σ :=
  E3_eq86 F B α i j
