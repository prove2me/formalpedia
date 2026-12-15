-- Prove2me | solution 1 for PTCommutant.OperatorBasis.theorem_9
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:35:11.717074+00:00
-- url     : https://prove2.me/submissions/7be143fe-406a-4d67-a427-921e2d3d5989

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


lemma E3_lift_castLE (k j : ℕ) (σ : Equiv.Perm (Fin k)) (i : Fin k) :
    liftPerm k j σ (Fin.castLE (Nat.le_add_right k j) i) = Fin.castLE (Nat.le_add_right k j) (σ i) := by
  have := Equiv.Perm.extendDomain_apply_image σ (Fin.castLEquiv (Nat.le_add_right k j)) i
  simpa [liftPerm, Equiv.Perm.extendDomainHom, Fin.castLEquiv] using this

lemma E3_lift_ge (k j : ℕ) (σ : Equiv.Perm (Fin k)) (x : Fin (k + j)) (h : k ≤ x.val) :
    liftPerm k j σ x = x := by
  have := Equiv.Perm.extendDomain_apply_not_subtype σ (Fin.castLEquiv (Nat.le_add_right k j))
    (b := x) (by simpa using h)
  simpa [liftPerm, Equiv.Perm.extendDomainHom] using this

lemma E3_P_mul {d n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    tensorPermutation d n (σ * τ) = tensorPermutation d n σ * tensorPermutation d n τ := by
  ext y x
  simp only [tensorPermutation, Matrix.of_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single (x ∘ τ.symm)]
  · have e : x ∘ ⇑(σ*τ).symm = (x ∘ τ.symm) ∘ σ.symm := by ext i; simp [Equiv.Perm.mul_def]
    simp [e]
  · intro z _ hz
    have : ¬ (z = x ∘ τ.symm) := hz
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma E3_P_mul_apply {d n : ℕ} (τ : Equiv.Perm (Fin n)) (X : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    (x y : Fin n → Fin d) : (tensorPermutation d n τ * X) x y = X (x ∘ τ) y := by
  simp only [tensorPermutation, Matrix.of_apply, Matrix.mul_apply]
  have e : (x ∘ τ) ∘ τ.symm = x := by ext i; simp
  rw [Finset.sum_eq_single (x ∘ τ)]
  · simp [e]
  · intro z _ hz
    have : ¬ (x = z ∘ τ.symm) := by
      intro h; apply hz; subst h; ext i; simp
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma E3_mul_P_apply {d n : ℕ} (τ : Equiv.Perm (Fin n)) (X : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    (x y : Fin n → Fin d) : (X * tensorPermutation d n τ) x y = X x (y ∘ τ.symm) := by
  simp only [tensorPermutation, Matrix.of_apply, Matrix.mul_apply]
  simp

lemma E3_P_mulVec {d n : ℕ} (τ : Equiv.Perm (Fin n)) (w : (Fin n → Fin d) → ℂ) (x : Fin n → Fin d) :
    (tensorPermutation d n τ).mulVec w x = w (x ∘ τ) := by
  simp only [tensorPermutation, Matrix.mulVec, dotProduct, Matrix.of_apply]
  have e : (x ∘ τ) ∘ τ.symm = x := by ext i; simp
  rw [Finset.sum_eq_single (x ∘ τ)]
  · simp [e]
  · intro z _ hz
    have : ¬ (x = z ∘ τ.symm) := by
      intro h; apply hz; subst h; ext i; simp
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma E3_ptLast_P_mul {d k : ℕ} (τ : Equiv.Perm (Fin (k + 1))) (hτ : τ (Fin.last k) = Fin.last k)
    (X : Op d (k + 1)) :
    ptLast (tensorPermutation d (k + 1) τ * X) = tensorPermutation d (k + 1) τ * ptLast X := by
  ext x y
  simp only [ptLast, Matrix.of_apply, E3_P_mul_apply]
  have h1 : Function.update x (Fin.last k) (y (Fin.last k)) ∘ τ =
      Function.update (x ∘ τ) (Fin.last k) (y (Fin.last k)) := by
    ext i
    by_cases hi : i = Fin.last k
    · subst hi; simp [hτ]
    · have : τ i ≠ Fin.last k := fun h => hi (τ.injective (h.trans hτ.symm))
      simp [hi, this]
  have h2 : (x ∘ τ) (Fin.last k) = x (Fin.last k) := by simp [hτ]
  rw [h1, h2]

lemma E3_ptLast_mul_P {d k : ℕ} (τ : Equiv.Perm (Fin (k + 1))) (hτ : τ (Fin.last k) = Fin.last k)
    (X : Op d (k + 1)) :
    ptLast (X * tensorPermutation d (k + 1) τ) = ptLast X * tensorPermutation d (k + 1) τ := by
  ext x y
  simp only [ptLast, Matrix.of_apply, E3_mul_P_apply]
  have hτ' : τ.symm (Fin.last k) = Fin.last k := by rw [Equiv.symm_apply_eq]; exact hτ.symm
  have h1 : Function.update y (Fin.last k) (x (Fin.last k)) ∘ τ.symm =
      Function.update (y ∘ τ.symm) (Fin.last k) (x (Fin.last k)) := by
    ext i
    by_cases hi : i = Fin.last k
    · subst hi; simp [hτ']
    · have : τ.symm i ≠ Fin.last k := fun h => hi (τ.symm.injective (h.trans hτ'.symm))
      simp [hi, this]
  have h2 : (y ∘ τ.symm) (Fin.last k) = y (Fin.last k) := by simp [hτ']
  rw [h1, h2]

lemma E3_fin_cases {m : ℕ} (i : Fin (m + 2)) :
    (∃ j : Fin m, i = Fin.castLE (Nat.le_add_right m 2) j) ∨ i = ⟨m, by omega⟩ ∨ i = Fin.last (m + 1) := by
  rcases i with ⟨i, hi⟩
  by_cases h1 : i < m
  · left; exact ⟨⟨i, h1⟩, by ext; simp⟩
  · right
    by_cases h2 : i = m
    · left; ext; simp [h2]
    · right; ext; simp; omega

lemma E3_embed_P {d m : ℕ} (σ : Equiv.Perm (Fin m)) :
    embedOp (tensorPermutation d m σ) = tensorPermutation d (m + 2) (liftPerm m 2 σ) := by
  ext x y
  have hs : (liftPerm m 2 σ).symm = liftPerm m 2 σ⁻¹ := by rw [map_inv]; rfl
  simp only [embedOp, tensorPermutation, Matrix.of_apply, hs]
  have hM : (liftPerm m 2 σ⁻¹) ⟨m, by omega⟩ = ⟨m, by omega⟩ := E3_lift_ge m 2 _ _ (by simp)
  have hL : (liftPerm m 2 σ⁻¹) (Fin.last (m + 1)) = Fin.last (m + 1) := E3_lift_ge m 2 _ _ (by simp)
  have hC : ∀ i : Fin m, (liftPerm m 2 σ⁻¹) (Fin.castLE (Nat.le_add_right m 2) i) =
      Fin.castLE (Nat.le_add_right m 2) (σ⁻¹ i) := E3_lift_castLE m 2 _
  have hσ : σ.symm = σ⁻¹ := rfl
  rw [hσ]
  generalize liftPerm m 2 σ⁻¹ = T at hM hL hC ⊢
  by_cases h : x = y ∘ T
  · have h1 : (fun i : Fin m => x (Fin.castLE (Nat.le_add_right m 2) i)) =
        (fun i : Fin m => y (Fin.castLE (Nat.le_add_right m 2) i)) ∘ ⇑(σ⁻¹) := by
      funext i; rw [h]; simp only [Function.comp_apply, hC]
    have h2 : x ⟨m, by omega⟩ = y ⟨m, by omega⟩ := by rw [h]; simp only [Function.comp_apply, hM]
    have h3 : x (Fin.last (m + 1)) = y (Fin.last (m + 1)) := by rw [h]; simp only [Function.comp_apply, hL]
    rw [if_pos h, if_pos h1, if_pos ⟨h2, h3⟩]; simp
  · rw [if_neg h]
    by_cases h1 : (fun i : Fin m => x (Fin.castLE (Nat.le_add_right m 2) i)) =
        (fun i : Fin m => y (Fin.castLE (Nat.le_add_right m 2) i)) ∘ ⇑(σ⁻¹)
    · by_cases h2 : x ⟨m, by omega⟩ = y ⟨m, by omega⟩ ∧ x (Fin.last (m + 1)) = y (Fin.last (m + 1))
      · exfalso; apply h
        funext i
        rcases E3_fin_cases i with ⟨j, rfl⟩ | rfl | rfl
        · have := congrFun h1 j
          simp only [Function.comp_apply, hC] at this ⊢
          exact this
        · simp only [Function.comp_apply, hM]; exact h2.1
        · simp only [Function.comp_apply, hL]; exact h2.2
      · rw [if_neg h2]; simp
    · rw [if_neg h1]; simp

lemma E3_ne_L {m : ℕ} (j : Fin m) : Fin.castLE (Nat.le_add_right m 2) j ≠ Fin.last (m + 1) := by
  intro h; have := congrArg Fin.val h; simp at this; omega

lemma E3_ne_M {m : ℕ} (j : Fin m) : Fin.castLE (Nat.le_add_right m 2) j ≠ (⟨m, by omega⟩ : Fin (m + 2)) := by
  intro h; have := congrArg Fin.val h; simp at this; omega

lemma E3_ML {m : ℕ} : (⟨m, by omega⟩ : Fin (m + 2)) ≠ Fin.last (m + 1) := by
  intro h; have := congrArg Fin.val h; simp at this

lemma E3_ptSwap {d m : ℕ} (x y : Site d (m + 2)) :
    ptLast (tensorPermutation d (m + 2) (swapLast m)) x y =
      if ((∀ i : Fin m, x (Fin.castLE (Nat.le_add_right m 2) i) = y (Fin.castLE (Nat.le_add_right m 2) i)) ∧
        x ⟨m, by omega⟩ = x (Fin.last (m + 1)) ∧ y ⟨m, by omega⟩ = y (Fin.last (m + 1))) then 1 else 0 := by
  simp only [ptLast, tensorPermutation, Matrix.of_apply, swapLast, Equiv.symm_swap]
  have hML := @E3_ML m
  congr 1
  apply propext
  constructor
  · intro h
    have hM := congrFun h ⟨m, by omega⟩
    have hL := congrFun h (Fin.last (m + 1))
    simp [Function.update, hML, hML.symm] at hM hL
    refine ⟨fun i => ?_, hM, hL.symm⟩
    have := congrFun h (Fin.castLE (Nat.le_add_right m 2) i)
    simpa [Function.update, E3_ne_L i, E3_ne_M i, Equiv.swap_apply_of_ne_of_ne (E3_ne_M i) (E3_ne_L i)] using this
  · rintro ⟨h1, h2, h3⟩
    funext i
    rcases E3_fin_cases i with ⟨j, rfl⟩ | rfl | rfl
    · simp [Function.update, E3_ne_L j, E3_ne_M j, Equiv.swap_apply_of_ne_of_ne (E3_ne_M j) (E3_ne_L j), h1 j]
    · simp [Function.update, hML, hML.symm, h2]
    · simp [Function.update, hML, hML.symm, h3]

lemma E3_M0 {d m : ℕ} (E : Op d m) (u v : Site d (m + 2)) :
    (embedOp E * ptLast (tensorPermutation d (m + 2) (swapLast m))) u v =
      if (u ⟨m, by omega⟩ = u (Fin.last (m + 1)) ∧ v ⟨m, by omega⟩ = v (Fin.last (m + 1))) then
        E (fun i => u (Fin.castLE (Nat.le_add_right m 2) i)) (fun i => v (Fin.castLE (Nat.le_add_right m 2) i))
      else 0 := by
  have hML := @E3_ML m
  rw [Matrix.mul_apply]
  let z0 : Site d (m + 2) := Function.update (Function.update v ⟨m, by omega⟩ (u ⟨m, by omega⟩)) (Fin.last (m + 1)) (u (Fin.last (m + 1)))
  have hz0c : ∀ j : Fin m, z0 (Fin.castLE (Nat.le_add_right m 2) j) = v (Fin.castLE (Nat.le_add_right m 2) j) := by
    intro j; simp [z0, Function.update, E3_ne_L j, E3_ne_M j]
  have hz0M : z0 ⟨m, by omega⟩ = u ⟨m, by omega⟩ := by simp [z0, Function.update, hML]
  have hz0L : z0 (Fin.last (m + 1)) = u (Fin.last (m + 1)) := by simp [z0]
  rw [Finset.sum_eq_single z0]
  · simp only [embedOp, Matrix.of_apply, E3_ptSwap, hz0M, hz0L]
    have : (fun i : Fin m => z0 (Fin.castLE (Nat.le_add_right m 2) i)) = (fun i : Fin m => v (Fin.castLE (Nat.le_add_right m 2) i)) := funext hz0c
    simp only [this]
    by_cases h1 : u ⟨m, by omega⟩ = u (Fin.last (m + 1))
    · by_cases h2 : v ⟨m, by omega⟩ = v (Fin.last (m + 1))
      · simp [h1, h2, hz0c]
      · simp [h2]
    · simp [h1]
  · intro z _ hz
    simp only [embedOp, Matrix.of_apply, E3_ptSwap]
    by_cases hc : (∀ i : Fin m, z (Fin.castLE (Nat.le_add_right m 2) i) = v (Fin.castLE (Nat.le_add_right m 2) i)) ∧
        z ⟨m, by omega⟩ = z (Fin.last (m + 1)) ∧ v ⟨m, by omega⟩ = v (Fin.last (m + 1))
    · by_cases he : u ⟨m, by omega⟩ = z ⟨m, by omega⟩ ∧ u (Fin.last (m + 1)) = z (Fin.last (m + 1))
      · exfalso; apply hz
        funext i
        rcases E3_fin_cases i with ⟨j, rfl⟩ | rfl | rfl
        · rw [hc.1 j, hz0c j]
        · rw [hz0M, he.1]
        · rw [hz0L, he.2]
      · rw [if_neg he]; simp
    · rw [if_neg hc]; simp
  · intro h; exact absurd (Finset.mem_univ _) h

lemma E3_vOp_formula {m d : ℕ} {F : IrrepFamily m} (B : SchurBasis F d)
    (π : Fin (m + 1) → Equiv.Perm (Fin (m + 1))) (a b : Fin (m + 1)) (α : F.ι) (i j : Fin (F.dim α)) :
    vOp B π a b α i j =
      tensorPermutation d (m + 2) (liftPerm (m + 1) 1 (π a)) * embedOp (EOp B α i j) *
        ptLast (tensorPermutation d (m + 2) (swapLast m)) *
        tensorPermutation d (m + 2) ((liftPerm (m + 1) 1 (π b))⁻¹) := by
  ext x y
  have hd : d ≠ 0 := by
    rintro rfl; exact Fin.elim0 (x ⟨0, by omega⟩)
  have hs : ((Real.sqrt d : ℝ) : ℂ) ≠ 0 := by
    have : (0:ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero hd)
    exact_mod_cast this.ne'
  have e : ∀ (A B' C D : Op d (m + 2)), A * B' * C * D = A * ((B' * C) * D) := by
    intros; simp only [Matrix.mul_assoc]
  rw [e, E3_P_mul_apply, E3_mul_P_apply, E3_M0]
  simp only [vOp, Matrix.sum_apply, Matrix.vecMulVec_apply, psi, E3_P_mulVec, EOp, withPhiPlus,
    Pi.smul_apply, smul_eq_mul, Pi.star_apply]
  simp only [Equiv.Perm.inv_def, Equiv.symm_symm]
  set u := x ∘ ⇑(liftPerm (m + 1) 1 (π a)) with hu
  set v := y ∘ ⇑(liftPerm (m + 1) 1 (π b)) with hv
  have hst : star ((Real.sqrt d : ℝ) : ℂ) = ((Real.sqrt d : ℝ) : ℂ) := Complex.conj_ofReal _
  by_cases h1 : u ⟨m, by omega⟩ = u (Fin.last (m + 1))
  · by_cases h2 : v ⟨m, by omega⟩ = v (Fin.last (m + 1))
    · simp only [h1, h2, and_self, if_true]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [star_mul', star_mul', star_inv₀, hst]
      field_simp
    · simp [h1, h2]
  · simp [h1]

lemma E3_V_decomp {m d : ℕ} (F : IrrepFamily m) (B : SchurBasis F d) (σ : Equiv.Perm (Fin m)) :
    tensorPermutation d m σ =
      ∑ α : F.ι, ∑ i : Fin (F.dim α), ∑ j : Fin (F.dim α), ((F.rep α σ i j : ℝ) : ℂ) • EOp B α i j := by
  apply E3_mat_ext _ _ _ B.complete
  rintro v ⟨⟨β, s, l⟩, rfl⟩
  simp only
  rw [B.equivariant]
  simp_rw [Matrix.sum_mulVec, Matrix.smul_mulVec]
  rw [Finset.sum_eq_single β]
  · simp_rw [E3_EOp_mulVec]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  · intro α _ hα
    simp [E3_EOp_mulVec' B α β hα]
  · simp

lemma E3_embed_sum {d m : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Op d m) :
    embedOp (∑ i ∈ s, f i) = ∑ i ∈ s, embedOp (f i) := by
  ext x y
  simp [embedOp, Matrix.sum_apply, Finset.sum_mul]

lemma E3_embed_smul {d m : ℕ} (c : ℂ) (X : Op d m) : embedOp (c • X) = c • embedOp X := by
  ext x y
  simp [embedOp, mul_assoc]

noncomputable def E3embedL (d m : ℕ) : Op d m →ₗ[ℂ] Op d (m + 2) where
  toFun := embedOp
  map_add' X Y := by
    ext x y; simp only [embedOp, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp
  map_smul' c X := by
    simpa using E3_embed_smul c X

noncomputable def E3Phi (d m : ℕ) (A Bm C : Op d (m + 2)) : Op d m →ₗ[ℂ] Op d (m + 2) :=
  (LinearMap.mulRight ℂ C) ∘ₗ (LinearMap.mulRight ℂ Bm) ∘ₗ (LinearMap.mulLeft ℂ A) ∘ₗ E3embedL d m

lemma E3Phi_apply (d m : ℕ) (A Bm C : Op d (m + 2)) (X : Op d m) :
    E3Phi d m A Bm C X = A * embedOp X * Bm * C := rfl

lemma E3_lift1_last {m : ℕ} (τ : Equiv.Perm (Fin (m + 1))) :
    liftPerm (m + 1) 1 τ (Fin.last (m + 1)) = Fin.last (m + 1) :=
  E3_lift_ge (m + 1) 1 τ _ (by simp)

lemma E3_lift2_last {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    liftPerm m 2 σ (Fin.last (m + 1)) = Fin.last (m + 1) :=
  E3_lift_ge m 2 σ _ (by simp)

lemma E3_key {m d : ℕ} (π : Fin (m + 1) → Equiv.Perm (Fin (m + 1))) (a b : Fin (m + 1))
    (σ : Equiv.Perm (Fin m)) :
    E3Phi d m (tensorPermutation d (m + 2) (liftPerm (m + 1) 1 (π a)))
      (ptLast (tensorPermutation d (m + 2) (swapLast m)))
      (tensorPermutation d (m + 2) ((liftPerm (m + 1) 1 (π b))⁻¹)) (tensorPermutation d m σ) =
    ptLast (tensorPermutation d (m + 2) (fPerm π b a σ)) := by
  have hAσ : (liftPerm (m + 1) 1 (π a) * liftPerm m 2 σ) (Fin.last (m + 1)) = Fin.last (m + 1) := by
    simp [Equiv.Perm.mul_apply, E3_lift1_last, E3_lift2_last]
  have hB : ((liftPerm (m + 1) 1 (π b))⁻¹) (Fin.last (m + 1)) = Fin.last (m + 1) := by
    rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]; exact (E3_lift1_last _).symm
  rw [E3Phi_apply, E3_embed_P, ← E3_P_mul, ← E3_ptLast_P_mul _ hAσ, ← E3_ptLast_mul_P _ hB,
    ← E3_P_mul, ← E3_P_mul]
  rfl

lemma E3_vOp_Phi {m d : ℕ} {F : IrrepFamily m} (B : SchurBasis F d)
    (π : Fin (m + 1) → Equiv.Perm (Fin (m + 1))) (a b : Fin (m + 1)) (α : F.ι) (i j : Fin (F.dim α)) :
    vOp B π a b α i j = E3Phi d m (tensorPermutation d (m + 2) (liftPerm (m + 1) 1 (π a)))
      (ptLast (tensorPermutation d (m + 2) (swapLast m)))
      (tensorPermutation d (m + 2) ((liftPerm (m + 1) 1 (π b))⁻¹)) (EOp B α i j) := by
  rw [E3Phi_apply]; exact E3_vOp_formula B π a b α i j

lemma E3_th9_1 {m d : ℕ} (F : IrrepFamily m) (B : SchurBasis F d)
    (π : Fin (m + 1) → Equiv.Perm (Fin (m + 1))) (a b : Fin (m + 1)) (α : F.ι) (i j : Fin (F.dim α)) :
    vOp B π a b α i j =
        ((F.dim α : ℂ) / (m.factorial : ℂ)) •
          ∑ σ : Equiv.Perm (Fin m), ((F.rep α σ i j : ℝ) : ℂ) •
            ptLast (tensorPermutation d (m + 2) (fPerm π b a σ)) := by
  rw [E3_vOp_Phi, E3_eq86 F B α i j, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_smul, E3_key]

lemma E3_th9_3 {m d : ℕ} (F : IrrepFamily m) (B : SchurBasis F d)
    (π : Fin (m + 1) → Equiv.Perm (Fin (m + 1))) (a b : Fin (m + 1)) (σ : Equiv.Perm (Fin m)) :
    ptLast (tensorPermutation d (m + 2) (fPerm π a b σ)) =
        ∑ α : F.ι, ∑ i : Fin (F.dim α), ∑ j : Fin (F.dim α),
          ((F.rep α σ i j : ℝ) : ℂ) • vOp B π b a α i j := by
  rw [← E3_key (d := d) π b a σ, E3_V_decomp F B σ]
  simp only [map_sum, map_smul]
  simp_rw [E3_vOp_Phi]

lemma E3_th9_2 {m d : ℕ} (F : IrrepFamily m) (B : SchurBasis F d)
    (π : Fin (m + 1) → Equiv.Perm (Fin (m + 1))) (a b : Fin (m + 1)) (α : F.ι) (i j : Fin (F.dim α)) :
    vOp B π a b α i j ∈ algA d m := by
  rw [E3_th9_1 F B π a b α i j]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun σ _ => Submodule.smul_mem _ _ ?_)
  exact Submodule.subset_span ⟨_, rfl⟩

lemma E3_fPerm_last {m : ℕ} (π : Fin (m + 1) → Equiv.Perm (Fin (m + 1))) (hπ : ∀ k, π k (Fin.last m) = k)
    (a b : Fin (m + 1)) (σ : Equiv.Perm (Fin m)) :
    fPerm π b a σ (Fin.last (m + 1)) ≠ Fin.last (m + 1) := by
  have hB : ((liftPerm (m + 1) 1 (π b))⁻¹) (Fin.last (m + 1)) = Fin.last (m + 1) := by
    rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]; exact (E3_lift1_last _).symm
  have hM : (⟨m, by omega⟩ : Fin (m + 2)) = Fin.castLE (Nat.le_add_right (m + 1) 1) (Fin.last m) := by
    ext; simp
  have hlast : liftPerm m 2 σ (⟨m, by omega⟩ : Fin (m + 2)) = ⟨m, by omega⟩ :=
    E3_lift_ge m 2 σ _ (by simp)
  unfold fPerm swapLast
  simp only [Equiv.Perm.mul_apply, hB, Equiv.swap_apply_right, hlast]
  rw [hM, E3_lift_castLE, hπ]
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

lemma E3_eq21_3 {m d : ℕ} (F : IrrepFamily m) (B : SchurBasis F d)
    (π : Fin (m + 1) → Equiv.Perm (Fin (m + 1))) (hπ : ∀ k, π k (Fin.last m) = k)
    (a b : Fin (m + 1)) (α : F.ι) (i j : Fin (F.dim α)) :
    vOp B π a b α i j ∈ algM d m := by
  rw [E3_th9_1 F B π a b α i j]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun σ _ => Submodule.smul_mem _ _ ?_)
  exact Submodule.subset_span ⟨⟨fPerm π b a σ, E3_fPerm_last π hπ a b σ⟩, rfl⟩

lemma E3_eq21_1 {m d : ℕ} (F : IrrepFamily m) (B : SchurBasis F d) (α : F.ι) (i j : Fin (F.dim α)) :
    EOp B α i j ∈ groupAlg d m := by
  rw [E3_eq86 F B α i j]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun σ _ => Submodule.smul_mem _ _ ?_)
  exact Submodule.subset_span ⟨σ, rfl⟩

theorem solution {m d : ℕ} (F : IrrepFamily m) (B : SchurBasis F d)
    (π : Fin (m + 1) → Equiv.Perm (Fin (m + 1))) (hπ : ∀ k, π k (Fin.last m) = k) :
    (∀ (a b : Fin (m + 1)) (α : F.ι) (i j : Fin (F.dim α)),
      vOp B π a b α i j =
        ((F.dim α : ℂ) / (m.factorial : ℂ)) •
          ∑ σ : Equiv.Perm (Fin m), ((F.rep α σ i j : ℝ) : ℂ) •
            ptLast (tensorPermutation d (m + 2) (fPerm π b a σ))) ∧
    (∀ (a b : Fin (m + 1)) (α : F.ι) (i j : Fin (F.dim α)), vOp B π a b α i j ∈ algA d m) ∧
    (∀ (a b : Fin (m + 1)) (σ : Equiv.Perm (Fin m)),
      ptLast (tensorPermutation d (m + 2) (fPerm π a b σ)) =
        ∑ α : F.ι, ∑ i : Fin (F.dim α), ∑ j : Fin (F.dim α),
          ((F.rep α σ i j : ℝ) : ℂ) • vOp B π b a α i j) :=
  ⟨fun a b α i j => E3_th9_1 F B π a b α i j, fun a b α i j => E3_th9_2 F B π a b α i j,
   fun a b σ => E3_th9_3 F B π a b σ⟩
