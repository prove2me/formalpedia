-- Prove2me | solution 1 for TransducerLCU.corollary_3_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:03:48.31947+00:00
-- url     : https://prove2.me/submissions/4c98fff3-d650-4066-b603-3c29fe4ad410

import Definitions.hex_73.hex_c9.Def_TransducerLCU_OracleCircuit
import Definitions.hex_fa.hex_6d.Def_TransducerLCU_BlockEncoding
import Definitions.hex_a9.hex_b1.Def_TransducerLCU_Transducer
import Theorems.hex_f2.hex_ba.Thm_TransducerLCU_lemma_2_7
import Theorems.hex_ba.hex_69.Thm_TransducerLCU_lemma_3_2

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Matrix

namespace C33
open TransducerLCU

open scoped Matrix.Norms.L2Operator in
lemma opNorm_le_of {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (C : ℝ) (hC : 0 ≤ C) (h : ∀ v : n → ℂ, vnorm (A *ᵥ v) ≤ C * vnorm v) :
    ‖A‖ ≤ C := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC (fun x => ?_)
  have h1 := h (WithLp.equiv 2 _ x)
  simp only [vnorm] at h1
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  convert h1 using 2
  · simp [Matrix.toEuclideanLin]
  · rfl

open scoped Matrix.Norms.L2Operator in
lemma vnorm_le_of_opNorm {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (v : n → ℂ) : vnorm (A *ᵥ v) ≤ ‖A‖ * vnorm v := by
  have h := Matrix.l2_opNorm_mulVec A ((WithLp.equiv 2 _).symm v)
  simp only [vnorm]
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq] at h
  convert h using 2
  · simp
  · rfl

lemma vnorm_sq {n : Type} [Fintype n] (v : n → ℂ) : vnorm v ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  unfold vnorm
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun i _ => by positivity))]

lemma vnorm_nonneg {n : Type} [Fintype n] (v : n → ℂ) : 0 ≤ vnorm v := Real.sqrt_nonneg _

lemma vnorm_eq_norm {n : Type} [Fintype n] (v : n → ℂ) :
    vnorm v = ‖(WithLp.equiv 2 (n → ℂ)).symm v‖ := by
  unfold vnorm
  rw [EuclideanSpace.norm_eq]
  rfl

lemma vnorm_add {n : Type} [Fintype n] (u v : n → ℂ) : vnorm (u + v) ≤ vnorm u + vnorm v := by
  rw [vnorm_eq_norm, vnorm_eq_norm, vnorm_eq_norm]
  have : (WithLp.equiv 2 (n → ℂ)).symm (u + v) =
      (WithLp.equiv 2 (n → ℂ)).symm u + (WithLp.equiv 2 (n → ℂ)).symm v := rfl
  rw [this]
  exact norm_add_le _ _

lemma vnorm_sub {n : Type} [Fintype n] (u v : n → ℂ) : vnorm (u - v) ≤ vnorm u + vnorm v := by
  rw [vnorm_eq_norm, vnorm_eq_norm, vnorm_eq_norm]
  have : (WithLp.equiv 2 (n → ℂ)).symm (u - v) =
      (WithLp.equiv 2 (n → ℂ)).symm u - (WithLp.equiv 2 (n → ℂ)).symm v := rfl
  rw [this]
  exact norm_sub_le _ _

lemma vnorm_unitary {n : Type} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ)
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (v : n → ℂ) : vnorm (U *ᵥ v) = vnorm v := by
  have hUU : Uᴴ * U = 1 := by
    have := (Matrix.mem_unitaryGroup_iff').mp hU
    rwa [Matrix.star_eq_conjTranspose] at this
  have h1 : ∀ w : n → ℂ, ((∑ i, ‖w i‖ ^ 2 : ℝ) : ℂ) = star w ⬝ᵥ w := by
    intro w
    push_cast
    simp only [dotProduct, Pi.star_apply]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  have h2 : star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hUU, Matrix.vecMul_one]
  unfold vnorm
  congr 1
  have := h1 (U *ᵥ v)
  rw [h2, ← h1 v] at this
  exact_mod_cast this

lemma submatrix_unitary {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A ∈ Matrix.unitaryGroup n ℂ) (f g : m ≃ n) :
    A.submatrix f g ∈ Matrix.unitaryGroup m ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv, ← Matrix.star_eq_conjTranspose,
    (Matrix.mem_unitaryGroup_iff').mp hA, Matrix.submatrix_one_equiv]

lemma bd_unitary {J : Type} [Fintype J] [DecidableEq J] (G : J → Type) [∀ j, Fintype (G j)]
    [∀ j, DecidableEq (G j)] (S : ∀ j, Matrix (G j) (G j) ℂ)
    (hS : ∀ j, S j ∈ Matrix.unitaryGroup (G j) ℂ) :
    Matrix.blockDiagonal' S ∈ Matrix.unitaryGroup (Σ j, G j) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.blockDiagonal'_conjTranspose,
    ← Matrix.blockDiagonal'_mul]
  have : (fun j => (S j)ᴴ * S j) = fun j => (1 : Matrix (G j) (G j) ℂ) := by
    funext j
    rw [← Matrix.star_eq_conjTranspose]
    exact (Matrix.mem_unitaryGroup_iff').mp (hS j)
  rw [this]
  exact Matrix.blockDiagonal'_one

lemma vnorm_comp_equiv {m n : Type} [Fintype m] [Fintype n] (w : m → ℂ) (g : n ≃ m) :
    vnorm (w ∘ g) = vnorm w := by
  unfold vnorm
  congr 1
  exact Equiv.sum_comp g (fun i => ‖w i‖ ^ 2)

open scoped Matrix.Norms.L2Operator in
lemma opNorm_submatrix_le {m₁ n₁ m₂ n₂ : Type} [Fintype m₁] [DecidableEq m₁] [Fintype n₁]
    [DecidableEq n₁] [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    (A : Matrix m₁ n₁ ℂ) (g : m₂ ≃ m₁) (h : n₂ ≃ n₁) : ‖A.submatrix g h‖ ≤ ‖A‖ := by
  apply opNorm_le_of _ _ (norm_nonneg _)
  intro v
  have e : (A.submatrix g h) *ᵥ v = (A *ᵥ (v ∘ h.symm)) ∘ g := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp]
    rw [← h.sum_comp]
    simp
  rw [e, vnorm_comp_equiv]
  have := vnorm_le_of_opNorm A (v ∘ h.symm)
  rw [vnorm_comp_equiv] at this
  exact this


lemma vnorm_le_sq {n : Type} [Fintype n] (v : n → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (h : vnorm v ^ 2 ≤ C ^ 2) : vnorm v ≤ C := by
  nlinarith [vnorm_nonneg v]

section Stage
variable {X H K : Type} [Fintype X] [DecidableEq X] [Fintype H] [DecidableEq H] [Fintype K]
  [DecidableEq K] {nz : ℕ}

lemma tBlock_ct (S : Matrix (H ⊕ K) (H ⊕ K) ℂ) : tBlock Sᴴ = (tBlock S)ᴴ := by
  ext i j; rfl

lemma adj_transducer (S : Matrix (H ⊕ K) (H ⊕ K) ℂ) (V : Matrix H H ℂ) (Γ : Matrix K H ℂ)
    (hS : IsTransducer S V Γ) (hV : V ∈ Matrix.unitaryGroup H ℂ) :
    IsTransducer Sᴴ Vᴴ (Γ * Vᴴ) := by
  have hSu := hS.1
  have hSS : Sᴴ * S = 1 := by
    have := (Matrix.mem_unitaryGroup_iff').mp hSu; rwa [Matrix.star_eq_conjTranspose] at this
  have hVV : V * Vᴴ = 1 := by
    have := (Matrix.mem_unitaryGroup_iff).mp hV; rwa [Matrix.star_eq_conjTranspose] at this
  refine ⟨?_, ?_⟩
  · rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem hSu
  · have h2 : S * Matrix.fromRows (1 : Matrix H H ℂ) Γ = Matrix.fromRows V Γ := hS.2
    have h3 : S * Matrix.fromRows Vᴴ (Γ * Vᴴ) = Matrix.fromRows (1 : Matrix H H ℂ) (Γ * Vᴴ) := by
      have e1 : Matrix.fromRows Vᴴ (Γ * Vᴴ) = Matrix.fromRows (1 : Matrix H H ℂ) Γ * Vᴴ := by
        rw [Matrix.fromRows_mul, Matrix.one_mul]
      rw [e1, ← Matrix.mul_assoc, h2, Matrix.fromRows_mul, hVV]
    calc Sᴴ * Matrix.fromRows (1 : Matrix H H ℂ) (Γ * Vᴴ) = Sᴴ * (S * Matrix.fromRows Vᴴ (Γ * Vᴴ)) := by
          rw [h3]
      _ = Matrix.fromRows Vᴴ (Γ * Vᴴ) := by rw [← Matrix.mul_assoc, hSS, Matrix.one_mul]

def tau (e : X ≃ H × Fin nz) : X ⊕ (K × Fin nz) ≃ (H ⊕ K) × Fin nz :=
  (Equiv.sumCongr e (Equiv.refl _)).trans (Equiv.sumProdDistrib H K (Fin nz)).symm

lemma tau_inl (e : X ≃ H × Fin nz) (x : X) :
    tau (K := K) e (Sum.inl x) = (Sum.inl (e x).1, (e x).2) := rfl

lemma tau_inr (e : X ≃ H × Fin nz) (k : K) (z : Fin nz) :
    tau (X := X) (H := H) e (Sum.inr (k, z)) = (Sum.inr k, z) := rfl

def Ph (ctrl : Fin nz → Bool) : Matrix (K × Fin nz) (K × Fin nz) ℂ :=
  Matrix.diagonal (fun p => if ctrl p.2 then 1 else -1)

def GammaC (e : X ≃ H × Fin nz) (adj : Bool) (ctrl : Fin nz → Bool) (Γ : Matrix K H ℂ)
    (V : Matrix H H ℂ) : Matrix (K × Fin nz) X ℂ :=
  fun p x => if ctrl p.2 ∧ (e x).2 = p.2 then (if adj then Γ * Vᴴ else Γ) p.1 (e x).1 else 0

def Sstage (e : X ≃ H × Fin nz) (adj : Bool) (ctrl : Fin nz → Bool) (G₁ G₀ : Matrix X X ℂ)
    (S : Matrix (H ⊕ K) (H ⊕ K) ℂ) : Matrix (X ⊕ (K × Fin nz)) (X ⊕ (K × Fin nz)) ℂ :=
  Matrix.fromBlocks G₁ 0 0 (Ph ctrl) * (controlledCall adj ctrl S).submatrix (tau e) (tau e) *
    Matrix.fromBlocks G₀ 0 0 1

def Ft (e : X ≃ H × Fin nz) (ctrl : Fin nz → Bool) (Γa : Matrix K H ℂ) :
    Matrix ((H ⊕ K) × Fin nz) X ℂ :=
  fun p x => if (e x).2 = p.2 then
    (if ctrl p.2 then Matrix.fromRows (1 : Matrix H H ℂ) Γa p.1 (e x).1
      else (if p.1 = Sum.inl (e x).1 then 1 else 0)) else 0

def Rt (e : X ≃ H × Fin nz) (ctrl : Fin nz → Bool) (Va : Matrix H H ℂ) (Γa : Matrix K H ℂ) :
    Matrix ((H ⊕ K) × Fin nz) X ℂ :=
  fun p x => if (e x).2 = p.2 then
    (if ctrl p.2 then Matrix.fromRows Va Γa p.1 (e x).1
      else (if p.1 = Sum.inl (e x).1 then 1 else 0)) else 0

lemma C_mul_Ft (e : X ≃ H × Fin nz) (adj : Bool) (ctrl : Fin nz → Bool)
    (S : Matrix (H ⊕ K) (H ⊕ K) ℂ) (Va : Matrix H H ℂ) (Γa : Matrix K H ℂ)
    (hSa : (if adj then Sᴴ else S) * Matrix.fromRows (1 : Matrix H H ℂ) Γa = Matrix.fromRows Va Γa) :
    controlledCall adj ctrl S * Ft e ctrl Γa = Rt e ctrl Va Γa := by
  ext ⟨w1, z⟩ x
  rw [Matrix.mul_apply, Fintype.sum_prod_type_right, Finset.sum_eq_single z]
  · simp only [controlledCall, if_true]
    by_cases hc : ctrl z = true
    · simp only [hc, if_true, Ft, Rt]
      by_cases hz : (e x).2 = z
      · simp only [hz, if_true]
        rw [← hSa, Matrix.mul_apply]
      · simp only [hz, if_false, mul_zero, Finset.sum_const_zero]
    · simp only [hc, Bool.false_eq_true, if_false, Ft, Rt]
      by_cases hz : (e x).2 = z
      · simp only [hz, if_true, Matrix.one_apply]
        rw [Finset.sum_eq_single w1]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · simp
      · simp only [hz, if_false, mul_zero, Finset.sum_const_zero]
  · intro z' _ hz'
    refine Finset.sum_eq_zero (fun w1' _ => ?_)
    simp only [controlledCall, Ne.symm hz', if_false, zero_mul]
  · simp

lemma fromRows_GammaC (e : X ≃ H × Fin nz) (adj : Bool) (ctrl : Fin nz → Bool)
    (Γ : Matrix K H ℂ) (V : Matrix H H ℂ) :
    Matrix.fromRows (1 : Matrix X X ℂ) (GammaC e adj ctrl Γ V) =
      (Ft e ctrl (if adj then Γ * Vᴴ else Γ)).submatrix (tau e) (Equiv.refl X) := by
  ext u x
  cases u with
  | inl x₀ =>
    simp only [Matrix.fromRows_apply_inl, Matrix.submatrix_apply, tau_inl, Ft, Equiv.refl_apply,
      Matrix.one_apply]
    by_cases hx : x₀ = x
    · subst hx; simp
    · rw [if_neg hx]
      have : e x ≠ e x₀ := fun h => hx (e.injective h).symm
      by_cases h2 : (e x).2 = (e x₀).2
      · have h1 : (e x₀).1 ≠ (e x).1 := fun h1 => this (Prod.ext h1.symm h2)
        simp [h2, h1, Matrix.fromRows_apply_inl, Matrix.one_apply]
      · simp [h2]
  | inr p =>
    obtain ⟨k, z⟩ := p
    simp only [Matrix.fromRows_apply_inr, Matrix.submatrix_apply, tau_inr, Ft, GammaC,
      Equiv.refl_apply]
    by_cases hc : ctrl z = true
    · by_cases hz : (e x).2 = z
      · simp [hc, hz, Matrix.fromRows_apply_inr]
      · simp [hz]
    · simp [hc]

lemma fromRows_callOp (e : X ≃ H × Fin nz) (adj : Bool) (ctrl : Fin nz → Bool)
    (Γ : Matrix K H ℂ) (V : Matrix H H ℂ) :
    Matrix.fromRows (callOp e adj ctrl V) (GammaC e adj ctrl Γ V) =
      (Rt e ctrl (if adj then Vᴴ else V) (if adj then Γ * Vᴴ else Γ)).submatrix (tau e) (Equiv.refl X) := by
  ext u x
  cases u with
  | inl x₀ =>
    simp only [Matrix.fromRows_apply_inl, Matrix.submatrix_apply, tau_inl, Rt, Equiv.refl_apply,
      callOp, controlledCall]
    split_ifs <;> simp_all [Matrix.one_apply, Matrix.fromRows_apply_inl]
  | inr p =>
    obtain ⟨k, z⟩ := p
    simp only [Matrix.fromRows_apply_inr, Matrix.submatrix_apply, tau_inr, Rt, GammaC,
      Equiv.refl_apply]
    by_cases hc : ctrl z = true
    · by_cases hz : (e x).2 = z
      · simp [hc, hz, Matrix.fromRows_apply_inr]
      · simp [hz]
    · simp [hc]

lemma cc_eq (adj : Bool) (ctrl : Fin nz → Bool) (M : Matrix H H ℂ) :
    controlledCall adj ctrl M =
      Matrix.blockDiagonal (fun z => if ctrl z then (if adj then Mᴴ else M) else 1) := by
  ext p q
  simp only [controlledCall, Matrix.blockDiagonal_apply]
  split_ifs <;> simp_all

lemma cc_unitary (adj : Bool) (ctrl : Fin nz → Bool) (M : Matrix H H ℂ)
    (hM : M ∈ Matrix.unitaryGroup H ℂ) :
    controlledCall adj ctrl M ∈ Matrix.unitaryGroup (H × Fin nz) ℂ := by
  rw [cc_eq, Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul]
  have : (fun z => (if ctrl z then (if adj then Mᴴ else M) else (1 : Matrix H H ℂ))ᴴ *
      (if ctrl z then (if adj then Mᴴ else M) else 1)) = fun _ => (1 : Matrix H H ℂ) := by
    funext z
    have hMM : Mᴴ * M = 1 := by
      have := (Matrix.mem_unitaryGroup_iff').mp hM; rwa [Matrix.star_eq_conjTranspose] at this
    have hMM' : M * Mᴴ = 1 := by
      have := (Matrix.mem_unitaryGroup_iff).mp hM; rwa [Matrix.star_eq_conjTranspose] at this
    split_ifs
    · rw [Matrix.conjTranspose_conjTranspose, hMM']
    · exact hMM
    · rw [Matrix.conjTranspose_one, Matrix.one_mul]
  rw [this]
  exact Matrix.blockDiagonal_one

lemma fromBlocks_unitary {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m m ℂ) (D : Matrix n n ℂ) (hA : A ∈ Matrix.unitaryGroup m ℂ)
    (hD : D ∈ Matrix.unitaryGroup n ℂ) :
    Matrix.fromBlocks A 0 0 D ∈ Matrix.unitaryGroup (m ⊕ n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose,
    Matrix.fromBlocks_multiply]
  have hAA : Aᴴ * A = 1 := by
    have := (Matrix.mem_unitaryGroup_iff').mp hA; rwa [Matrix.star_eq_conjTranspose] at this
  have hDD : Dᴴ * D = 1 := by
    have := (Matrix.mem_unitaryGroup_iff').mp hD; rwa [Matrix.star_eq_conjTranspose] at this
  simp [hAA, hDD, Matrix.fromBlocks_one]

lemma Ph_unitary (ctrl : Fin nz → Bool) :
    Ph (K := K) ctrl ∈ Matrix.unitaryGroup (K × Fin nz) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Ph, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1
  funext p
  by_cases h : ctrl p.2 = true <;> simp [h]

lemma fromBlocks_mul_fromRows' {m n o : Type} [Fintype m] [Fintype n]
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (C : Matrix n m ℂ) (D : Matrix n n ℂ)
    (Xr : Matrix m o ℂ) (Yr : Matrix n o ℂ) :
    Matrix.fromBlocks A B C D * Matrix.fromRows Xr Yr = Matrix.fromRows (A * Xr + B * Yr) (C * Xr + D * Yr) := by
  ext i j
  cases i <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.add_apply]

lemma Ph_GammaC (e : X ≃ H × Fin nz) (adj : Bool) (ctrl : Fin nz → Bool) (Γ : Matrix K H ℂ)
    (V : Matrix H H ℂ) : Ph ctrl * GammaC e adj ctrl Γ V = GammaC e adj ctrl Γ V := by
  ext p x
  show ∑ q, Ph ctrl p q * GammaC e adj ctrl Γ V q x = GammaC e adj ctrl Γ V p x
  simp only [Ph, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [GammaC]
  split_ifs with h1 h2 <;> simp_all

lemma stage_trans (e : X ≃ H × Fin nz) (adj : Bool) (ctrl : Fin nz → Bool) (G₁ G₀ : Matrix X X ℂ)
    (hG₁ : G₁ ∈ Matrix.unitaryGroup X ℂ) (hG₀ : G₀ ∈ Matrix.unitaryGroup X ℂ)
    (S : Matrix (H ⊕ K) (H ⊕ K) ℂ) (V : Matrix H H ℂ) (Γ : Matrix K H ℂ)
    (hS : IsTransducer S V Γ) (hV : V ∈ Matrix.unitaryGroup H ℂ) :
    IsTransducer (Sstage e adj ctrl G₁ G₀ S) (G₁ * callOp e adj ctrl V * G₀)
      (GammaC e adj ctrl Γ V * G₀) := by
  have hSa : (if adj then Sᴴ else S) * Matrix.fromRows (1 : Matrix H H ℂ) (if adj then Γ * Vᴴ else Γ) =
      Matrix.fromRows (if adj then Vᴴ else V) (if adj then Γ * Vᴴ else Γ) := by
    cases adj
    · exact hS.2
    · exact (adj_transducer S V Γ hS hV).2
  refine ⟨?_, ?_⟩
  · unfold Sstage
    exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (fromBlocks_unitary _ _ hG₁ (Ph_unitary ctrl))
      (submatrix_unitary _ (cc_unitary adj ctrl S hS.1) _ _)) (fromBlocks_unitary _ _ hG₀ (one_mem _))
  · unfold Sstage
    have h1 : Matrix.fromBlocks G₀ 0 0 (1 : Matrix (K × Fin nz) (K × Fin nz) ℂ) *
        Matrix.fromRows (1 : Matrix X X ℂ) (GammaC e adj ctrl Γ V * G₀) =
        Matrix.fromRows (1 : Matrix X X ℂ) (GammaC e adj ctrl Γ V) * G₀ := by
      rw [fromBlocks_mul_fromRows', Matrix.fromRows_mul]
      simp
    have h2 : (controlledCall adj ctrl S).submatrix (tau e) (tau e) *
        Matrix.fromRows (1 : Matrix X X ℂ) (GammaC e adj ctrl Γ V) =
        Matrix.fromRows (callOp e adj ctrl V) (GammaC e adj ctrl Γ V) := by
      rw [fromRows_GammaC, Matrix.submatrix_mul_equiv, C_mul_Ft e adj ctrl S _ _ hSa, ← fromRows_callOp]
    rw [Matrix.mul_assoc, h1, ← Matrix.mul_assoc, Matrix.mul_assoc (Matrix.fromBlocks G₁ 0 0 (Ph ctrl)), h2,
      fromBlocks_mul_fromRows']
    have hPG := Ph_GammaC e adj ctrl Γ V
    simp only [Matrix.zero_mul, add_zero, zero_add]
    erw [hPG]
    rw [Matrix.fromRows_mul]

open scoped Matrix.Norms.L2Operator in
lemma opNorm_blockDiagonal_le {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (D : Fin nz → Matrix m n ℂ) (c : ℝ) (hc0 : 0 ≤ c) (hc : ∀ z, ‖D z‖ ≤ c) :
    ‖Matrix.blockDiagonal D‖ ≤ c := by
  apply opNorm_le_of _ _ hc0
  intro v
  have e1 : ∀ p : m × Fin nz, (Matrix.blockDiagonal D *ᵥ v) p = (D p.2 *ᵥ (fun h => v (h, p.2))) p.1 := by
    intro p
    simp only [Matrix.mulVec, dotProduct, Matrix.blockDiagonal_apply]
    rw [Fintype.sum_prod_type_right, Finset.sum_eq_single p.2]
    · simp
    · intro z _ hz; simp [Ne.symm hz]
    · simp
  apply vnorm_le_sq _ _ (mul_nonneg hc0 (vnorm_nonneg _))
  rw [vnorm_sq, Fintype.sum_prod_type_right]
  simp only [e1]
  have h2 : ∀ z, ∑ k, ‖(D z *ᵥ (fun h => v (h, z))) k‖ ^ 2 ≤ c ^ 2 * ∑ h, ‖v (h, z)‖ ^ 2 := by
    intro z
    have h3 := vnorm_le_of_opNorm (D z) (fun h => v (h, z))
    have h4 : vnorm (D z *ᵥ (fun h => v (h, z))) ≤ c * vnorm (fun h => v (h, z)) :=
      h3.trans (mul_le_mul_of_nonneg_right (hc z) (vnorm_nonneg _))
    have h5 := pow_le_pow_left₀ (vnorm_nonneg _) h4 2
    rw [vnorm_sq, mul_pow, vnorm_sq] at h5
    exact h5
  calc ∑ z, ∑ k, ‖(D z *ᵥ (fun h => v (h, z))) k‖ ^ 2 ≤ ∑ z, c ^ 2 * ∑ h, ‖v (h, z)‖ ^ 2 :=
        Finset.sum_le_sum (fun z _ => h2 z)
    _ = (c * vnorm v) ^ 2 := by
        rw [← Finset.mul_sum, mul_pow, vnorm_sq, Fintype.sum_prod_type_right]

lemma GammaC_eq (e : X ≃ H × Fin nz) (adj : Bool) (ctrl : Fin nz → Bool) (Γ : Matrix K H ℂ)
    (V : Matrix H H ℂ) :
    GammaC e adj ctrl Γ V = (Matrix.blockDiagonal (fun z => if ctrl z then
      (if adj then Γ * Vᴴ else Γ) else 0)).submatrix id e := by
  ext p x
  simp only [GammaC, Matrix.submatrix_apply, id, Matrix.blockDiagonal_apply]
  by_cases hz : p.2 = (e x).2
  · rw [if_pos hz]
    split_ifs <;> simp_all
  · rw [if_neg hz]
    have : ¬ (ctrl p.2 = true ∧ (e x).2 = p.2) := fun h => hz h.2.symm
    rw [if_neg this]

open scoped Matrix.Norms.L2Operator in
lemma norm_unitary_le {m : Type} [Fintype m] [DecidableEq m] (U : Matrix m m ℂ)
    (hU : U ∈ Matrix.unitaryGroup m ℂ) : ‖U‖ ≤ 1 := by
  apply opNorm_le_of _ _ zero_le_one
  intro v
  rw [vnorm_unitary U hU, one_mul]

open scoped Matrix.Norms.L2Operator in
lemma stage_w (e : X ≃ H × Fin nz) (adj : Bool) (ctrl : Fin nz → Bool) (G₀ : Matrix X X ℂ)
    (hG₀ : G₀ ∈ Matrix.unitaryGroup X ℂ) (Γ : Matrix K H ℂ) (V : Matrix H H ℂ)
    (hV : V ∈ Matrix.unitaryGroup H ℂ) :
    wComplexity (GammaC e adj ctrl Γ V * G₀) ≤ wComplexity Γ := by
  unfold wComplexity
  have hVh : ‖Vᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]; exact norm_unitary_le V hV
  have hΓa : ‖(if adj then Γ * Vᴴ else Γ)‖ ≤ ‖Γ‖ := by
    split_ifs
    · calc ‖Γ * Vᴴ‖ ≤ ‖Γ‖ * ‖Vᴴ‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ ‖Γ‖ * 1 := mul_le_mul_of_nonneg_left hVh (norm_nonneg _)
        _ = ‖Γ‖ := mul_one _
    · exact le_rfl
  have hbd : ‖Matrix.blockDiagonal (fun z => if ctrl z then (if adj then Γ * Vᴴ else Γ) else 0)‖ ≤ ‖Γ‖ := by
    apply opNorm_blockDiagonal_le _ _ (norm_nonneg _)
    intro z
    by_cases hc : ctrl z = true
    · rw [if_pos hc]; exact hΓa
    · rw [if_neg hc]; simp
  have hC : ‖GammaC e adj ctrl Γ V‖ ≤ ‖Γ‖ := by
    rw [GammaC_eq]
    have := opNorm_submatrix_le (Matrix.blockDiagonal (fun z => if ctrl z then
      (if adj then Γ * Vᴴ else Γ) else 0)) (Equiv.refl (K × Fin nz)) e
    exact this.trans hbd
  have hCG : ‖GammaC e adj ctrl Γ V * G₀‖ ≤ ‖Γ‖ :=
    calc ‖GammaC e adj ctrl Γ V * G₀‖ ≤ ‖GammaC e adj ctrl Γ V‖ * ‖G₀‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖Γ‖ * 1 := mul_le_mul hC (norm_unitary_le G₀ hG₀) (norm_nonneg _) (norm_nonneg _)
      _ = ‖Γ‖ := mul_one _
  exact pow_le_pow_left₀ (norm_nonneg _) hCG 2

lemma tBlock_stage (e : X ≃ H × Fin nz) (adj : Bool) (ctrl : Fin nz → Bool) (G₁ G₀ : Matrix X X ℂ)
    (S : Matrix (H ⊕ K) (H ⊕ K) ℂ) :
    tBlock (Sstage e adj ctrl G₁ G₀ S) =
      Ph ctrl * Matrix.blockDiagonal (fun z => if ctrl z then tBlock (if adj then Sᴴ else S) else 1) := by
  set C' := (controlledCall adj ctrl S).submatrix (tau e) (tau e) with hC'
  have h22 : C'.toBlocks₂₂ =
      Matrix.blockDiagonal (fun z => if ctrl z then tBlock (if adj then Sᴴ else S) else 1) := by
    ext ⟨k, z⟩ ⟨k', z'⟩
    simp only [Matrix.toBlocks₂₂, Matrix.of_apply, hC', Matrix.submatrix_apply, tau_inr,
      controlledCall, Matrix.blockDiagonal_apply]
    by_cases hz : z = z'
    · subst hz
      simp only [if_true]
      by_cases hc : ctrl z = true
      · simp only [hc, if_true]; rfl
      · simp only [hc, Bool.false_eq_true, if_false]
        show (1 : Matrix (H ⊕ K) (H ⊕ K) ℂ) (Sum.inr k) (Sum.inr k') = (1 : Matrix K K ℂ) k k'
        simp [Matrix.one_apply]
    · simp [hz]
  unfold Sstage
  rw [← hC', ← Matrix.fromBlocks_toBlocks C', Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [tBlock, Matrix.toBlocks_fromBlocks₂₂, Matrix.zero_mul, zero_add, Matrix.mul_zero,
    Matrix.mul_one]
  rw [h22]
  rfl

lemma Ph_eq (ctrl : Fin nz → Bool) :
    Ph (K := K) ctrl = Matrix.blockDiagonal (fun z => (if ctrl z then (1 : ℂ) else -1) • (1 : Matrix K K ℂ)) := by
  ext ⟨k, z⟩ ⟨k', z'⟩
  simp only [Ph, Matrix.diagonal_apply, Matrix.blockDiagonal_apply, Matrix.smul_apply, Matrix.one_apply,
    Prod.mk.injEq, smul_eq_mul]
  by_cases hz : z = z'
  · subst hz; by_cases hk : k = k' <;> simp [hk]
  · simp [hz]

lemma one_sub_tBlock_stage (e : X ≃ H × Fin nz) (adj : Bool) (ctrl : Fin nz → Bool) (G₁ G₀ : Matrix X X ℂ)
    (S : Matrix (H ⊕ K) (H ⊕ K) ℂ) :
    1 - tBlock (Sstage e adj ctrl G₁ G₀ S) =
      Matrix.blockDiagonal (fun z => if ctrl z then 1 - tBlock (if adj then Sᴴ else S)
        else (2 : ℂ) • (1 : Matrix K K ℂ)) := by
  rw [tBlock_stage, Ph_eq, ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_one, ← Matrix.blockDiagonal_sub]
  congr 1
  funext z
  by_cases hc : ctrl z = true
  · simp [hc]
  · simp [hc]
    ext i j
    simp [Matrix.one_apply]
    split_ifs <;> norm_num

open scoped Matrix.Norms.L2Operator in
lemma stage_K (e : X ≃ H × Fin nz) (adj : Bool) (ctrl : Fin nz → Bool) (G₁ G₀ : Matrix X X ℂ)
    (S : Matrix (H ⊕ K) (H ⊕ K) ℂ) (V : Matrix H H ℂ) (Γ : Matrix K H ℂ)
    (hS : IsTransducer S V Γ) (hT : IsUnit (1 - tBlock S)) :
    IsUnit (1 - tBlock (Sstage e adj ctrl G₁ G₀ S)) ∧
      resolventNorm (Sstage e adj ctrl G₁ G₀ S) ≤ resolventNorm S := by
  set Ta := tBlock (if adj then Sᴴ else S) with hTa_def
  have hTa : IsUnit (1 - Ta) := by
    cases adj
    · simpa [hTa_def] using hT
    · simp only [hTa_def, if_true]
      rw [tBlock_ct, ← Matrix.conjTranspose_one, ← Matrix.conjTranspose_sub, ← Matrix.star_eq_conjTranspose]
      exact hT.star
  have hKa : ‖(1 - Ta)⁻¹‖ = ‖(1 - tBlock S)⁻¹‖ := by
    cases adj
    · simp [hTa_def]
    · simp only [hTa_def, if_true]
      have e1 : (1 : Matrix K K ℂ) - (tBlock S)ᴴ = (1 - tBlock S)ᴴ := by
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
      rw [tBlock_ct, e1, ← Matrix.conjTranspose_nonsing_inv, Matrix.l2_opNorm_conjTranspose]
  set Ei := Matrix.blockDiagonal (fun z => if ctrl z then (1 - Ta)⁻¹ else ((1 / 2 : ℂ)) • (1 : Matrix K K ℂ))
    with hEi
  have hprod : (1 - tBlock (Sstage e adj ctrl G₁ G₀ S)) * Ei = 1 := by
    rw [one_sub_tBlock_stage, hEi, ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_one]
    congr 1
    funext z
    by_cases hc : ctrl z = true
    · simp only [hc, if_true, ← hTa_def]
      exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hTa)
    · simp only [hc, Bool.false_eq_true, if_false, smul_mul_smul, Matrix.one_mul]
      norm_num
  have hprod' : Ei * (1 - tBlock (Sstage e adj ctrl G₁ G₀ S)) = 1 := mul_eq_one_comm.mp hprod
  have hunit : IsUnit (1 - tBlock (Sstage e adj ctrl G₁ G₀ S)) := ⟨⟨_, Ei, hprod, hprod'⟩, rfl⟩
  refine ⟨hunit, ?_⟩
  unfold resolventNorm
  rw [Matrix.inv_eq_right_inv hprod, hEi]
  apply opNorm_blockDiagonal_le _ _ (norm_nonneg _)
  intro z
  by_cases hc : ctrl z = true
  · rw [if_pos hc, hKa]
  · rw [if_neg hc]
    rcases isEmpty_or_nonempty K with hK | hK
    · have : ((1 / 2 : ℂ)) • (1 : Matrix K K ℂ) = 0 := Subsingleton.elim _ _
      rw [this, norm_zero]; exact norm_nonneg _
    · have hw := ((lemma_2_7 S V Γ hS hT).2.2.2) hK
      have hw0 : 0 ≤ wComplexity Γ := by unfold wComplexity; positivity
      have hK2 : (1 / 2 : ℝ) ≤ resolventNorm S := by linarith
      unfold resolventNorm at hK2
      rw [norm_smul]
      have h1 : ‖(1 : Matrix K K ℂ)‖ ≤ 1 := norm_unitary_le 1 (one_mem _)
      have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [h2]
      nlinarith

end Stage

lemma bd'_submatrix {J : Type} [Fintype J] [DecidableEq J] (A B : J → Type) [∀ j, Fintype (A j)]
    [∀ j, DecidableEq (A j)] [∀ j, Fintype (B j)] [∀ j, DecidableEq (B j)]
    (M : ∀ j, Matrix (B j) (B j) ℂ) (f : ∀ j, A j ≃ B j) :
    Matrix.blockDiagonal' (fun j => (M j).submatrix (f j) (f j)) =
      (Matrix.blockDiagonal' M).submatrix (Equiv.sigmaCongrRight f) (Equiv.sigmaCongrRight f) := by
  ext ⟨j, u⟩ ⟨j', u'⟩
  simp only [Matrix.submatrix_apply, Equiv.sigmaCongrRight_apply]
  by_cases h : j = j'
  · subst h
    rw [Matrix.blockDiagonal'_apply_eq, Matrix.blockDiagonal'_apply_eq]
    rfl
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h, Matrix.blockDiagonal'_apply_ne _ _ _ h]

lemma foldl_aux {ι : Type} [Fintype ι] [DecidableEq ι] : ∀ (l : List (Matrix ι ι ℂ)) (A : Matrix ι ι ℂ),
    l.foldl (fun acc M => M * acc) A = l.foldl (fun acc M => M * acc) 1 * A := by
  intro l
  induction l with
  | nil => intro A; simp
  | cons a l ih =>
    intro A
    rw [List.foldl_cons, List.foldl_cons, ih, ih (a * 1), Matrix.mul_one, Matrix.mul_assoc]

lemma circuitProd_eq {ι : Type} [Fintype ι] [DecidableEq ι] (L' : ℕ) (G : Fin (L' + 1 + 1) → Matrix ι ι ℂ)
    (O : Fin (L' + 1) → Matrix ι ι ℂ) :
    circuitProd G O = orderedProd (fun j : Fin (L' + 1) =>
      G j.succ * O j * (if (j : ℕ) = 0 then G 0 else 1)) := by
  unfold circuitProd orderedProd
  rw [List.ofFn_succ, List.foldl_cons, List.ofFn_succ, List.foldl_cons]
  simp [Matrix.mul_one, Matrix.one_mul]

end C33

open C33 TransducerLCU in
open scoped Matrix.Norms.L2Operator in
theorem solution (L : ℕ) (hL : 1 ≤ L) {X : Type} [Fintype X] [DecidableEq X]
    (H K : Fin L → Type) [∀ j, Fintype (H j)] [∀ j, DecidableEq (H j)]
    [∀ j, Fintype (K j)] [∀ j, DecidableEq (K j)]
    (nz : Fin L → ℕ) (e : ∀ j, X ≃ H j × Fin (nz j)) (adj : Fin L → Bool)
    (ctrl : ∀ j, Fin (nz j) → Bool)
    (G : Fin (L + 1) → Matrix X X ℂ) (hG : ∀ k, G k ∈ Matrix.unitaryGroup X ℂ) :
    ∃ (n m : ℕ) (eS : X ⊕ Fin n ≃ (Σ j : Fin L, (H j ⊕ K j) × Fin (nz j)) ⊕ Fin m)
      (W₀ W₁ : Matrix (X ⊕ Fin n) (X ⊕ Fin n) ℂ),
      W₀ ∈ Matrix.unitaryGroup (X ⊕ Fin n) ℂ ∧ W₁ ∈ Matrix.unitaryGroup (X ⊕ Fin n) ℂ ∧
      ∀ (V : ∀ j, Matrix (H j) (H j) ℂ) (S : ∀ j, Matrix (H j ⊕ K j) (H j ⊕ K j) ℂ)
        (Γ : ∀ j, Matrix (K j) (H j) ℂ),
        (∀ j, IsTransducer (S j) (V j) (Γ j)) → (∀ j, IsUnit (1 - tBlock (S j))) →
        let Sc : Matrix (X ⊕ Fin n) (X ⊕ Fin n) ℂ :=
          W₁ * (Matrix.fromBlocks
            (Matrix.blockDiagonal' fun j => controlledCall (adj j) (ctrl j) (S j))
            0 0 (1 : Matrix (Fin m) (Fin m) ℂ)).submatrix eS eS * W₀
        IsUnit (1 - tBlock Sc) ∧
        ∃ Γc : Matrix (Fin n) X ℂ,
          IsTransducer Sc (circuitProd G fun j => callOp (e j) (adj j) (ctrl j) (V j)) Γc ∧
          wComplexity Γc ≤ (L - 1 : ℝ) + ∑ j, wComplexity (Γ j) ∧
          resolventNorm Sc ≤
            (⨆ j, resolventNorm (S j)) + (L - 1 : ℝ) * (1 + ⨆ j, wComplexity (Γ j)) := by
  obtain ⟨n, σ₀, σ₁, hprop⟩ := lemma_3_2 L hL (ι := X) (fun j => K j × Fin (nz j))
  set G₁' : Fin L → Matrix X X ℂ := fun j => G j.succ with hG₁'
  set G₀' : Fin L → Matrix X X ℂ := fun j => if (j : ℕ) = 0 then G 0 else 1 with hG₀'
  have hG₁u : ∀ j, G₁' j ∈ Matrix.unitaryGroup X ℂ := fun j => hG _
  have hG₀u : ∀ j, G₀' j ∈ Matrix.unitaryGroup X ℂ := by
    intro j; simp only [hG₀']; split_ifs
    · exact hG 0
    · exact one_mem _
  set tauS : (Σ j : Fin L, X ⊕ (K j × Fin (nz j))) ≃ (Σ j : Fin L, (H j ⊕ K j) × Fin (nz j)) :=
    Equiv.sigmaCongrRight (fun j => tau (K := K j) (e j)) with htauS
  set A := Matrix.blockDiagonal' (fun j => Matrix.fromBlocks (G₁' j) 0 0 (Ph (K := K j) (ctrl j))) with hA
  set B := Matrix.blockDiagonal' (fun j => Matrix.fromBlocks (G₀' j) 0 0
    (1 : Matrix (K j × Fin (nz j)) (K j × Fin (nz j)) ℂ)) with hB
  have hAu : A ∈ Matrix.unitaryGroup _ ℂ :=
    bd_unitary _ _ (fun j => fromBlocks_unitary _ _ (hG₁u j) (Ph_unitary _))
  have hBu : B ∈ Matrix.unitaryGroup _ ℂ :=
    bd_unitary _ _ (fun j => fromBlocks_unitary _ _ (hG₀u j) (one_mem _))
  set eS : X ⊕ Fin n ≃ (Σ j : Fin L, (H j ⊕ K j) × Fin (nz j)) ⊕ Fin 0 :=
    (σ₁.trans tauS).trans (Equiv.sumEmpty _ (Fin 0)).symm with heS
  refine ⟨n, 0, eS, B.submatrix σ₁ σ₀, A.submatrix σ₁ σ₁, submatrix_unitary _ hBu _ _,
    submatrix_unitary _ hAu _ _, fun V S Γ hS hT => ?_⟩
  intro Sc
  have hVu : ∀ j, V j ∈ Matrix.unitaryGroup (H j) ℂ := fun j => (lemma_2_7 (S j) (V j) (Γ j) (hS j) (hT j)).1.1
  set S' : ∀ j, Matrix (X ⊕ (K j × Fin (nz j))) (X ⊕ (K j × Fin (nz j))) ℂ :=
    fun j => Sstage (e j) (adj j) (ctrl j) (G₁' j) (G₀' j) (S j) with hS'
  have hSc : Sc = (Matrix.blockDiagonal' S').submatrix σ₁ σ₀ := by
    have h1 : Matrix.blockDiagonal' S' = A * (Matrix.blockDiagonal' (fun j => controlledCall (adj j) (ctrl j) (S j))).submatrix tauS tauS * B := by
      rw [hA, hB, htauS, ← bd'_submatrix, ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
      rfl
    have h2 : (Matrix.fromBlocks (Matrix.blockDiagonal' fun j => controlledCall (adj j) (ctrl j) (S j))
        0 0 (1 : Matrix (Fin 0) (Fin 0) ℂ)).submatrix eS eS =
        (Matrix.blockDiagonal' fun j => controlledCall (adj j) (ctrl j) (S j)).submatrix (σ₁.trans tauS) (σ₁.trans tauS) := by
      ext x y
      rfl
    show A.submatrix σ₁ σ₁ * (Matrix.fromBlocks (Matrix.blockDiagonal' fun j => controlledCall (adj j) (ctrl j) (S j))
        0 0 (1 : Matrix (Fin 0) (Fin 0) ℂ)).submatrix eS eS * B.submatrix σ₁ σ₀ = _
    rw [h2, h1, ← Matrix.submatrix_mul_equiv _ _ _ σ₁ _, ← Matrix.submatrix_mul_equiv _ _ _ σ₁ _,
      Matrix.submatrix_submatrix]
    rfl
  rw [hSc]
  have hS'tr : ∀ j, IsTransducer (S' j) (G₁' j * callOp (e j) (adj j) (ctrl j) (V j) * G₀' j)
      (GammaC (e j) (adj j) (ctrl j) (Γ j) (V j) * G₀' j) := fun j =>
    stage_trans (e j) (adj j) (ctrl j) (G₁' j) (G₀' j) (hG₁u j) (hG₀u j) (S j) (V j) (Γ j) (hS j) (hVu j)
  have hS'K : ∀ j, IsUnit (1 - tBlock (S' j)) ∧ resolventNorm (S' j) ≤ resolventNorm (S j) := fun j =>
    stage_K (e j) (adj j) (ctrl j) (G₁' j) (G₀' j) (S j) (V j) (Γ j) (hS j) (hT j)
  have hS'w : ∀ j, wComplexity (GammaC (e j) (adj j) (ctrl j) (Γ j) (V j) * G₀' j) ≤ wComplexity (Γ j) :=
    fun j => stage_w (e j) (adj j) (ctrl j) (G₀' j) (hG₀u j) (Γ j) (V j) (hVu j)
  obtain ⟨hU, Γc, hTr, hw, hK⟩ := hprop (fun j => G₁' j * callOp (e j) (adj j) (ctrl j) (V j) * G₀' j)
    S' (fun j => GammaC (e j) (adj j) (ctrl j) (Γ j) (V j) * G₀' j) hS'tr (fun j => (hS'K j).1)
  refine ⟨hU, Γc, ?_, ?_, ?_⟩
  · obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    rw [circuitProd_eq]
    exact hTr
  · calc wComplexity Γc ≤ (L - 1 : ℝ) + ∑ j, wComplexity (GammaC (e j) (adj j) (ctrl j) (Γ j) (V j) * G₀' j) := hw
      _ ≤ (L - 1 : ℝ) + ∑ j, wComplexity (Γ j) := by
          gcongr with j; exact hS'w j
  · have hb1 : (⨆ j, resolventNorm (S' j)) ≤ ⨆ j, resolventNorm (S j) :=
      ciSup_mono (Set.finite_range _).bddAbove (fun j => (hS'K j).2)
    have hb2 : (⨆ j, wComplexity (GammaC (e j) (adj j) (ctrl j) (Γ j) (V j) * G₀' j)) ≤
        ⨆ j, wComplexity (Γ j) :=
      ciSup_mono (Set.finite_range _).bddAbove hS'w
    have hL1 : (0 : ℝ) ≤ (L : ℝ) - 1 := by
      have : (1 : ℝ) ≤ L := by exact_mod_cast hL
      linarith
    calc resolventNorm ((Matrix.blockDiagonal' S').submatrix σ₁ σ₀)
        ≤ (⨆ j, resolventNorm (S' j)) + (L - 1 : ℝ) *
            (1 + ⨆ j, wComplexity (GammaC (e j) (adj j) (ctrl j) (Γ j) (V j) * G₀' j)) := hK
      _ ≤ (⨆ j, resolventNorm (S j)) + (L - 1 : ℝ) * (1 + ⨆ j, wComplexity (Γ j)) := by
          gcongr
