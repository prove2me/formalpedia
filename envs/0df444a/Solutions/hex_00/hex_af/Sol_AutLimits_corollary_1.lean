-- Prove2me | solution 1 for AutLimits.corollary_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:27:15.150973+00:00
-- url     : https://prove2.me/submissions/1b377f7d-1694-479f-81ba-139439b84c42

import Mathlib
import Definitions.hex_17.hex_2a.Def_AutLimits_Codes
import Theorems.hex_56.hex_dd.Thm_AutLimits_lemma_2
import Theorems.hex_8d.hex_ac.Thm_AutLimits_lemma_3

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Matrix Pointwise

namespace AC1

open AutLimits

/-! ### The standard symplectic form -/

section Symp

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma omega_apply (a b : ι ⊕ ι) : omegaMat ι a b = if a = Sum.swap b then 1 else 0 := by
  rcases a with i | i <;> rcases b with j | j <;>
    simp [omegaMat, Matrix.one_apply, eq_comm]

lemma symp_eq (v w : BVec ι) : symp v w = ∑ a, v a * w (Sum.swap a) := by
  unfold symp sympForm
  rw [Matrix.toBilin'_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single (Sum.swap a)]
  · rw [omega_apply, if_pos (Sum.swap_swap a).symm, mul_one]
  · intro b _ hb
    rw [omega_apply, if_neg (fun h => hb (by rw [h, Sum.swap_swap])), mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma symp_comm (v w : BVec ι) : symp v w = symp w v := by
  rw [symp_eq, symp_eq, ← (Equiv.sumComm ι ι).sum_comp]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Equiv.sumComm_apply, Sum.swap_swap]
  ring

lemma symp_add_left (u v w : BVec ι) : symp (u + v) w = symp u w + symp v w := by
  unfold symp; rw [LinearMap.map_add₂]

lemma symp_add_right (u v w : BVec ι) : symp u (v + w) = symp u v + symp u w := by
  unfold symp; rw [map_add]

lemma symp_sub_left (u v w : BVec ι) : symp (u - v) w = symp u w - symp v w := by
  unfold symp; rw [LinearMap.map_sub₂]

lemma symp_smul_left (c : ZMod 2) (u w : BVec ι) : symp (c • u) w = c * symp u w := by
  unfold symp; rw [LinearMap.map_smul₂, smul_eq_mul]

lemma symp_smul_right (c : ZMod 2) (u w : BVec ι) : symp u (c • w) = c * symp u w := by
  unfold symp; rw [map_smul, smul_eq_mul]

lemma symp_sum_left {α : Type} (s : Finset α) (f : α → BVec ι) (w : BVec ι) :
    symp (∑ a ∈ s, f a) w = ∑ a ∈ s, symp (f a) w := by
  unfold symp; rw [LinearMap.map_sum₂]

lemma symp_sum_right {α : Type} (s : Finset α) (f : α → BVec ι) (w : BVec ι) :
    symp w (∑ a ∈ s, f a) = ∑ a ∈ s, symp w (f a) := by
  unfold symp; rw [map_sum]

lemma mem_sympPerp (U : Submodule (ZMod 2) (BVec ι)) (v : BVec ι) :
    v ∈ sympPerp U ↔ ∀ u ∈ U, symp u v = 0 := by
  unfold sympPerp
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  rfl

lemma symp_single (v : BVec ι) (a : ι ⊕ ι) : symp v (Pi.single (Sum.swap a) 1) = v a := by
  rw [symp_eq, Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    rw [Pi.single_apply, if_neg, mul_zero]
    intro h; apply hb
    have := congrArg Sum.swap h
    simpa using this
  · intro h; exact absurd (Finset.mem_univ _) h

lemma symp_nondeg : (sympForm ι).Nondegenerate := by
  constructor
  · intro m hm
    ext a
    have := hm (Pi.single (Sum.swap a) 1)
    have h2 : symp m (Pi.single (Sum.swap a) 1) = m a := symp_single m a
    unfold symp at h2
    rw [h2] at this
    simpa using this
  · intro m hm
    ext a
    have := hm (Pi.single (Sum.swap a) 1)
    have h2 : symp m (Pi.single (Sum.swap a) 1) = m a := symp_single m a
    rw [symp_comm] at h2
    unfold symp at h2
    rw [h2] at this
    simpa using this

lemma symp_refl : (sympForm ι).IsRefl := by
  intro x y h
  have : symp x y = 0 := h
  rw [symp_comm] at this
  exact this

lemma omega_mul_left (A : BMat ι) (a b : ι ⊕ ι) : (omegaMat ι * A) a b = A (Sum.swap a) b := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.swap a)]
  · rw [omega_apply, if_pos (Sum.swap_swap a).symm, one_mul]
  · intro x _ hx
    rw [omega_apply, if_neg (fun h => hx (by rw [h, Sum.swap_swap])), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma omega_mul_right (A : BMat ι) (a b : ι ⊕ ι) : (A * omegaMat ι) a b = A a (Sum.swap b) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.swap b)]
  · rw [omega_apply, if_pos rfl, mul_one]
  · intro x _ hx
    rw [omega_apply, if_neg hx, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma omega_mul_self : omegaMat ι * omegaMat ι = 1 := by
  ext a b
  rw [omega_mul_left, omega_apply, Matrix.one_apply]
  congr 1
  apply propext
  constructor
  · intro h; have := congrArg Sum.swap h; simpa using this
  · intro h; rw [h]

end Symp

/-! ### Symplectic matrices -/

section SpFacts

variable {k : ℕ}

lemma J_eq : Matrix.J (Fin k) (ZMod 2) = omegaMat (Fin k) := by
  unfold Matrix.J omegaMat
  have : (-1 : Matrix (Fin k) (Fin k) (ZMod 2)) = 1 := by
    ext i j
    rw [Matrix.neg_apply, Matrix.one_apply]
    split_ifs <;> decide
  rw [this]

lemma sp_transpose (h : Sp (Fin k)) :
    (toBMat h)ᵀ * omegaMat (Fin k) * toBMat h = omegaMat (Fin k) := by
  have := SymplecticGroup.mem_iff'.mp h.2
  rwa [J_eq] at this

lemma sp_inv_mul (h : Sp (Fin k)) : toBMat h⁻¹ * toBMat h = 1 := by
  have h1 : ((h⁻¹ * h : Sp (Fin k)) : BMat (Fin k)) = toBMat h⁻¹ * toBMat h := rfl
  rw [← h1, inv_mul_cancel]; rfl

lemma sp_mul_inv (h : Sp (Fin k)) : toBMat h * toBMat h⁻¹ = 1 := by
  have h1 : ((h * h⁻¹ : Sp (Fin k)) : BMat (Fin k)) = toBMat h * toBMat h⁻¹ := rfl
  rw [← h1, mul_inv_cancel]; rfl

lemma hi_formula (h : Sp (Fin k)) (a e : Fin k ⊕ Fin k) :
    toBMat h⁻¹ a e = toBMat h (Sum.swap e) (Sum.swap a) := by
  have h1 : omegaMat (Fin k) * (toBMat h)ᵀ * omegaMat (Fin k) = toBMat h⁻¹ := by
    calc omegaMat (Fin k) * (toBMat h)ᵀ * omegaMat (Fin k)
        = omegaMat (Fin k) * ((toBMat h)ᵀ * omegaMat (Fin k) * toBMat h) * toBMat h⁻¹ := by
          rw [show omegaMat (Fin k) * ((toBMat h)ᵀ * omegaMat (Fin k) * toBMat h) * toBMat h⁻¹ =
              omegaMat (Fin k) * (toBMat h)ᵀ * omegaMat (Fin k) * (toBMat h * toBMat h⁻¹) by
              simp only [Matrix.mul_assoc], sp_mul_inv, Matrix.mul_one]
      _ = toBMat h⁻¹ := by rw [sp_transpose, omega_mul_self, Matrix.one_mul]
  rw [← h1, omega_mul_right, omega_mul_left, Matrix.transpose_apply]

end SpFacts

/-! ### Rotating a logical basis by a symplectic matrix -/

section Rot

variable {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ}

/-- The logical basis rotated by `h`: `vec' b = Σ_a h_{a b} vec a`. -/
def rot {C : StabilizerCode Q k} (L : LogicalBasis C) (h : Sp (Fin k)) : LogicalBasis C where
  vec := fun b => ∑ a, toBMat h a b • L.vec a
  mem_perp := fun b => Submodule.sum_mem _ (fun a _ => Submodule.smul_mem _ _ (L.mem_perp a))
  symp_vec := by
    intro b d
    rw [symp_sum_left]
    simp_rw [symp_smul_left, symp_sum_right, symp_smul_right, L.symp_vec]
    conv_rhs => rw [← sp_transpose h]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro y _; ring

lemma logicalMat_rot {C : StabilizerCode Q k} (L : LogicalBasis C) (h : Sp (Fin k))
    (M : BMat Q) : logicalMat (rot L h) M = toBMat h⁻¹ * logicalMat L M * toBMat h := by
  ext a b
  simp only [logicalMat, rot, Matrix.of_apply, Matrix.mul_apply]
  rw [Matrix.mulVec_sum]
  simp_rw [Matrix.mulVec_smul, symp_sum_left, symp_smul_left, symp_sum_right, symp_smul_right,
    hi_formula]
  simp only [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [← (Equiv.sumComm (Fin k) (Fin k)).sum_comp]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Equiv.sumComm_apply, Sum.swap_swap]
  ring

end Rot

/-! ### Codes and logical bases -/

section Code

variable {Q : Type} [Fintype Q] [DecidableEq Q]

lemma pair_indep {I : Type} [Fintype I] [DecidableEq I] (U : Submodule (ZMod 2) (BVec Q))
    (v w : I → BVec Q) (hvw : ∀ i j, symp (v i) (w j) = if i = j then 1 else 0)
    (hUw : ∀ u ∈ U, ∀ j, symp u (w j) = 0) :
    LinearIndependent (ZMod 2) v ∧ U ⊓ Submodule.span (ZMod 2) (Set.range v) = ⊥ := by
  have key : ∀ u ∈ U, ∀ g : I → ZMod 2, u = ∑ i, g i • v i → ∀ j, g j = 0 := by
    intro u hu g hg j
    have h1 := hUw u hu j
    rw [hg, symp_sum_left] at h1
    simp_rw [symp_smul_left, hvw] at h1
    simpa using h1
  constructor
  · rw [Fintype.linearIndependent_iff]
    intro g hg j
    exact key 0 U.zero_mem g hg.symm j
  · rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_inf] at hx
    obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hx.2
    rw [Submodule.mem_bot, ← hg]
    have := key x hx.1 g hg.symm
    simp [this]

lemma finrank_sup_span {I : Type} [Fintype I] (U : Submodule (ZMod 2) (BVec Q)) (v : I → BVec Q)
    (hli : LinearIndependent (ZMod 2) v)
    (hdis : U ⊓ Submodule.span (ZMod 2) (Set.range v) = ⊥) :
    Module.finrank (ZMod 2) ↥(U ⊔ Submodule.span (ZMod 2) (Set.range v)) =
      Module.finrank (ZMod 2) U + Fintype.card I := by
  have := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span (ZMod 2) (Set.range v))
  rw [hdis, finrank_bot, add_zero, finrank_span_eq_card hli] at this
  exact this

lemma perp_eq {k : ℕ} (C : StabilizerCode Q k) (L : LogicalBasis C) :
    C.space ⊔ Submodule.span (ZMod 2) (Set.range L.vec) = sympPerp C.space := by
  obtain ⟨hli, hdis⟩ := pair_indep C.space L.vec (fun j => L.vec (Sum.swap j))
    (by
      intro i j
      rw [L.symp_vec, omega_apply, Sum.swap_swap])
    (fun u hu j => (mem_sympPerp _ _).mp (L.mem_perp _) u hu)
  apply Submodule.eq_of_le_of_finrank_le
  · apply sup_le
    · intro c hc
      rw [mem_sympPerp]
      intro u hu
      exact C.isotropic u hu c hc
    · rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      exact L.mem_perp a
  · rw [finrank_sup_span _ _ hli hdis]
    unfold sympPerp
    rw [LinearMap.BilinForm.finrank_orthogonal symp_nondeg, Module.finrank_fintype_fun_eq_card,
      Fintype.card_sum, Fintype.card_sum, Fintype.card_fin]
    have := C.finrank_add
    omega

lemma mem_C_of {k : ℕ} (C : StabilizerCode Q k) (L : LogicalBasis C) (y : BVec Q)
    (hy : y ∈ sympPerp C.space) (hyL : ∀ a, symp y (L.vec a) = 0) : y ∈ C.space := by
  have hCC : sympPerp (sympPerp C.space) = C.space :=
    LinearMap.BilinForm.orthogonal_orthogonal symp_nondeg symp_refl C.space
  rw [← hCC, mem_sympPerp]
  intro v hv
  rw [← perp_eq C L, Submodule.mem_sup] at hv
  obtain ⟨c, hc, s, hs, rfl⟩ := hv
  rw [symp_add_left, (mem_sympPerp _ _).mp hy c hc, zero_add]
  obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hs
  rw [symp_sum_left]
  apply Finset.sum_eq_zero
  intro a _
  rw [symp_smul_left, symp_comm, hyL, mul_zero]

/-! ### Automorphism gates are symplectic -/

lemma permMat_mulVec (π : Equiv.Perm Q) (u : BVec Q) :
    permMat π *ᵥ u = fun p => u (Sum.map π.symm π.symm p) := by
  ext p
  simp only [permMat, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Finset.sum_eq_single (Sum.map π.symm π.symm p)]
  · rw [if_pos (by rcases p with i | i <;> simp), one_mul]
  · intro q _ hq
    rw [if_neg, zero_mul]
    intro h; apply hq; rw [h]; rcases q with i | i <;> simp
  · intro h; exact absurd (Finset.mem_univ _) h

lemma permMat_symp (π : Equiv.Perm Q) (u w : BVec Q) :
    symp (permMat π *ᵥ u) (permMat π *ᵥ w) = symp u w := by
  rw [permMat_mulVec, permMat_mulVec, symp_eq, symp_eq]
  rw [← (Equiv.sumCongr π π).sum_comp]
  apply Finset.sum_congr rfl
  intro a _
  rcases a with i | i <;> simp

lemma localMat_mulVec (V : Q → Matrix (Fin 2) (Fin 2) (ZMod 2)) (u : BVec Q) (p : Q ⊕ Q) :
    (localMat V *ᵥ u) p = V (qubitOf p) (bitType p) 0 * u (Sum.inl (qubitOf p)) +
      V (qubitOf p) (bitType p) 1 * u (Sum.inr (qubitOf p)) := by
  simp only [localMat, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type]
  rw [Finset.sum_eq_single (qubitOf p), Finset.sum_eq_single (qubitOf p)]
  · simp [qubitOf, bitType]
  · intro j _ hj; rw [if_neg (by simp [qubitOf]; exact fun h => hj h.symm), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro j _ hj; rw [if_neg (by simp [qubitOf]; exact fun h => hj h.symm), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma qubit_identity : ∀ a b c d x z x' z' : ZMod 2, a * d - c * b = 1 →
    (a * x + c * z) * (b * x' + d * z') + (b * x + d * z) * (a * x' + c * z') =
      x * z' + z * x' := by decide

lemma localMat_symp (V : Q → GL (Fin 2) (ZMod 2)) (u w : BVec Q) :
    symp (localMat (fun i => (V i : Matrix (Fin 2) (Fin 2) (ZMod 2))) *ᵥ u)
      (localMat (fun i => (V i : Matrix (Fin 2) (Fin 2) (ZMod 2))) *ᵥ w) = symp u w := by
  rw [symp_eq, symp_eq, Fintype.sum_sum_type, Fintype.sum_sum_type, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [localMat_mulVec, Sum.swap_inl, Sum.swap_inr, qubitOf, bitType, Sum.elim_inl,
    Sum.elim_inr, id]
  have hdet : (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)).det = 1 := by
    have hu : IsUnit (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (Units.isUnit (V i))
    have : ∀ x : ZMod 2, IsUnit x → x = 1 := by decide
    exact this _ hu
  rw [Matrix.det_fin_two] at hdet
  exact qubit_identity _ _ _ _ _ _ _ _ hdet

lemma autMat_symp (π : Equiv.Perm Q) (V : Q → GL (Fin 2) (ZMod 2)) (u w : BVec Q) :
    symp (autMat π V *ᵥ u) (autMat π V *ᵥ w) = symp u w := by
  unfold autMat
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, permMat_symp, localMat_symp]

lemma perp_closed {k : ℕ} (C : StabilizerCode Q k) (M : BMat Q)
    (hsym : ∀ u w, symp (M *ᵥ u) (M *ᵥ w) = symp u w) (hP : Preserves C M)
    (v : BVec Q) (hv : v ∈ sympPerp C.space) : M *ᵥ v ∈ sympPerp C.space := by
  rw [mem_sympPerp] at hv ⊢
  intro c hc
  have hc' : c ∈ C.space.map (Matrix.toLin' M) := by rw [hP]; exact hc
  obtain ⟨c', hc'', rfl⟩ := Submodule.mem_map.mp hc'
  rw [Matrix.toLin'_apply, hsym]
  exact hv c' hc''

lemma action_mod {k : ℕ} (C : StabilizerCode Q k) (L : LogicalBasis C) (M : BMat Q)
    (hsym : ∀ u w, symp (M *ᵥ u) (M *ᵥ w) = symp u w) (hP : Preserves C M)
    (b : Fin k ⊕ Fin k) :
    M *ᵥ L.vec b - ∑ p, logicalMat L M p b • L.vec p ∈ C.space := by
  apply mem_C_of C L
  · apply Submodule.sub_mem
    · exact perp_closed C M hsym hP _ (L.mem_perp b)
    · exact Submodule.sum_mem _ (fun p _ => Submodule.smul_mem _ _ (L.mem_perp p))
  · intro r
    rw [symp_sub_left, symp_sum_left]
    simp_rw [symp_smul_left, L.symp_vec, omega_apply]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp [logicalMat, Sum.swap_swap]

end Code


/-! ### Logical matrices are symplectic; change of logical basis -/

section Logic

variable {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ}

lemma gram_of_mod (C : StabilizerCode Q k) (L : LogicalBasis C) (v : Fin k ⊕ Fin k → BVec Q)
    (K : BMat (Fin k)) (hv : ∀ b, v b ∈ sympPerp C.space)
    (hmod : ∀ b, v b - ∑ a, K a b • L.vec a ∈ C.space)
    (hg : ∀ b d, symp (v b) (v d) = omegaMat (Fin k) b d) :
    Kᵀ * omegaMat (Fin k) * K = omegaMat (Fin k) := by
  ext b d
  have h1 := hg b d
  have hS : ∀ b, ∑ a, K a b • L.vec a ∈ sympPerp C.space :=
    fun b => Submodule.sum_mem _ (fun a _ => Submodule.smul_mem _ _ (L.mem_perp a))
  have eb : v b = (v b - ∑ a, K a b • L.vec a) + ∑ a, K a b • L.vec a := by abel
  have ed : v d = (v d - ∑ a, K a d • L.vec a) + ∑ a, K a d • L.vec a := by abel
  rw [eb, ed, symp_add_left, symp_add_right, symp_add_right] at h1
  have z1 := C.isotropic _ (hmod b) _ (hmod d)
  have z2 := (mem_sympPerp _ _).mp (hS d) _ (hmod b)
  have z3 : symp (∑ a, K a b • L.vec a) (v d - ∑ a, K a d • L.vec a) = 0 := by
    rw [symp_comm]; exact (mem_sympPerp _ _).mp (hS b) _ (hmod d)
  simp only [z1, z2, z3, zero_add] at h1
  rw [← h1, symp_sum_left]
  simp_rw [symp_smul_left, symp_sum_right, symp_smul_right, L.symp_vec]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro y _; ring

lemma logicalMat_sp (C : StabilizerCode Q k) (L : LogicalBasis C) (M : BMat Q)
    (hsym : ∀ u w, symp (M *ᵥ u) (M *ᵥ w) = symp u w) (hP : Preserves C M) :
    logicalMat L M ∈ Matrix.symplecticGroup (Fin k) (ZMod 2) := by
  rw [SymplecticGroup.mem_iff', J_eq]
  exact gram_of_mod C L (fun b => M *ᵥ L.vec b) _ (fun b => perp_closed C M hsym hP _ (L.mem_perp b))
    (fun b => action_mod C L M hsym hP b) (fun b d => by rw [hsym, L.symp_vec])

/-- The coordinate matrix of a logical basis `L'` in the logical basis `L`. -/
def coordMat {C : StabilizerCode Q k} (L L' : LogicalBasis C) : BMat (Fin k) :=
  Matrix.of fun a b => symp (L'.vec b) (L.vec (Sum.swap a))

lemma coord_mod (C : StabilizerCode Q k) (L L' : LogicalBasis C) (b : Fin k ⊕ Fin k) :
    L'.vec b - ∑ a, coordMat L L' a b • L.vec a ∈ C.space := by
  apply mem_C_of C L
  · exact Submodule.sub_mem _ (L'.mem_perp b)
      (Submodule.sum_mem _ (fun a _ => Submodule.smul_mem _ _ (L.mem_perp a)))
  · intro r
    rw [symp_sub_left, symp_sum_left]
    simp_rw [symp_smul_left, L.symp_vec, omega_apply]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp [coordMat, Sum.swap_swap]

lemma coord_sp (C : StabilizerCode Q k) (L L' : LogicalBasis C) :
    coordMat L L' ∈ Matrix.symplecticGroup (Fin k) (ZMod 2) := by
  rw [SymplecticGroup.mem_iff', J_eq]
  exact gram_of_mod C L L'.vec _ L'.mem_perp (coord_mod C L L') L'.symp_vec

lemma logicalMat_change (C : StabilizerCode Q k) (L L' : LogicalBasis C) (M : BMat Q)
    (hsym : ∀ u w, symp (M *ᵥ u) (M *ᵥ w) = symp u w) (hP : Preserves C M) :
    logicalMat L' M = toBMat (⟨coordMat L L', coord_sp C L L'⟩ : Sp (Fin k))⁻¹ * logicalMat L M *
      coordMat L L' := by
  rw [← logicalMat_rot L ⟨coordMat L L', coord_sp C L L'⟩ M]
  ext a b
  simp only [logicalMat, Matrix.of_apply]
  set h : Sp (Fin k) := ⟨coordMat L L', coord_sp C L L'⟩
  have hrot : ∀ c, (rot L h).vec c = ∑ a, coordMat L L' a c • L.vec a := fun c => rfl
  have hy : ∀ c, L'.vec c = (rot L h).vec c + (L'.vec c - (rot L h).vec c) := fun c => by abel
  have hyC : ∀ c, L'.vec c - (rot L h).vec c ∈ C.space := fun c => by
    rw [hrot]; exact coord_mod C L L' c
  have hMC : ∀ y ∈ C.space, M *ᵥ y ∈ C.space := by
    intro y hyy
    have : M *ᵥ y ∈ C.space.map (Matrix.toLin' M) := ⟨y, hyy, rfl⟩
    rwa [hP] at this
  rw [hy b, hy (Sum.swap a), Matrix.mulVec_add, symp_add_left, symp_add_right, symp_add_right]
  have z1 : symp (M *ᵥ (rot L h).vec b) (L'.vec (Sum.swap a) - (rot L h).vec (Sum.swap a)) = 0 := by
    rw [symp_comm]
    exact (mem_sympPerp _ _).mp (perp_closed C M hsym hP _ ((rot L h).mem_perp b)) _ (hyC _)
  have z2 : symp (M *ᵥ (L'.vec b - (rot L h).vec b)) ((rot L h).vec (Sum.swap a)) = 0 :=
    (mem_sympPerp _ _).mp ((rot L h).mem_perp _) _ (hMC _ (hyC b))
  have z3 : symp (M *ᵥ (L'.vec b - (rot L h).vec b))
      (L'.vec (Sum.swap a) - (rot L h).vec (Sum.swap a)) = 0 :=
    C.isotropic _ (hMC _ (hyC b)) _ (hyC _)
  rw [z1, z2, z3, add_zero, add_zero, add_zero]

end Logic

section Mats2

variable {Q : Type} [Fintype Q] [DecidableEq Q]

lemma mat_ext (A B : BMat Q) (h : ∀ u : BVec Q, A *ᵥ u = B *ᵥ u) : A = B := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro u
  simp only [Matrix.toLin'_apply]
  exact h u

lemma permMat_one : permMat (1 : Equiv.Perm Q) = 1 := by
  ext p q
  simp only [permMat, Matrix.of_apply, Matrix.one_apply, Equiv.Perm.coe_one, Sum.map_id_id, id]

lemma permMat_mul (σ τ : Equiv.Perm Q) : permMat σ * permMat τ = permMat (σ * τ) := by
  apply mat_ext
  intro u
  rw [← Matrix.mulVec_mulVec, permMat_mulVec, permMat_mulVec, permMat_mulVec]
  funext p
  rcases p with i | i <;> simp [Equiv.Perm.mul_def]

lemma localMat_mul (A B : Q → Matrix (Fin 2) (Fin 2) (ZMod 2)) :
    localMat A * localMat B = localMat (fun i => A i * B i) := by
  apply mat_ext
  intro u
  rw [← Matrix.mulVec_mulVec]
  funext p
  rw [localMat_mulVec, localMat_mulVec, localMat_mulVec, localMat_mulVec]
  rcases p with i | i <;>
    simp only [qubitOf, bitType, Sum.elim_inl, Sum.elim_inr, id, Matrix.mul_apply,
      Fin.sum_univ_two] <;> ring

lemma localMat_one : localMat (fun _ : Q => (1 : Matrix (Fin 2) (Fin 2) (ZMod 2))) = 1 := by
  apply mat_ext
  intro u
  rw [Matrix.one_mulVec]
  funext p
  rw [localMat_mulVec]
  rcases p with i | i
  · show (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0 * u (Sum.inl i) +
      (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 1 * u (Sum.inr i) = u (Sum.inl i)
    simp
  · show (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 0 * u (Sum.inl i) +
      (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 1 * u (Sum.inr i) = u (Sum.inr i)
    simp

lemma localMat_perm_comm (W : Matrix (Fin 2) (Fin 2) (ZMod 2)) (τ : Equiv.Perm Q) :
    localMat (fun _ => W) * permMat τ = permMat τ * localMat (fun _ => W) := by
  apply mat_ext
  intro u
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  funext p
  rw [localMat_mulVec, permMat_mulVec, permMat_mulVec]
  beta_reduce
  rw [localMat_mulVec]
  rcases p with i | i <;> rfl

lemma cH_sq : cH * cH = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [cH, Matrix.mul_apply, Fin.sum_univ_two]

lemma gl_det (W : GL (Fin 2) (ZMod 2)) :
    (W : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0 * (W : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 1 -
      (W : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 1 * (W : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 0 = 1 := by
  have h := congrArg Matrix.det (Units.mul_inv W)
  rw [Matrix.det_mul, Matrix.det_one] at h
  have hne : (W : Matrix (Fin 2) (Fin 2) (ZMod 2)).det ≠ 0 := left_ne_zero_of_mul_eq_one h
  rw [Matrix.det_fin_two] at hne
  have key : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  exact key _ hne

end Mats2

/-! ### Preservation lemmas -/

section Pres

variable {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ}

lemma pres_apply (C : StabilizerCode Q k) (M : BMat Q) (hP : Preserves C M) (v : BVec Q)
    (hv : v ∈ C.space) : M *ᵥ v ∈ C.space := by
  have : M *ᵥ v ∈ C.space.map (Matrix.toLin' M) := ⟨v, hv, rfl⟩
  rwa [hP] at this

lemma pres_of_linv (C : StabilizerCode Q k) (M M' : BMat Q) (h : M' * M = 1)
    (hin : ∀ v ∈ C.space, M *ᵥ v ∈ C.space) : Preserves C M := by
  have hinj : Function.Injective (Matrix.toLin' M) := by
    intro u w huw
    simp only [Matrix.toLin'_apply] at huw
    have := congrArg (fun x => M' *ᵥ x) huw
    simpa [Matrix.mulVec_mulVec, h] using this
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨v, hv, rfl⟩
    exact hin v hv
  · exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj C.space)).symm

lemma pres_inv (C : StabilizerCode Q k) (M M' : BMat Q) (hP : Preserves C M) (h1 : M' * M = 1)
    (h2 : M * M' = 1) : Preserves C M' := by
  apply pres_of_linv C M' M h2
  intro w hw
  rw [← hP] at hw
  obtain ⟨v, hv, rfl⟩ := hw
  simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
  exact hv

lemma pres_mul (C : StabilizerCode Q k) (A B : BMat Q) (hA : Preserves C A) (hB : Preserves C B) :
    Preserves C (A * B) := by
  unfold Preserves at *
  rw [Matrix.toLin'_mul, Submodule.map_comp, hB, hA]

end Pres

/-! ### CSS codes -/

section CSS

variable {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ}

/-- `(x | 0)`. -/
def embX (x : Q → ZMod 2) : BVec Q := Sum.elim x 0
/-- `(0 | z)`. -/
def embZ (z : Q → ZMod 2) : BVec Q := Sum.elim 0 z

lemma embX_mem (C : CSSCode Q k) (x : Q → ZMod 2) (hx : x ∈ C.cx) : embX x ∈ C.space := by
  rw [C.space_eq]
  refine ⟨hx, ?_⟩
  have : zPart (embX x) = 0 := by funext i; rfl
  rw [this]; exact Submodule.zero_mem _

lemma embZ_mem (C : CSSCode Q k) (z : Q → ZMod 2) (hz : z ∈ C.cz) : embZ z ∈ C.space := by
  rw [C.space_eq]
  refine ⟨?_, hz⟩
  have : xPart (embZ z) = 0 := by funext i; rfl
  rw [this]; exact Submodule.zero_mem _

lemma pl_apply (π : Equiv.Perm Q) (W : Q → Matrix (Fin 2) (Fin 2) (ZMod 2)) (v : BVec Q)
    (p : Q ⊕ Q) : ((permMat π * localMat W) *ᵥ v) p =
      W (π.symm (qubitOf p)) (bitType p) 0 * v (Sum.inl (π.symm (qubitOf p))) +
      W (π.symm (qubitOf p)) (bitType p) 1 * v (Sum.inr (π.symm (qubitOf p))) := by
  rw [← Matrix.mulVec_mulVec, permMat_mulVec]
  beta_reduce
  rw [localMat_mulVec]
  rcases p with i | i <;> rfl

lemma permVec_apply (π : Equiv.Perm Q) (x : Q → ZMod 2) (i : Q) :
    permVec π x i = x (π.symm i) := rfl

lemma pres_diag (W : GL (Fin 2) (ZMod 2)) (hW : IsPreserving1 W) :
    (W : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0 = 1 ∧ (W : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 1 = 1 := by
  have h := gl_det W
  unfold IsPreserving1 at hW
  rw [mul_comm ((W : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 1), hW, sub_zero] at h
  have key : ∀ a d : ZMod 2, a * d = 1 → a = 1 ∧ d = 1 := by decide
  exact key _ _ h

lemma exch_diag (W : GL (Fin 2) (ZMod 2)) (hW : IsExchange1 W) :
    (W : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0 * (W : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 1 = 0 := by
  have h := gl_det W
  rw [hW.1, hW.2] at h
  have key : ∀ x : ZMod 2, x - 1 * 1 = 1 → x = 0 := by decide
  exact key _ h

lemma not_exch_iff (W : GL (Fin 2) (ZMod 2)) : ¬ IsExchange1 W ↔ IsPreserving1 W := by
  unfold IsExchange1 IsPreserving1
  have key : ∀ b c : ZMod 2, ¬(b = 1 ∧ c = 1) ↔ b * c = 0 := by decide
  exact key _ _

lemma perm_pres (C : CSSCode Q k) (π : Equiv.Perm Q) (hx : ∀ x ∈ C.cx, permVec π x ∈ C.cx)
    (hz : ∀ z ∈ C.cz, permVec π z ∈ C.cz) : Preserves C.toStabilizerCode (permMat π) := by
  apply pres_of_linv _ _ (permMat π⁻¹) (by rw [permMat_mul, inv_mul_cancel, permMat_one])
  intro v hv
  rw [C.space_eq] at hv ⊢
  have e1 : xPart (permMat π *ᵥ v) = permVec π (xPart v) := by
    funext i; rw [permMat_mulVec]; rfl
  have e2 : zPart (permMat π *ᵥ v) = permVec π (zPart v) := by
    funext i; rw [permMat_mulVec]; rfl
  rw [e1, e2]
  exact ⟨hx _ hv.1, hz _ hv.2⟩

lemma perm_both (C : CSSCode Q k) (π : Equiv.Perm Q) (V : Q → GL (Fin 2) (ZMod 2))
    (hU : Preserves C.toStabilizerCode (autMat π V)) (hx : ∀ x ∈ C.cx, permVec π x ∈ C.cx)
    (hz : ∀ z ∈ C.cz, permVec π z ∈ C.cz) :
    Preserves C.toStabilizerCode (permMat π) ∧ Preserves C.toStabilizerCode (autMat 1 V) := by
  have hp := perm_pres C π hx hz
  have hpi := pres_inv _ _ (permMat π⁻¹) hp (by rw [permMat_mul, inv_mul_cancel, permMat_one])
    (by rw [permMat_mul, mul_inv_cancel, permMat_one])
  refine ⟨hp, ?_⟩
  have : autMat 1 V = permMat π⁻¹ * autMat π V := by
    unfold autMat; rw [← Matrix.mul_assoc, permMat_mul, inv_mul_cancel]
  rw [this]
  exact pres_mul _ _ _ hpi hU

lemma psd_of (C : CSSCode Q k) (π : Equiv.Perm Q) (hxz : ∀ x ∈ C.cx, permVec π x ∈ C.cz)
    (hzx : ∀ z ∈ C.cz, permVec π z ∈ C.cx) :
    C.cx.map (permVec π) = C.cz ∧ C.cz.map (permVec π) = C.cx := by
  have hinj : Function.Injective (permVec π) := by
    intro x y h
    funext i
    have := congrFun h (π i)
    simpa [permVec_apply] using this
  have f1 := LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj C.cx)
  have f2 := LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj C.cz)
  have le1 : C.cx.map (permVec π) ≤ C.cz := by rintro _ ⟨x, hx, rfl⟩; exact hxz x hx
  have le2 : C.cz.map (permVec π) ≤ C.cx := by rintro _ ⟨z, hz, rfl⟩; exact hzx z hz
  have r1 := Submodule.finrank_mono le1
  have r2 := Submodule.finrank_mono le2
  exact ⟨Submodule.eq_of_le_of_finrank_eq le1 (by omega),
    Submodule.eq_of_le_of_finrank_eq le2 (by omega)⟩

lemma sd_linv (π : Equiv.Perm Q) :
    (localMat (fun _ => cH) * permMat π⁻¹) * selfDualMat π = 1 := by
  unfold selfDualMat
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (permMat π⁻¹), permMat_mul, inv_mul_cancel, permMat_one,
    Matrix.one_mul, localMat_mul]
  simp only [cH_sq]
  exact localMat_one

lemma sd_rinv (π : Equiv.Perm Q) :
    selfDualMat π * (localMat (fun _ => cH) * permMat π⁻¹) = 1 := by
  unfold selfDualMat
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (localMat _), localMat_mul]
  simp only [cH_sq]
  rw [localMat_one, Matrix.one_mul, permMat_mul, mul_inv_cancel, permMat_one]

lemma sd_pres (C : CSSCode Q k) (π : Equiv.Perm Q) (hxz : ∀ x ∈ C.cx, permVec π x ∈ C.cz)
    (hzx : ∀ z ∈ C.cz, permVec π z ∈ C.cx) : Preserves C.toStabilizerCode (selfDualMat π) := by
  apply pres_of_linv _ _ _ (sd_linv π)
  intro v hv
  rw [C.space_eq] at hv ⊢
  have e1 : xPart (selfDualMat π *ᵥ v) = permVec π (zPart v) := by
    funext i
    unfold selfDualMat
    rw [xPart, pl_apply]
    simp [cH, qubitOf, bitType, permVec_apply, zPart]
  have e2 : zPart (selfDualMat π *ᵥ v) = permVec π (xPart v) := by
    funext i
    unfold selfDualMat
    rw [zPart, pl_apply]
    simp [cH, qubitOf, bitType, permVec_apply, xPart]
  rw [e1, e2]
  exact ⟨hzx _ hv.2, hxz _ hv.1⟩

end CSS


/-! ### Corollary 1 machinery -/

section Cor1

variable {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ}

lemma logicalMat_mul (C : StabilizerCode Q k) (L : LogicalBasis C) (M N : BMat Q)
    (hM : ∀ u w, symp (M *ᵥ u) (M *ᵥ w) = symp u w) (hMP : Preserves C M)
    (hN : ∀ u w, symp (N *ᵥ u) (N *ᵥ w) = symp u w) (hNP : Preserves C N) :
    logicalMat L (M * N) = logicalMat L M * logicalMat L N := by
  ext a b
  have hb := action_mod C L N hN hNP b
  have e : N *ᵥ L.vec b = (N *ᵥ L.vec b - ∑ c, logicalMat L N c b • L.vec c) +
      ∑ c, logicalMat L N c b • L.vec c := by abel
  have z : symp (M *ᵥ (N *ᵥ L.vec b - ∑ c, logicalMat L N c b • L.vec c)) (L.vec (Sum.swap a)) = 0 :=
    (mem_sympPerp _ _).mp (L.mem_perp _) _ (pres_apply C M hMP _ hb)
  simp only [logicalMat, Matrix.of_apply, Matrix.mul_apply]
  rw [← Matrix.mulVec_mulVec, e, Matrix.mulVec_add, symp_add_left]
  rw [show symp (M *ᵥ (N *ᵥ L.vec b - ∑ c, logicalMat L N c b • L.vec c)) (L.vec (Sum.swap a)) = 0
    from z, zero_add, Matrix.mulVec_sum, symp_sum_left]
  apply Finset.sum_congr rfl
  intro c _
  rw [Matrix.mulVec_smul, symp_smul_left]
  simp only [logicalMat, Matrix.of_apply]
  ring

lemma logicalMat_one (C : StabilizerCode Q k) (L : LogicalBasis C) : logicalMat L 1 = 1 := by
  ext a b
  simp only [logicalMat, Matrix.of_apply, Matrix.one_mulVec, L.symp_vec, omega_apply,
    Matrix.one_apply, Sum.swap_swap]
  by_cases h : a = b
  · subst h; simp
  · rw [if_neg (Ne.symm h), if_neg h]

lemma omega_blocks : omegaMat (Fin k) = Matrix.fromBlocks 0 1 1 0 := by
  ext a b
  rw [omega_apply]
  rcases a with i | i <;> rcases b with j | j <;> simp [Matrix.one_apply]

lemma sp_eqs (X : BMat (Fin k)) (hX : X ∈ Matrix.symplecticGroup (Fin k) (ZMod 2))
    (A B Cm D : Matrix (Fin k) (Fin k) (ZMod 2)) (hXe : X = Matrix.fromBlocks A B Cm D) :
    Cmᵀ * A + Aᵀ * Cm = 0 ∧ Cmᵀ * B + Aᵀ * D = 1 ∧ Dᵀ * A + Bᵀ * Cm = 1 ∧ Dᵀ * B + Bᵀ * D = 0 := by
  rw [SymplecticGroup.mem_iff', J_eq, omega_blocks, hXe, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at hX
  simp only [Matrix.mul_zero, Matrix.mul_one, zero_add, add_zero] at hX
  obtain ⟨h1, h2, h3, h4⟩ := Matrix.fromBlocks_inj.mp hX
  exact ⟨h1, h2, h3, h4⟩

lemma add_zero_eq (X Y : Matrix (Fin k) (Fin k) (ZMod 2)) (h : X + Y = 0) : X = Y := by
  ext i j
  have := congrFun (congrFun h i) j
  simp only [Matrix.add_apply, Matrix.zero_apply] at this
  have key : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
  exact key _ _ this

lemma add_one_eq (X : Matrix (Fin k) (Fin k) (ZMod 2)) (h : X + 1 = 1) : X = 0 := by
  have := congrArg (fun Y => Y - 1) h
  simpa using this

lemma one_add_eq (X : Matrix (Fin k) (Fin k) (ZMod 2)) (h : 1 + X = 1) : X = 0 := by
  have := congrArg (fun Y => Y - 1) h
  simpa using this

/-- The four block entries of the logical matrix of `U_π ⊗ Wᵢ` in a CSS basis. -/
lemma css_entries (C : StabilizerCode Q k) (L : LogicalBasis C) (hL : IsCSSBasis L)
    (π : Equiv.Perm Q) (W : Q → Matrix (Fin 2) (Fin 2) (ZMod 2)) (i j : Fin k) :
    logicalMat L (permMat π * localMat W) (Sum.inl i) (Sum.inl j) =
      ∑ q, W (π.symm q) 0 0 * L.vec (Sum.inl j) (Sum.inl (π.symm q)) * L.vec (Sum.inr i) (Sum.inr q) ∧
    logicalMat L (permMat π * localMat W) (Sum.inl i) (Sum.inr j) =
      ∑ q, W (π.symm q) 0 1 * L.vec (Sum.inr j) (Sum.inr (π.symm q)) * L.vec (Sum.inr i) (Sum.inr q) ∧
    logicalMat L (permMat π * localMat W) (Sum.inr i) (Sum.inl j) =
      ∑ q, W (π.symm q) 1 0 * L.vec (Sum.inl j) (Sum.inl (π.symm q)) * L.vec (Sum.inl i) (Sum.inl q) ∧
    logicalMat L (permMat π * localMat W) (Sum.inr i) (Sum.inr j) =
      ∑ q, W (π.symm q) 1 1 * L.vec (Sum.inr j) (Sum.inr (π.symm q)) * L.vec (Sum.inl i) (Sum.inl q) := by
  have hxz : ∀ j q, L.vec (Sum.inl j) (Sum.inr q) = 0 := fun j q => congrFun (hL j).1 q
  have hzx : ∀ j q, L.vec (Sum.inr j) (Sum.inl q) = 0 := fun j q => congrFun (hL j).2 q
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [logicalMat, Matrix.of_apply, Sum.swap_inl, Sum.swap_inr]
    rw [symp_eq, Fintype.sum_sum_type]
    simp only [pl_apply, qubitOf, bitType, Sum.elim_inl, Sum.elim_inr, id, Sum.swap_inl,
      Sum.swap_inr, hxz, hzx, mul_zero, add_zero, zero_add, Finset.sum_const_zero]
    done

lemma perm_blocks (C : StabilizerCode Q k) (L : LogicalBasis C) (hL : IsCSSBasis L)
    (π : Equiv.Perm Q) :
    logicalMat L (permMat π) = Matrix.fromBlocks (logicalMat L (permMat π)).toBlocks₁₁ 0 0
      (logicalMat L (permMat π)).toBlocks₂₂ := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks (logicalMat L (permMat π))]
  have hp : permMat π = permMat π * localMat (fun _ : Q => (1 : Matrix (Fin 2) (Fin 2) (ZMod 2))) := by
    rw [localMat_one, Matrix.mul_one]
  congr 1
  · ext i j
    simp only [Matrix.toBlocks₁₂, Matrix.of_apply, Matrix.zero_apply]
    rw [hp, (css_entries C L hL π _ i j).2.1]
    simp
  · ext i j
    simp only [Matrix.toBlocks₂₁, Matrix.of_apply, Matrix.zero_apply]
    rw [hp, (css_entries C L hL π _ i j).2.2.1]
    simp

lemma sd_blocks (C : StabilizerCode Q k) (L : LogicalBasis C) (hL : IsCSSBasis L)
    (σ : Equiv.Perm Q) :
    logicalMat L (selfDualMat σ) = Matrix.fromBlocks 0 (logicalMat L (selfDualMat σ)).toBlocks₁₂
      (logicalMat L (selfDualMat σ)).toBlocks₂₁ 0 := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks (logicalMat L (selfDualMat σ))]
  congr 1
  · ext i j
    simp only [Matrix.toBlocks₁₁, Matrix.of_apply, Matrix.zero_apply]
    unfold selfDualMat
    rw [(css_entries C L hL σ _ i j).1]
    simp [cH]
  · ext i j
    simp only [Matrix.toBlocks₂₂, Matrix.of_apply, Matrix.zero_apply]
    unfold selfDualMat
    rw [(css_entries C L hL σ _ i j).2.2.2]
    simp [cH]

lemma trans_blocks (C : StabilizerCode Q k) (L : LogicalBasis C) (hL : IsCSSBasis L)
    (V : Q → GL (Fin 2) (ZMod 2)) (hP : ∀ i, IsPreserving1 (V i)) :
    logicalMat L (autMat 1 V) = Matrix.fromBlocks 1 (logicalMat L (autMat 1 V)).toBlocks₁₂
      (logicalMat L (autMat 1 V)).toBlocks₂₁ 1 := by
  have hxz : ∀ j q, L.vec (Sum.inl j) (Sum.inr q) = 0 := fun j q => congrFun (hL j).1 q
  have hzx : ∀ j q, L.vec (Sum.inr j) (Sum.inl q) = 0 := fun j q => congrFun (hL j).2 q
  have hδ : ∀ i j, ∑ q, L.vec (Sum.inl i) (Sum.inl q) * L.vec (Sum.inr j) (Sum.inr q) =
      if i = j then 1 else 0 := by
    intro i j
    have := L.symp_vec (Sum.inl i) (Sum.inr j)
    rw [symp_eq, Fintype.sum_sum_type, omega_apply] at this
    simp only [Sum.swap_inl, Sum.swap_inr, hxz, hzx, mul_zero, Finset.sum_const_zero,
      add_zero] at this
    rw [this]
    simp
  have hδ2 : ∀ i j, ∑ q, L.vec (Sum.inr i) (Sum.inr q) * L.vec (Sum.inl j) (Sum.inl q) =
      if i = j then 1 else 0 := by
    intro i j
    rw [show (if i = j then (1 : ZMod 2) else 0) = if j = i then 1 else 0 by
      by_cases h : i = j <;> simp [h, eq_comm], ← hδ j i]
    apply Finset.sum_congr rfl; intro q _; ring
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks (logicalMat L (autMat 1 V))]
  congr 1
  · ext i j
    simp only [Matrix.toBlocks₁₁, Matrix.of_apply]
    unfold autMat
    rw [(css_entries C L hL 1 _ i j).1]
    simp only [Equiv.Perm.one_symm, Equiv.Perm.coe_one, id, (pres_diag _ (hP _)).1, one_mul]
    rw [Matrix.one_apply, hδ j i]
    by_cases h : i = j
    · subst h; simp
    · rw [if_neg (Ne.symm h), if_neg h]
  · ext i j
    simp only [Matrix.toBlocks₂₂, Matrix.of_apply]
    unfold autMat
    rw [(css_entries C L hL 1 _ i j).2.2.2]
    simp only [Equiv.Perm.one_symm, Equiv.Perm.coe_one, id, (pres_diag _ (hP _)).2, one_mul]
    rw [Matrix.one_apply, hδ2 j i]
    by_cases h : i = j
    · subst h; simp
    · rw [if_neg (Ne.symm h), if_neg h]

/-- `H` as an element of `GL(2, 𝔽₂)`. -/
def Hgl : GL (Fin 2) (ZMod 2) := ⟨cH, cH, cH_sq, cH_sq⟩

lemma Hgl_mul (W : GL (Fin 2) (ZMod 2)) :
    ((Hgl * W : GL (Fin 2) (ZMod 2)) : Matrix (Fin 2) (Fin 2) (ZMod 2)) =
      cH * (W : Matrix (Fin 2) (Fin 2) (ZMod 2)) := by
  rw [Units.val_mul]; rfl

lemma selfDual_eq (σ : Equiv.Perm Q) : selfDualMat σ = autMat σ (fun _ => Hgl) := rfl

lemma unit_of_mul_one (X Y : Matrix (Fin k) (Fin k) (ZMod 2)) (h : X * Y = 1) : IsUnit X.det := by
  have := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_one] at this
  exact isUnit_iff_exists_inv.mpr ⟨_, this⟩

lemma not_both (hk : 0 < k) (R Qm : Matrix (Fin k) (Fin k) (ZMod 2)) (h : R * Qm = 0)
    (hR : IsUnit R.det) (hQ : IsUnit Qm.det) : False := by
  have h1 := congrArg Matrix.det h
  haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  rw [Matrix.det_mul, Matrix.det_zero] at h1
  have hu := hR.mul hQ
  rw [h1] at hu
  exact not_isUnit_zero hu

lemma pres_case (C : CSSCode Q k) (hC : ¬ IsDecomposable C.toStabilizerCode) (π : Equiv.Perm Q)
    (V : Q → GL (Fin 2) (ZMod 2)) (hU : Preserves C.toStabilizerCode (autMat π V))
    (hP : ∀ i, IsPreserving1 (V i)) :
    Preserves C.toStabilizerCode (permMat π) ∧ Preserves C.toStabilizerCode (autMat 1 V) := by
  have hQ : Nonempty Q := by
    have h1 := C.finrank_add
    have h2 := C.one_le_k
    rw [← Fintype.card_pos_iff]
    omega
  obtain ⟨i₀⟩ := hQ
  rcases (AutLimits.lemma_3 C hC π V hU (fun i => Hgl * V i) (fun i => Hgl_mul _)).1 with
    ⟨⟨_, h1, h2⟩, _⟩ | ⟨⟨hE, _⟩, _⟩
  · exact ⟨h1, h2⟩
  · exact absurd (hE i₀) ((not_exch_iff _).mpr (hP i₀))

lemma formP (C : CSSCode Q k) (hC : ¬ IsDecomposable C.toStabilizerCode)
    (L : LogicalBasis C.toStabilizerCode) (hL : IsCSSBasis L) (π : Equiv.Perm Q)
    (V : Q → GL (Fin 2) (ZMod 2)) (hU : Preserves C.toStabilizerCode (autMat π V))
    (hP : ∀ i, IsPreserving1 (V i)) :
    ∃ A0 D0 R Qm : Matrix (Fin k) (Fin k) (ZMod 2), A0 * D0ᵀ = 1 ∧ D0ᵀ * A0 = 1 ∧ Rᵀ = R ∧
      Qmᵀ = Qm ∧ R * Qm = 0 ∧ Qm * R = 0 ∧
      logicalMat L (autMat π V) = Matrix.fromBlocks A0 (A0 * R) (D0 * Qm) D0 ∧
      ∃ a ∈ TransL L, ∃ b ∈ PermL L, logicalMat L (autMat π V) = toBMat (b * a) := by
  obtain ⟨hperm, hloc⟩ := pres_case C hC π V hU hP
  have hsplit : autMat π V = permMat π * autMat 1 V := by
    unfold autMat; rw [permMat_one, Matrix.one_mul]
  have hmul : logicalMat L (autMat π V) = logicalMat L (permMat π) * logicalMat L (autMat 1 V) := by
    rw [hsplit]
    exact logicalMat_mul _ L _ _ (permMat_symp π) hperm (autMat_symp 1 V) hloc
  have hPsp := logicalMat_sp _ L _ (permMat_symp π) hperm
  have hTsp := logicalMat_sp _ L _ (autMat_symp 1 V) hloc
  set A0 := (logicalMat L (permMat π)).toBlocks₁₁
  set D0 := (logicalMat L (permMat π)).toBlocks₂₂
  set R := (logicalMat L (autMat 1 V)).toBlocks₁₂
  set Qm := (logicalMat L (autMat 1 V)).toBlocks₂₁
  have hPb : logicalMat L (permMat π) = Matrix.fromBlocks A0 0 0 D0 := perm_blocks _ L hL π
  have hTb : logicalMat L (autMat 1 V) = Matrix.fromBlocks 1 R Qm 1 := trans_blocks _ L hL V hP
  obtain ⟨-, p2, -, -⟩ := sp_eqs _ hPsp _ _ _ _ hPb
  obtain ⟨t1, t2, t3, t4⟩ := sp_eqs _ hTsp _ _ _ _ hTb
  simp only [Matrix.transpose_zero, Matrix.zero_mul, zero_add] at p2
  simp only [Matrix.mul_one, Matrix.transpose_one, Matrix.one_mul] at t1 t2 t3 t4
  have hQs : Qmᵀ = Qm := add_zero_eq _ _ t1
  have hRs : Rᵀ = R := (add_zero_eq _ _ t4).symm
  rw [hQs] at t2
  rw [hRs] at t3
  have hQR : Qm * R = 0 := add_one_eq _ t2
  have hRQ : R * Qm = 0 := one_add_eq _ t3
  have h1 : A0 * D0ᵀ = 1 := by
    have := mul_eq_one_comm.mp p2
    have := congrArg Matrix.transpose this
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at this
  have h2 : D0ᵀ * A0 = 1 := by
    have := congrArg Matrix.transpose p2
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at this
  refine ⟨A0, D0, R, Qm, h1, h2, hRs, hQs, hRQ, hQR, ?_, ?_⟩
  · rw [hmul, hPb, hTb, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_zero]
  · refine ⟨⟨logicalMat L (autMat 1 V), hTsp⟩, Subgroup.subset_closure ⟨autMat 1 V, ⟨V, rfl⟩, hloc, rfl⟩,
      ⟨logicalMat L (permMat π), hPsp⟩, Subgroup.subset_closure ⟨permMat π, ⟨π, rfl⟩, hperm, rfl⟩, ?_⟩
    rw [hmul]
    rfl

lemma sd_form (C : CSSCode Q k) (L : LogicalBasis C.toStabilizerCode) (hL : IsCSSBasis L)
    (σ : Equiv.Perm Q) (hσ : IsSelfDualityAut C σ) :
    ∃ B' C' : Matrix (Fin k) (Fin k) (ZMod 2), IsUnit B'.det ∧ IsUnit C'.det ∧
      logicalMat L (selfDualMat σ) = Matrix.fromBlocks 0 B' C' 0 := by
  have hsp := logicalMat_sp _ L _ (by rw [selfDual_eq]; exact autMat_symp σ _) hσ
  have hb := sd_blocks _ L hL σ
  obtain ⟨-, e2, -, -⟩ := sp_eqs _ hsp _ _ _ _ hb
  simp only [Matrix.transpose_zero, Matrix.zero_mul, add_zero] at e2
  refine ⟨_, _, ?_, ?_, hb⟩
  · have := mul_eq_one_comm.mp e2
    exact unit_of_mul_one _ _ this
  · have := unit_of_mul_one _ _ e2
    rwa [Matrix.det_transpose] at this

lemma formE (C : CSSCode Q k) (hC : ¬ IsDecomposable C.toStabilizerCode)
    (L : LogicalBasis C.toStabilizerCode) (hL : IsCSSBasis L) (π : Equiv.Perm Q)
    (V : Q → GL (Fin 2) (ZMod 2)) (hU : Preserves C.toStabilizerCode (autMat π V))
    (hE : ∀ i, IsExchange1 (V i)) (σ : Equiv.Perm Q) (hσ : IsSelfDualityAut C σ) :
    ∃ A0 D0 R Qm : Matrix (Fin k) (Fin k) (ZMod 2), A0 * D0ᵀ = 1 ∧ D0ᵀ * A0 = 1 ∧ Rᵀ = R ∧
      Qmᵀ = Qm ∧ R * Qm = 0 ∧ Qm * R = 0 ∧
      logicalMat L (autMat π V) = logicalMat L (selfDualMat σ) *
        Matrix.fromBlocks A0 (A0 * R) (D0 * Qm) D0 ∧
      ∃ a ∈ TransL L, ∃ b ∈ PermL L,
        logicalMat L (autMat π V) = logicalMat L (selfDualMat σ) * toBMat (b * a) := by
  obtain ⟨-, h2, -⟩ := AutLimits.lemma_3 C hC π V hU (fun i => Hgl * V i) (fun i => Hgl_mul _)
  obtain ⟨hfac, hpres, hHVp⟩ := h2 hE σ hσ
  obtain ⟨A0, D0, R, Qm, e1, e2, e3, e4, e5, e6, e7, a, ha, b, hb, hab⟩ :=
    formP C hC L hL (σ⁻¹ * π) (fun i => Hgl * V i) hpres hHVp
  have hmul : logicalMat L (autMat π V) = logicalMat L (selfDualMat σ) *
      logicalMat L (autMat (σ⁻¹ * π) (fun i => Hgl * V i)) := by
    conv_lhs => rw [hfac]
    exact logicalMat_mul _ L _ _ (by rw [selfDual_eq]; exact autMat_symp σ _) hσ
      (autMat_symp _ _) hpres
  refine ⟨A0, D0, R, Qm, e1, e2, e3, e4, e5, e6, ?_, a, ha, b, hb, ?_⟩
  · rw [hmul, e7]
  · rw [hmul, hab]

/-! ### `Aut_L(C)` consists of single-gate logical actions -/

lemma localMat_perm (V : Q → Matrix (Fin 2) (Fin 2) (ZMod 2)) (σ : Equiv.Perm Q) :
    localMat V * permMat σ = permMat σ * localMat (fun i => V (σ i)) := by
  apply mat_ext
  intro u
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  funext p
  rw [localMat_mulVec, permMat_mulVec, permMat_mulVec]
  beta_reduce
  rw [localMat_mulVec]
  rcases p with i | i <;> simp [qubitOf, bitType]

lemma aut_mul (π σ : Equiv.Perm Q) (V W : Q → GL (Fin 2) (ZMod 2)) :
    autMat π V * autMat σ W = autMat (π * σ) (fun i => V (σ i) * W i) := by
  unfold autMat
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (localMat _) (permMat σ), localMat_perm,
    Matrix.mul_assoc, localMat_mul, ← Matrix.mul_assoc, permMat_mul]
  congr 2

lemma autL_mem (C : StabilizerCode Q k) (L : LogicalBasis C) (g : Sp (Fin k)) (hg : g ∈ AutL L) :
    ∃ (π : Equiv.Perm Q) (V : Q → GL (Fin 2) (ZMod 2)), Preserves C (autMat π V) ∧
      toBMat g = logicalMat L (autMat π V) := by
  let S : Sp (Fin k) → Prop := fun g => ∃ (π : Equiv.Perm Q) (V : Q → GL (Fin 2) (ZMod 2)),
    Preserves C (autMat π V) ∧ toBMat g = logicalMat L (autMat π V)
  have hone : S 1 := by
    refine ⟨1, fun _ => 1, ?_, ?_⟩
    · have : autMat (1 : Equiv.Perm Q) (fun _ => (1 : GL (Fin 2) (ZMod 2))) = 1 := by
        unfold autMat; rw [permMat_one, Matrix.one_mul]; simp only [Units.val_one]; exact localMat_one
      rw [this]; unfold Preserves; rw [Matrix.toLin'_one, Submodule.map_id]
    · have : autMat (1 : Equiv.Perm Q) (fun _ => (1 : GL (Fin 2) (ZMod 2))) = 1 := by
        unfold autMat; rw [permMat_one, Matrix.one_mul]; simp only [Units.val_one]; exact localMat_one
      rw [this, logicalMat_one]; rfl
  have hmul : ∀ x y, S x → S y → S (x * y) := by
    rintro x y ⟨π, V, hP, hx⟩ ⟨σ, W, hQ, hy⟩
    refine ⟨π * σ, fun i => V (σ i) * W i, ?_, ?_⟩
    · rw [← aut_mul]; exact pres_mul _ _ _ hP hQ
    · rw [← aut_mul, logicalMat_mul _ L _ _ (autMat_symp π V) hP (autMat_symp σ W) hQ, ← hx, ← hy]
      rfl
  have hpow : ∀ x, S x → ∀ m : ℕ, S (x ^ m) := by
    intro x hx m
    induction m with
    | zero => rw [pow_zero]; exact hone
    | succ m ih => rw [pow_succ]; exact hmul _ _ ih hx
  have hinv : ∀ x, S x → S x⁻¹ := by
    intro x hx
    have hpos := orderOf_pos x
    have : x⁻¹ = x ^ (orderOf x - 1) := by
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_succ', Nat.sub_add_cancel hpos, pow_orderOf_eq_one]
    rw [this]; exact hpow x hx _
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨M, ⟨π, V, rfl⟩, hP, hxM⟩ := hx
    exact ⟨π, V, hP, hxM⟩
  | one => exact hone
  | mul x y _ _ hx hy => exact hmul x y hx hy
  | inv x _ hx => exact hinv x hx

end Cor1

end AC1

open AutLimits AC1 in
/-- **Corollary 1** (normal forms of automorphism logical actions on indecomposable CSS codes;
arXiv:2609.19250v1, p. 41). Let `C` be an indecomposable `⟦n, k⟧` CSS code, `L` a CSS logical
basis, `U = U_π ⊗ᵢ Vᵢ` an automorphism gate and `g ∈ Sp(2k, F₂)` its logical action. Exactly one
case occurs:
(P) (case (P) of Lemma 3: all `Vᵢ` preserving-type) `g` is preserving-type of the form
`[[A, AR], [A⁻ᵀQ, A⁻ᵀ]]`, `A ∈ GL(k, F₂)`, `R = Rᵀ`, `Q = Qᵀ`, `RQ = QR = 0` (Eq. (B28)), and
`g = ba` with `a ∈ Trans_L(C)`, `b ∈ Perm_L(C)`;
(E) (case (E): all `Vᵢ` exchange-type) `g` is exchange-type, `C` is PSD, and for the pure
exchange-type logical action `E` of any self-duality automorphism, `g = E h` with `h` of the form
(B28), equivalently `g = E b a` with `a ∈ Trans_L(C)`, `b ∈ Perm_L(C)`.
Additionally, if `C` is SSD, `g = b ã` for some `ã ∈ Trans_L(C)`, `b ∈ Perm_L(C)`. In particular
every automorphism logical action is either preserving- or exchange-type, and not both. -/
theorem solution {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ} (C : CSSCode Q k)
    (hC : ¬ IsDecomposable C.toStabilizerCode) (L : LogicalBasis C.toStabilizerCode)
    (hL : IsCSSBasis L) (π : Equiv.Perm Q) (V : Q → GL (Fin 2) (ZMod 2))
    (hU : Preserves C.toStabilizerCode (autMat π V)) :
    ((∀ i, IsPreserving1 (V i)) →
      IsPreservingType (logicalMat L (autMat π V)) ∧
      (∃ (A : GLk k) (R Qm : Matrix (Fin k) (Fin k) (ZMod 2)), Rᵀ = R ∧ Qmᵀ = Qm ∧
        R * Qm = 0 ∧ Qm * R = 0 ∧
        logicalMat L (autMat π V) = Matrix.fromBlocks (A : Matrix (Fin k) (Fin k) (ZMod 2))
          ((A : Matrix (Fin k) (Fin k) (ZMod 2)) * R)
          (((A⁻¹ : GLk k) : Matrix (Fin k) (Fin k) (ZMod 2))ᵀ * Qm)
          ((A⁻¹ : GLk k) : Matrix (Fin k) (Fin k) (ZMod 2))ᵀ) ∧
      ∃ a ∈ TransL L, ∃ b ∈ PermL L, logicalMat L (autMat π V) = toBMat (b * a)) ∧
    ((∀ i, IsExchange1 (V i)) →
      IsExchangeType (logicalMat L (autMat π V)) ∧ IsPSD C ∧
      ∀ σ : Equiv.Perm Q, IsSelfDualityAut C σ →
        (∃ (A : GLk k) (R Qm : Matrix (Fin k) (Fin k) (ZMod 2)), Rᵀ = R ∧ Qmᵀ = Qm ∧
          R * Qm = 0 ∧ Qm * R = 0 ∧
          logicalMat L (autMat π V) = logicalMat L (selfDualMat σ) *
            Matrix.fromBlocks (A : Matrix (Fin k) (Fin k) (ZMod 2))
              ((A : Matrix (Fin k) (Fin k) (ZMod 2)) * R)
              (((A⁻¹ : GLk k) : Matrix (Fin k) (Fin k) (ZMod 2))ᵀ * Qm)
              ((A⁻¹ : GLk k) : Matrix (Fin k) (Fin k) (ZMod 2))ᵀ) ∧
        ∃ a ∈ TransL L, ∃ b ∈ PermL L,
          logicalMat L (autMat π V) = logicalMat L (selfDualMat σ) * toBMat (b * a)) ∧
    (IsSSD C → ∃ a ∈ TransL L, ∃ b ∈ PermL L, logicalMat L (autMat π V) = toBMat (b * a)) ∧
    (∀ g ∈ AutL L, Xor (IsPreservingType (toBMat g)) (IsExchangeType (toBMat g))) := by
  have hk : 0 < k := C.one_le_k
  have hQne : Nonempty Q := by
    have h1 := C.finrank_add
    have h2 := C.one_le_k
    rw [← Fintype.card_pos_iff]
    omega
  obtain ⟨i₀⟩ := hQne
  have mkA : ∀ A0 D0 : Matrix (Fin k) (Fin k) (ZMod 2), A0 * D0ᵀ = 1 → D0ᵀ * A0 = 1 →
      ∃ A : GLk k, (A : Matrix (Fin k) (Fin k) (ZMod 2)) = A0 ∧
        ((A⁻¹ : GLk k) : Matrix (Fin k) (Fin k) (ZMod 2))ᵀ = D0 :=
    fun A0 D0 h1 h2 => ⟨⟨A0, D0ᵀ, h1, h2⟩, rfl, Matrix.transpose_transpose D0⟩
  have unitD : ∀ A0 D0 : Matrix (Fin k) (Fin k) (ZMod 2), D0ᵀ * A0 = 1 → IsUnit D0.det := by
    intro A0 D0 h2
    have := unit_of_mul_one _ _ h2
    rwa [Matrix.det_transpose] at this
  have hsdπ : (∀ i, IsExchange1 (V i)) → Preserves C.toStabilizerCode (selfDualMat π) ∧
      IsPSD C := by
    intro hE
    obtain ⟨hxor, -, -⟩ := AutLimits.lemma_3 C hC π V hU (fun i => Hgl * V i) (fun i => Hgl_mul _)
    rcases hxor with ⟨⟨hP, _⟩, _⟩ | ⟨⟨_, h1, _, h3⟩, _⟩
    · exact absurd (hE i₀) ((not_exch_iff _).mpr (hP i₀))
    · exact ⟨h1, h3⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hP
    obtain ⟨A0, D0, R, Qm, h1, h2, hR, hQ, hRQ, hQR, hform, hab⟩ := formP C hC L hL π V hU hP
    obtain ⟨A, hA, hAi⟩ := mkA A0 D0 h1 h2
    refine ⟨?_, ⟨A, R, Qm, hR, hQ, hRQ, hQR, ?_⟩, hab⟩
    · unfold IsPreservingType blkA blkD
      rw [hform, Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₂₂]
      exact ⟨unit_of_mul_one _ _ h1, unitD _ _ h2⟩
    · rw [hform, hA, hAi]
  · intro hE
    obtain ⟨hsd, hpsd⟩ := hsdπ hE
    refine ⟨?_, hpsd, ?_⟩
    · obtain ⟨A0, D0, R, Qm, h1, h2, hR, hQ, hRQ, hQR, hform, -⟩ :=
        formE C hC L hL π V hU hE π hsd
      obtain ⟨B', C', hB', hC', hsdf⟩ := sd_form C L hL π hsd
      unfold IsExchangeType blkB blkC
      rw [hform, hsdf, Matrix.fromBlocks_multiply]
      simp only [Matrix.zero_mul, zero_add, add_zero, Matrix.toBlocks_fromBlocks₂₁,
        Matrix.toBlocks_fromBlocks₁₂, Matrix.det_mul]
      exact ⟨hC'.mul (unit_of_mul_one _ _ h1), hB'.mul (unitD _ _ h2)⟩
    · intro σ hσ
      obtain ⟨A0, D0, R, Qm, h1, h2, hR, hQ, hRQ, hQR, hform, hab⟩ :=
        formE C hC L hL π V hU hE σ hσ
      obtain ⟨A, hA, hAi⟩ := mkA A0 D0 h1 h2
      refine ⟨⟨A, R, Qm, hR, hQ, hRQ, hQR, ?_⟩, hab⟩
      rw [hform, hA, hAi]
  · intro hS
    obtain ⟨-, -, h3⟩ := AutLimits.lemma_3 C hC π V hU (fun i => Hgl * V i) (fun i => Hgl_mul _)
    obtain ⟨hperm, hloc⟩ := h3 hS
    have hsplit : autMat π V = permMat π * autMat 1 V := by
      unfold autMat; rw [permMat_one, Matrix.one_mul]
    have hmul := logicalMat_mul _ L _ _ (permMat_symp π) hperm (autMat_symp 1 V) hloc
    refine ⟨⟨logicalMat L (autMat 1 V), logicalMat_sp _ L _ (autMat_symp 1 V) hloc⟩,
      Subgroup.subset_closure ⟨autMat 1 V, ⟨V, rfl⟩, hloc, rfl⟩,
      ⟨logicalMat L (permMat π), logicalMat_sp _ L _ (permMat_symp π) hperm⟩,
      Subgroup.subset_closure ⟨permMat π, ⟨π, rfl⟩, hperm, rfl⟩, ?_⟩
    rw [hsplit, hmul]
    rfl
  · intro g hg
    obtain ⟨π', V', hU', hgU⟩ := autL_mem _ L g hg
    rw [hgU]
    rcases AutLimits.lemma_2 C hC π' V' hU' with hN | hE
    · have hP : ∀ i, IsPreserving1 (V' i) := fun i => (not_exch_iff _).mp (hN i)
      obtain ⟨A0, D0, R, Qm, h1, h2, hR, hQ, hRQ, hQR, hform, -⟩ := formP C hC L hL π' V' hU' hP
      left
      refine ⟨?_, ?_⟩
      · unfold IsPreservingType blkA blkD
        rw [hform, Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₂₂]
        exact ⟨unit_of_mul_one _ _ h1, unitD _ _ h2⟩
      · rintro ⟨hb, hc⟩
        unfold blkB at hb
        unfold blkC at hc
        rw [hform, Matrix.toBlocks_fromBlocks₂₁, Matrix.det_mul] at hb
        rw [hform, Matrix.toBlocks_fromBlocks₁₂, Matrix.det_mul] at hc
        exact not_both hk R Qm hRQ (isUnit_of_mul_isUnit_right hc) (isUnit_of_mul_isUnit_right hb)
    · obtain ⟨hxor, -, -⟩ := AutLimits.lemma_3 C hC π' V' hU' (fun i => Hgl * V' i)
        (fun i => Hgl_mul _)
      have hsd : Preserves C.toStabilizerCode (selfDualMat π') := by
        rcases hxor with ⟨⟨hP, _⟩, _⟩ | ⟨⟨_, h1, _, _⟩, _⟩
        · exact absurd (hE i₀) ((not_exch_iff _).mpr (hP i₀))
        · exact h1
      obtain ⟨A0, D0, R, Qm, h1, h2, hR, hQ, hRQ, hQR, hform, -⟩ :=
        formE C hC L hL π' V' hU' hE π' hsd
      obtain ⟨B', C', hB', hC', hsdf⟩ := sd_form C L hL π' hsd
      rw [hform, hsdf, Matrix.fromBlocks_multiply]
      simp only [Matrix.zero_mul, zero_add, add_zero]
      right
      refine ⟨?_, ?_⟩
      · unfold IsExchangeType blkB blkC
        rw [Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₁₂, Matrix.det_mul,
          Matrix.det_mul]
        exact ⟨hC'.mul (unit_of_mul_one _ _ h1), hB'.mul (unitD _ _ h2)⟩
      · rintro ⟨ha, hd⟩
        unfold blkA at ha
        unfold blkD at hd
        rw [Matrix.toBlocks_fromBlocks₁₁, Matrix.det_mul, Matrix.det_mul] at ha
        rw [Matrix.toBlocks_fromBlocks₂₂, Matrix.det_mul, Matrix.det_mul] at hd
        exact not_both hk R Qm hRQ (isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_right hd))
          (isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_right ha))
