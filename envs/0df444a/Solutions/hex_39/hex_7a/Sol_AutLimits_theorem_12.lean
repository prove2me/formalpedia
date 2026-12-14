-- Prove2me | solution 1 for AutLimits.theorem_12
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T16:55:00.604993+00:00
-- url     : https://prove2.me/submissions/82b7fdd8-dd22-4495-9291-7c8b640ccb22

import Mathlib
import Definitions.hex_17.hex_2a.Def_AutLimits_Codes

set_option autoImplicit false

open Matrix Pointwise

open AutLimits

namespace P2M_397adf9e

variable {Q : Type} [Fintype Q] [DecidableEq Q]

section MatLemmas

@[simp] lemma localMat_ll (V : Q → Matrix (Fin 2) (Fin 2) (ZMod 2)) (i j : Q) :
    localMat V (Sum.inl i) (Sum.inl j) = if i = j then V i 0 0 else 0 := rfl
@[simp] lemma localMat_lr (V : Q → Matrix (Fin 2) (Fin 2) (ZMod 2)) (i j : Q) :
    localMat V (Sum.inl i) (Sum.inr j) = if i = j then V i 0 1 else 0 := rfl
@[simp] lemma localMat_rl (V : Q → Matrix (Fin 2) (Fin 2) (ZMod 2)) (i j : Q) :
    localMat V (Sum.inr i) (Sum.inl j) = if i = j then V i 1 0 else 0 := rfl
@[simp] lemma localMat_rr (V : Q → Matrix (Fin 2) (Fin 2) (ZMod 2)) (i j : Q) :
    localMat V (Sum.inr i) (Sum.inr j) = if i = j then V i 1 1 else 0 := rfl

@[simp] lemma permMat_ll (π : Equiv.Perm Q) (i j : Q) :
    permMat π (Sum.inl i) (Sum.inl j) = if π.symm i = j then 1 else 0 := by
  by_cases h : i = π j <;> simp [permMat, h, Equiv.symm_apply_eq]
@[simp] lemma permMat_lr (π : Equiv.Perm Q) (i j : Q) :
    permMat π (Sum.inl i) (Sum.inr j) = 0 := by
  simp [permMat]
@[simp] lemma permMat_rl (π : Equiv.Perm Q) (i j : Q) :
    permMat π (Sum.inr i) (Sum.inl j) = 0 := by
  simp [permMat]
@[simp] lemma permMat_rr (π : Equiv.Perm Q) (i j : Q) :
    permMat π (Sum.inr i) (Sum.inr j) = if π.symm i = j then 1 else 0 := by
  by_cases h : i = π j <;> simp [permMat, h, Equiv.symm_apply_eq]

lemma localMat_mul (V₁ V₂ : Q → Matrix (Fin 2) (Fin 2) (ZMod 2)) :
    localMat V₁ * localMat V₂ = localMat (fun i => V₁ i * V₂ i) := by
  ext p q
  rcases p with i | i <;> rcases q with j | j <;>
    simp only [mul_apply, Fintype.sum_sum_type, localMat_ll, localMat_lr, localMat_rl, localMat_rr,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] <;>
    split_ifs <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma permMat_mul (π₁ π₂ : Equiv.Perm Q) : permMat π₁ * permMat π₂ = permMat (π₁ * π₂) := by
  ext p q
  rcases p with i | i <;> rcases q with j | j <;>
    simp only [mul_apply, Fintype.sum_sum_type, permMat_ll, permMat_lr, permMat_rl, permMat_rr,
      ite_mul, zero_mul, mul_zero, one_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Finset.sum_const_zero, add_zero, zero_add, Equiv.Perm.mul_def, Equiv.symm_trans_apply] <;>
    exact if_congr Iff.rfl rfl rfl

lemma localMat_permMat (V : Q → Matrix (Fin 2) (Fin 2) (ZMod 2)) (π : Equiv.Perm Q) :
    localMat V * permMat π = permMat π * localMat (fun i => V (π i)) := by
  ext p q
  rcases p with i | i <;> rcases q with j | j <;>
    simp only [mul_apply, Fintype.sum_sum_type, localMat_ll, localMat_lr, localMat_rl, localMat_rr,
      permMat_ll, permMat_lr, permMat_rl, permMat_rr, ite_mul, zero_mul, mul_zero, one_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const_zero, add_zero, zero_add,
      Equiv.apply_symm_apply] <;>
    split_ifs <;> simp_all

lemma permMat_one : permMat (1 : Equiv.Perm Q) = 1 := by
  ext p q
  rcases p with i | i <;> rcases q with j | j <;> simp [one_apply, Equiv.Perm.one_symm] <;>
    exact if_congr Iff.rfl rfl rfl

lemma localMat_one : localMat (fun _ : Q => (1 : Matrix (Fin 2) (Fin 2) (ZMod 2))) = 1 := by
  ext p q
  rcases p with i | i <;> rcases q with j | j <;> simp [one_apply]

end MatLemmas

section Symp

lemma symp_sum (u v : BVec Q) :
    symp u v = ∑ i, (u (Sum.inl i) * v (Sum.inr i) + u (Sum.inr i) * v (Sum.inl i)) := by
  simp only [symp, sympForm, Matrix.toBilin'_apply, omegaMat, Fintype.sum_sum_type,
    fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
    Matrix.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero, one_apply,
    mul_ite, mul_one, ite_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.sum_add_distrib]

lemma localMat_mulVec_inl (V : Q → Matrix (Fin 2) (Fin 2) (ZMod 2)) (u : BVec Q) (i : Q) :
    (localMat V *ᵥ u) (Sum.inl i) = V i 0 0 * u (Sum.inl i) + V i 0 1 * u (Sum.inr i) := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, localMat_ll, localMat_lr, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

lemma localMat_mulVec_inr (V : Q → Matrix (Fin 2) (Fin 2) (ZMod 2)) (u : BVec Q) (i : Q) :
    (localMat V *ᵥ u) (Sum.inr i) = V i 1 0 * u (Sum.inl i) + V i 1 1 * u (Sum.inr i) := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, localMat_rl, localMat_rr, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

lemma det_eq_one (A : GL (Fin 2) (ZMod 2)) :
    (A : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0 * (A : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 1 -
      (A : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 1 * (A : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 0 = 1 := by
  rw [← Matrix.det_fin_two]
  have h : IsUnit (A : Matrix (Fin 2) (Fin 2) (ZMod 2)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp A.isUnit
  generalize (A : Matrix (Fin 2) (Fin 2) (ZMod 2)).det = d at h
  fin_cases d
  · exact absurd h not_isUnit_zero
  · rfl

lemma symp_localMat (V : Q → GL (Fin 2) (ZMod 2)) (u v : BVec Q) :
    symp (localMat (fun i => (V i : Matrix (Fin 2) (Fin 2) (ZMod 2))) *ᵥ u)
      (localMat (fun i => (V i : Matrix (Fin 2) (Fin 2) (ZMod 2))) *ᵥ v) = symp u v := by
  rw [symp_sum, symp_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [localMat_mulVec_inl, localMat_mulVec_inl, localMat_mulVec_inr, localMat_mulVec_inr]
  have hd := det_eq_one (V i)
  have h2 : (2 : ZMod 2) = 0 := rfl
  set a := (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0
  set c := (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 1
  set b := (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 0
  set d := (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 1
  set x := u (Sum.inl i)
  set z := u (Sum.inr i)
  set x' := v (Sum.inl i)
  set z' := v (Sum.inr i)
  linear_combination (x * z' + z * x') * hd +
    (a * b * x * x' + c * d * z * z' + b * c * (x * z' + z * x')) * h2

end Symp

section Reduction

/-! ### The symplectic form -/

lemma smul_def (M : Sp Q) (v : BVec Q) : M • v = toBMat M *ᵥ v := rfl

lemma symp_apply (v w : BVec Q) : symp v w = v ⬝ᵥ (omegaMat Q *ᵥ w) := by
  simp only [symp, sympForm, Matrix.toBilin'_apply']

lemma symp_eq (u w : BVec Q) :
    symp u w = xPart u ⬝ᵥ zPart w + zPart u ⬝ᵥ xPart w := by
  simp only [symp, sympForm, omegaMat, Matrix.toBilin'_apply']
  rw [Matrix.fromBlocks_mulVec]
  simp [dotProduct, Fintype.sum_sum_type, xPart, zPart]

lemma omegaMat_transpose (ι : Type) [DecidableEq ι] : (omegaMat ι)ᵀ = omegaMat ι := by
  simp [omegaMat, Matrix.fromBlocks_transpose]

lemma omegaMat_apply {ι : Type} [DecidableEq ι] (c d : ι ⊕ ι) :
    omegaMat ι c d = if d = Sum.swap c then 1 else 0 := by
  rcases c with i | i <;> rcases d with j | j <;>
    simp [omegaMat, Matrix.one_apply, eq_comm]

lemma symp_comm (v w : BVec Q) : symp v w = symp w v := by
  rw [symp_apply, symp_apply, dotProduct_mulVec, ← mulVec_transpose, omegaMat_transpose,
    dotProduct_comm]

lemma J_eq_omega (ι : Type) [Fintype ι] [DecidableEq ι] : Matrix.J ι (ZMod 2) = omegaMat ι := by
  have h : (-1 : Matrix ι ι (ZMod 2)) = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.neg_apply, Matrix.one_apply_eq]
      decide
    · simp [hij]
  simp only [Matrix.J, omegaMat, h]

lemma symp_mulVec (M : Sp Q) (v w : BVec Q) :
    symp (toBMat M *ᵥ v) (toBMat M *ᵥ w) = symp v w := by
  have hM : (toBMat M)ᵀ * omegaMat Q * toBMat M = omegaMat Q := by
    rw [← J_eq_omega]; exact SymplecticGroup.mem_iff'.1 M.2
  rw [symp_apply, symp_apply]
  calc (toBMat M *ᵥ v) ⬝ᵥ (omegaMat Q *ᵥ (toBMat M *ᵥ w))
      = (v ᵥ* ((toBMat M)ᵀ * omegaMat Q * toBMat M)) ⬝ᵥ w := by
        rw [mulVec_mulVec, dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, Matrix.mul_assoc]
    _ = v ⬝ᵥ (omegaMat Q *ᵥ w) := by rw [hM, dotProduct_mulVec]

lemma symp_add_left (u v w : BVec Q) : symp (u + v) w = symp u w + symp v w :=
  LinearMap.map_add₂ _ _ _ _

lemma symp_add_right (u v w : BVec Q) : symp u (v + w) = symp u v + symp u w :=
  map_add (sympForm Q u) _ _

lemma symp_smul_left (c : ZMod 2) (u w : BVec Q) : symp (c • u) w = c * symp u w :=
  LinearMap.map_smul₂ _ _ _ _

lemma symp_smul_right (c : ZMod 2) (u w : BVec Q) : symp u (c • w) = c * symp u w :=
  map_smul (sympForm Q u) _ _

lemma symp_sum_left {ι : Type} (s : Finset ι) (f : ι → BVec Q) (w : BVec Q) :
    symp (∑ i ∈ s, f i) w = ∑ i ∈ s, symp (f i) w :=
  LinearMap.map_sum₂ _ _ _ _

lemma symp_sum_right {ι : Type} (s : Finset ι) (u : BVec Q) (f : ι → BVec Q) :
    symp u (∑ i ∈ s, f i) = ∑ i ∈ s, symp u (f i) :=
  map_sum (sympForm Q u) _ _

lemma mem_sympPerp {U : Submodule (ZMod 2) (BVec Q)} {v : BVec Q} :
    v ∈ sympPerp U ↔ ∀ u ∈ U, symp u v = 0 := by
  simp only [sympPerp, LinearMap.BilinForm.mem_orthogonal_iff]
  rfl

lemma sympForm_nondeg : (sympForm Q).Nondegenerate := by
  unfold sympForm
  apply LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero'
  rw [← J_eq_omega]
  exact (Matrix.isUnit_det_J Q (ZMod 2)).ne_zero

lemma finrank_sympPerp (U : Submodule (ZMod 2) (BVec Q)) :
    Module.finrank (ZMod 2) (sympPerp U) =
      2 * Fintype.card Q - Module.finrank (ZMod 2) U := by
  unfold sympPerp
  rw [LinearMap.BilinForm.finrank_orthogonal sympForm_nondeg]
  simp [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, two_mul]

lemma finrank_BVec : Module.finrank (ZMod 2) (BVec Q) = 2 * Fintype.card Q := by
  simp [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, two_mul]

/-! ### Decomposition of `C^⊥` along a logical basis -/

variable {k : ℕ}

/-- Coordinates of a vector against a logical basis. -/
def coordMap {C : StabilizerCode Q k} (L : LogicalBasis C) :
    BVec Q →ₗ[ZMod 2] (Fin k ⊕ Fin k → ZMod 2) where
  toFun u := fun c => symp u (L.vec (Sum.swap c))
  map_add' u v := by
    funext c
    simp only [Pi.add_apply, symp_add_left]
  map_smul' a u := by
    funext c
    simp only [Pi.smul_apply, symp_smul_left, smul_eq_mul, RingHom.id_apply]

lemma coordMap_apply {C : StabilizerCode Q k} (L : LogicalBasis C) (u : BVec Q)
    (c : Fin k ⊕ Fin k) : coordMap L u c = symp u (L.vec (Sum.swap c)) := rfl

/-- Linear combinations of a logical basis. -/
def combMap {C : StabilizerCode Q k} (L : LogicalBasis C) :
    (Fin k ⊕ Fin k → ZMod 2) →ₗ[ZMod 2] BVec Q :=
  Fintype.linearCombination (ZMod 2) L.vec

lemma combMap_apply {C : StabilizerCode Q k} (L : LogicalBasis C) (α : Fin k ⊕ Fin k → ZMod 2) :
    combMap L α = ∑ c, α c • L.vec c := rfl

lemma coord_comb {C : StabilizerCode Q k} (L : LogicalBasis C) (α : Fin k ⊕ Fin k → ZMod 2) :
    coordMap L (combMap L α) = α := by
  funext c
  rw [coordMap_apply, combMap_apply, symp_sum_left]
  simp only [symp_smul_left, L.symp_vec, omegaMat_apply]
  rw [Finset.sum_eq_single c]
  · simp
  · intro d _ hdc
    rw [if_neg, mul_zero]
    intro h
    apply hdc
    have := congrArg Sum.swap h
    simpa using this.symm
  · simp

lemma comb_mem {C : StabilizerCode Q k} (L : LogicalBasis C) (α : Fin k ⊕ Fin k → ZMod 2) :
    combMap L α ∈ sympPerp C.space := by
  rw [combMap_apply]
  exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (L.mem_perp c)

lemma space_le_perp (C : StabilizerCode Q k) : C.space ≤ sympPerp C.space :=
  fun v hv => mem_sympPerp.2 fun u hu => C.isotropic u hu v hv

lemma space_le_ker {C : StabilizerCode Q k} (L : LogicalBasis C) :
    C.space ≤ LinearMap.ker (coordMap L) := by
  intro u hu
  rw [LinearMap.mem_ker]
  funext c
  rw [coordMap_apply]
  exact (mem_sympPerp.1 (L.mem_perp _)) u hu

lemma perp_inf_ker {C : StabilizerCode Q k} (L : LogicalBasis C) :
    sympPerp C.space ⊓ LinearMap.ker (coordMap L) = C.space := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq (le_inf (space_le_perp C) (space_le_ker L))
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (sympPerp C.space)
    (LinearMap.ker (coordMap L))
  have htop : sympPerp C.space ⊔ LinearMap.ker (coordMap L) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : v = combMap L (coordMap L v) + (v - combMap L (coordMap L v)) := by abel
    rw [hv]
    refine Submodule.add_mem_sup (comb_mem L _) ?_
    rw [LinearMap.mem_ker, map_sub, coord_comb, sub_self]
  rw [htop, finrank_top, finrank_BVec (Q := Q), finrank_sympPerp] at h1
  have h2 := LinearMap.finrank_range_add_finrank_ker (coordMap L)
  have hrange : LinearMap.range (coordMap L) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro α
    exact ⟨combMap L α, coord_comb L α⟩
  have h3 : Module.finrank (ZMod 2) (Fin k ⊕ Fin k → ZMod 2) = 2 * k := by
    simp [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, two_mul]
  rw [hrange, finrank_top, h3, finrank_BVec (Q := Q)] at h2
  have h4 := C.finrank_add
  have h5 := Submodule.finrank_le (sympPerp C.space ⊓ LinearMap.ker (coordMap L))
  omega

lemma decomp {C : StabilizerCode Q k} (L : LogicalBasis C) (u : BVec Q)
    (hu : u ∈ sympPerp C.space) : u - combMap L (coordMap L u) ∈ C.space := by
  rw [← perp_inf_ker L]
  refine ⟨Submodule.sub_mem _ hu (comb_mem L _), ?_⟩
  change u - combMap L (coordMap L u) ∈ LinearMap.ker (coordMap L)
  rw [LinearMap.mem_ker, map_sub, coord_comb, sub_self]

/-! ### The logical action is symplectic -/

lemma logicalMat_mem {C : StabilizerCode Q k} (L : LogicalBasis C) (M : Sp Q)
    (hM : ∀ v ∈ sympPerp C.space, toBMat M *ᵥ v ∈ sympPerp C.space) :
    logicalMat L (toBMat M) ∈ Matrix.symplecticGroup (Fin k) (ZMod 2) := by
  rw [SymplecticGroup.mem_iff', J_eq_omega]
  ext b b'
  have hGe : ∀ a c, logicalMat L (toBMat M) a c =
      symp (toBMat M *ᵥ L.vec c) (L.vec (Sum.swap a)) := fun a c => rfl
  have lhs : ((logicalMat L (toBMat M))ᵀ * omegaMat (Fin k) * logicalMat L (toBMat M)) b b' =
      ∑ a, symp (toBMat M *ᵥ L.vec b) (L.vec a) * logicalMat L (toBMat M) a b' := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, omegaMat_apply]
    apply Finset.sum_congr rfl
    intro a _
    congr 1
    rw [Finset.sum_eq_single (Sum.swap a)]
    · simp [hGe, Sum.swap_swap]
    · intro c _ hc
      rw [if_neg, mul_zero]
      intro h
      apply hc
      rw [h, Sum.swap_swap]
    · simp
  rw [lhs]
  have hb : toBMat M *ᵥ L.vec b ∈ sympPerp C.space := hM _ (L.mem_perp b)
  have hb' : toBMat M *ᵥ L.vec b' ∈ sympPerp C.space := hM _ (L.mem_perp b')
  have hs := decomp L _ hb'
  have e1 : omegaMat (Fin k) b b' = symp (toBMat M *ᵥ L.vec b) (toBMat M *ᵥ L.vec b') := by
    rw [symp_mulVec, L.symp_vec]
  rw [e1]
  have e2 : symp (toBMat M *ᵥ L.vec b) (toBMat M *ᵥ L.vec b') =
      symp (toBMat M *ᵥ L.vec b) (combMap L (coordMap L (toBMat M *ᵥ L.vec b'))) +
      symp (toBMat M *ᵥ L.vec b)
        (toBMat M *ᵥ L.vec b' - combMap L (coordMap L (toBMat M *ᵥ L.vec b'))) := by
    rw [← symp_add_right, add_sub_cancel]
  have h0 : symp (toBMat M *ᵥ L.vec b)
      (toBMat M *ᵥ L.vec b' - combMap L (coordMap L (toBMat M *ᵥ L.vec b'))) = 0 := by
    rw [symp_comm]; exact (mem_sympPerp.1 hb) _ hs
  rw [e2, h0, add_zero, combMap_apply, symp_sum_right]
  apply Finset.sum_congr rfl
  intro a _
  rw [symp_smul_right, mul_comm, coordMap_apply]
  rfl

lemma coord_mul {C : StabilizerCode Q k} (L : LogicalBasis C) (M : BMat Q)
    (hM : ∀ v ∈ C.space, M *ᵥ v ∈ C.space) (u : BVec Q) (hu : u ∈ sympPerp C.space) :
    coordMap L (M *ᵥ u) = logicalMat L M *ᵥ coordMap L u := by
  have hs := decomp L u hu
  have hMu : M *ᵥ u = M *ᵥ combMap L (coordMap L u) + M *ᵥ (u - combMap L (coordMap L u)) := by
    rw [← Matrix.mulVec_add, add_sub_cancel]
  funext c
  rw [hMu, map_add, Pi.add_apply]
  have h0 : coordMap L (M *ᵥ (u - combMap L (coordMap L u))) c = 0 := by
    rw [coordMap_apply]
    exact (mem_sympPerp.1 (L.mem_perp _)) _ (hM _ hs)
  rw [h0, add_zero, coordMap_apply, combMap_apply, Matrix.mulVec_sum, symp_sum_left]
  simp only [Matrix.mulVec_smul, symp_smul_left]
  simp only [Matrix.mulVec, dotProduct, logicalMat, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro b _
  rw [coordMap_apply]
  ring

lemma mem_Sp_of_symp (M : BMat Q) (h : ∀ v w, symp (M *ᵥ v) (M *ᵥ w) = symp v w) :
    M ∈ Matrix.symplecticGroup Q (ZMod 2) := by
  rw [SymplecticGroup.mem_iff', J_eq_omega]
  ext p q
  have key := h (Pi.single p 1) (Pi.single q 1)
  simp only [symp_apply, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, ite_mul, one_mul, zero_mul] at key
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [← key]
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

end Reduction

lemma zmod2_add_self' : ∀ x : ZMod 2, x + x = 0 := by decide
lemma zmod2_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

lemma symp_single_inr (i : Q) (w : BVec Q) : symp (Pi.single (Sum.inr i) 1) w = w (Sum.inl i) := by
  rw [symp_sum]
  simp [Pi.single_apply]

lemma symp_single_inl (i : Q) (w : BVec Q) : symp (Pi.single (Sum.inl i) 1) w = w (Sum.inr i) := by
  rw [symp_sum]
  simp [Pi.single_apply]

/-! ### Part 1: the bound -/

section Bound

lemma card_GL2 : Nat.card (GL (Fin 2) (ZMod 2)) = 6 := by
  rw [Matrix.card_GL_field, ZMod.card]
  decide

lemma localMat_mem_Sp (V : Q → GL (Fin 2) (ZMod 2)) :
    localMat (fun i => (V i : Matrix (Fin 2) (Fin 2) (ZMod 2))) ∈ Matrix.symplecticGroup Q (ZMod 2) :=
  mem_Sp_of_symp _ (symp_localMat V)

/-- The code-preserving transversal gates. -/
def Gt {k : ℕ} (C : StabilizerCode Q k) : Subgroup (Q → GL (Fin 2) (ZMod 2)) where
  carrier := {V | Preserves C (localMat (fun i => (V i : Matrix (Fin 2) (Fin 2) (ZMod 2))))}
  mul_mem' := by
    intro V W hV hW
    simp only [Set.mem_setOf_eq, Preserves] at hV hW ⊢
    have : localMat (fun i => ((V * W) i : Matrix (Fin 2) (Fin 2) (ZMod 2))) =
        localMat (fun i => (V i : Matrix (Fin 2) (Fin 2) (ZMod 2))) *
          localMat (fun i => (W i : Matrix (Fin 2) (Fin 2) (ZMod 2))) := by
      rw [localMat_mul]
      rfl
    rw [this, Matrix.toLin'_mul, Submodule.map_comp, hW, hV]
  one_mem' := by
    simp only [Set.mem_setOf_eq, Preserves]
    have : localMat (fun i => ((1 : Q → GL (Fin 2) (ZMod 2)) i : Matrix (Fin 2) (Fin 2) (ZMod 2))) =
        1 := by
      simp only [Pi.one_apply, Units.val_one]
      exact localMat_one
    rw [this, Matrix.toLin'_one, Submodule.map_id]
  inv_mem' := by
    intro V hV
    simp only [Set.mem_setOf_eq, Preserves] at hV ⊢
    have hBA : localMat (fun i => ((V⁻¹) i : Matrix (Fin 2) (Fin 2) (ZMod 2))) *
        localMat (fun i => (V i : Matrix (Fin 2) (Fin 2) (ZMod 2))) = 1 := by
      rw [localMat_mul]
      simp only [Pi.inv_apply, Units.inv_mul]
      exact localMat_one
    conv_lhs => rw [← hV]
    rw [← Submodule.map_comp, ← Matrix.toLin'_mul, hBA, Matrix.toLin'_one, Submodule.map_id]

lemma preserves_mulVec {k : ℕ} {C : StabilizerCode Q k} {M : BMat Q} (h : Preserves C M) :
    ∀ v ∈ C.space, M *ᵥ v ∈ C.space := by
  intro v hv
  have : Matrix.toLin' M v ∈ C.space.map (Matrix.toLin' M) := Submodule.mem_map_of_mem hv
  rw [h] at this
  exact this

lemma preserves_perp {k : ℕ} {C : StabilizerCode Q k} (M : Sp Q) (h : Preserves C (toBMat M)) :
    ∀ v ∈ sympPerp C.space, toBMat M *ᵥ v ∈ sympPerp C.space := by
  intro v hv
  rw [mem_sympPerp] at hv ⊢
  intro u hu
  rw [← h] at hu
  obtain ⟨u', hu', rfl⟩ := Submodule.mem_map.1 hu
  rw [Matrix.toLin'_apply, symp_mulVec]
  exact hv u' hu'

lemma logicalMat_mul' {k : ℕ} {C : StabilizerCode Q k} (L : LogicalBasis C) (A B : BMat Q)
    (hA : ∀ v ∈ C.space, A *ᵥ v ∈ C.space)
    (hB : ∀ v ∈ sympPerp C.space, B *ᵥ v ∈ sympPerp C.space) :
    logicalMat L (A * B) = logicalMat L A * logicalMat L B := by
  ext a b
  have h1 : logicalMat L (A * B) a b = coordMap L (A *ᵥ (B *ᵥ L.vec b)) a := by
    simp only [logicalMat, Matrix.of_apply, coordMap_apply, Matrix.mulVec_mulVec]
  rw [h1, coord_mul L A hA _ (hB _ (L.mem_perp b))]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, coordMap_apply, logicalMat,
    Matrix.of_apply]

lemma logicalMat_one {k : ℕ} {C : StabilizerCode Q k} (L : LogicalBasis C) :
    logicalMat L 1 = 1 := by
  ext a b
  simp only [logicalMat, Matrix.of_apply, Matrix.one_mulVec, L.symp_vec, omegaMat_apply,
    Matrix.one_apply]
  by_cases h : a = b
  · subst h
    simp
  · rw [if_neg, if_neg h]
    intro h'
    have h'' := congrArg Sum.swap h'
    simp only [Sum.swap_swap] at h''
    exact h h''

/-- The logical action homomorphism on code-preserving transversal gates. -/
noncomputable def rho {k : ℕ} {C : StabilizerCode Q k} (L : LogicalBasis C) :
    Gt C →* Sp (Fin k) where
  toFun V := ⟨logicalMat L (localMat (fun i => (V.1 i : Matrix (Fin 2) (Fin 2) (ZMod 2)))),
    logicalMat_mem L ⟨_, localMat_mem_Sp V.1⟩ (preserves_perp ⟨_, localMat_mem_Sp V.1⟩ V.2)⟩
  map_one' := by
    apply Subtype.ext
    show logicalMat L (localMat (fun i =>
      (((1 : Gt C) : Q → GL (Fin 2) (ZMod 2)) i : Matrix (Fin 2) (Fin 2) (ZMod 2)))) = 1
    have : localMat (fun i =>
        (((1 : Gt C) : Q → GL (Fin 2) (ZMod 2)) i : Matrix (Fin 2) (Fin 2) (ZMod 2))) = 1 := by
      simp only [OneMemClass.coe_one, Pi.one_apply, Units.val_one]
      exact localMat_one
    rw [this, logicalMat_one]
  map_mul' := by
    intro V W
    apply Subtype.ext
    show logicalMat L (localMat (fun i =>
      (((V * W : Gt C) : Q → GL (Fin 2) (ZMod 2)) i : Matrix (Fin 2) (Fin 2) (ZMod 2)))) =
      logicalMat L (localMat (fun i => (V.1 i : Matrix (Fin 2) (Fin 2) (ZMod 2)))) *
      logicalMat L (localMat (fun i => (W.1 i : Matrix (Fin 2) (Fin 2) (ZMod 2))))
    have : localMat (fun i =>
        (((V * W : Gt C) : Q → GL (Fin 2) (ZMod 2)) i : Matrix (Fin 2) (Fin 2) (ZMod 2))) =
        localMat (fun i => (V.1 i : Matrix (Fin 2) (Fin 2) (ZMod 2))) *
          localMat (fun i => (W.1 i : Matrix (Fin 2) (Fin 2) (ZMod 2))) := by
      rw [localMat_mul]
      rfl
    rw [this, logicalMat_mul' L _ _ (preserves_mulVec V.2)
      (preserves_perp ⟨_, localMat_mem_Sp W.1⟩ W.2)]

lemma TransL_le_range {k : ℕ} {C : StabilizerCode Q k} (L : LogicalBasis C) :
    TransL L ≤ (rho L).range := by
  unfold TransL
  rw [Subgroup.closure_le]
  rintro g ⟨M, ⟨V, rfl⟩, hpres, hg⟩
  have hM : autMat 1 V = localMat (fun i => (V i : Matrix (Fin 2) (Fin 2) (ZMod 2))) := by
    rw [autMat, permMat_one, Matrix.one_mul]
  rw [hM] at hpres hg
  exact ⟨⟨V, hpres⟩, Subtype.ext hg.symm⟩

lemma card_TransL_dvd {k : ℕ} {C : StabilizerCode Q k} (L : LogicalBasis C) :
    Nat.card (TransL L) ∣ 6 ^ Fintype.card Q := by
  have h1 := Subgroup.card_dvd_of_le (TransL_le_range L)
  have h2 : Nat.card (rho L).range ∣ Nat.card (Gt C) := Subgroup.card_range_dvd (rho L)
  have h3 : Nat.card (Gt C) ∣ Nat.card (Q → GL (Fin 2) (ZMod 2)) :=
    Subgroup.card_subgroup_dvd_card _
  have h4 : Nat.card (Q → GL (Fin 2) (ZMod 2)) = 6 ^ Fintype.card Q := by
    rw [Nat.card_fun, card_GL2, Nat.card_eq_fintype_card]
  rw [h4] at h3
  exact h1.trans (h2.trans h3)

end Bound

section UFacts

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma Zlag_perp (w : BVec ι) (hw : ∀ z ∈ Zlag ι, symp w z = 0) : w ∈ Zlag ι := by
  intro i
  have h := hw (Pi.single (Sum.inr i) 1) (by intro j; simp)
  rw [symp_comm, symp_single_inr] at h
  exact h

lemma U_fix (g : Sp ι) (hg : g ∈ U ι) : ∀ z ∈ Zlag ι, toBMat g *ᵥ z = z :=
  fun z hz => (mem_fixingSubgroup_iff (Sp ι)).1 hg z hz

lemma U_sq (g : Sp ι) (hg : g ∈ U ι) : g ^ 2 = 1 := by
  have hfix := U_fix g hg
  have hd : ∀ v, toBMat g *ᵥ v - v ∈ Zlag ι := by
    intro v
    apply Zlag_perp
    intro z hz
    have h1 : symp (toBMat g *ᵥ v) z = symp v z := by
      conv_lhs => rw [← hfix z hz]
      exact symp_mulVec g v z
    have : toBMat g *ᵥ v - v = toBMat g *ᵥ v + (-1 : ZMod 2) • v := by
      rw [neg_one_smul, sub_eq_add_neg]
    rw [this, symp_add_left, symp_smul_left, h1]
    ring
  apply Subtype.ext
  rw [pow_two]
  show toBMat g * toBMat g = 1
  rw [Matrix.ext_iff_mulVec]
  intro v
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
  set d := toBMat g *ᵥ v - v with hd_def
  have hgv : toBMat g *ᵥ v = v + d := by rw [hd_def]; abel
  rw [hgv, Matrix.mulVec_add, hgv, hfix d (hd v), add_assoc]
  have : d + d = 0 := by
    funext p
    exact zmod2_add_self' _
  rw [this, add_zero]

lemma U_pgroup : IsPGroup 2 (U ι) := by
  intro g
  refine ⟨1, ?_⟩
  apply Subtype.ext
  simp only [pow_one, Subgroup.coe_pow, OneMemClass.coe_one]
  exact U_sq g.1 g.2

lemma U_entries (g : Sp ι) (hg : g ∈ U ι) :
    (∀ p j, toBMat g p (Sum.inr j) = if p = Sum.inr j then 1 else 0) ∧
    (∀ i j, toBMat g (Sum.inl i) (Sum.inl j) = if i = j then 1 else 0) ∧
    (∀ i j, toBMat g (Sum.inr i) (Sum.inl j) = toBMat g (Sum.inr j) (Sum.inl i)) := by
  have hfix := U_fix g hg
  have hcol : ∀ j, toBMat g *ᵥ Pi.single (Sum.inr j) 1 = Pi.single (Sum.inr j) 1 :=
    fun j => hfix _ (by intro i; simp)
  have h1 : ∀ p j, toBMat g p (Sum.inr j) = if p = Sum.inr j then 1 else 0 := by
    intro p j
    have := congrFun (hcol j) p
    rw [Matrix.mulVec_single_one] at this
    rw [Pi.single_apply] at this
    exact this
  have h2 : ∀ i j, toBMat g (Sum.inl i) (Sum.inl j) = if i = j then 1 else 0 := by
    intro i j
    have h := symp_mulVec g (Pi.single (Sum.inr i) 1) (Pi.single (Sum.inl j) 1)
    rw [hcol i, Matrix.mulVec_single_one, symp_single_inr, symp_single_inr] at h
    rw [Matrix.col_apply] at h
    rw [h, Pi.single_apply]
    simp
  refine ⟨h1, h2, ?_⟩
  intro i j
  have h := symp_mulVec g (Pi.single (Sum.inl i) 1) (Pi.single (Sum.inl j) 1)
  rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one, symp_single_inl] at h
  rw [symp_sum] at h
  simp only [Matrix.col_apply, h2, Pi.single_apply, Sum.inr.injEq, reduceCtorEq, if_false] at h
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
  -- h : B i j + B j i = 0
  rcases zmod2_cases (toBMat g (Sum.inr i) (Sum.inl j)) with h' | h' <;>
    rcases zmod2_cases (toBMat g (Sum.inr j) (Sum.inl i)) with h'' | h'' <;>
    simp_all

lemma card_sym2_fin (k : ℕ) : Fintype.card (Sym2 (Fin k)) = k * (k + 1) / 2 := by
  rw [Sym2.card, Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

/-- The symmetric-matrix elements `[[I, 0], [S, I]]` of `U`. -/
def uOf {k : ℕ} (f : Sym2 (Fin k) → ZMod 2) : BMat (Fin k) :=
  Matrix.fromBlocks 1 0 (Matrix.of fun i j => f s(i, j)) 1

lemma uOf_mem {k : ℕ} (f : Sym2 (Fin k) → ZMod 2) :
    uOf f ∈ Matrix.symplecticGroup (Fin k) (ZMod 2) := by
  rw [SymplecticGroup.mem_iff, J_eq_omega, uOf, omegaMat]
  simp only [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.transpose_one,
    Matrix.transpose_zero, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
    add_zero, zero_add]
  congr 1
  ext i j
  simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.zero_apply]
  rw [Sym2.eq_swap]
  exact zmod2_add_self' _

lemma card_U_ge (k : ℕ) : 2 ^ (k * (k + 1) / 2) ≤ Nat.card (U (Fin k)) := by
  have hinj : Function.Injective (fun f : Sym2 (Fin k) → ZMod 2 =>
      (⟨⟨uOf f, uOf_mem f⟩, by
        rw [U, mem_fixingSubgroup_iff]
        intro z hz
        show uOf f *ᵥ z = z
        funext p
        rcases p with i | i
        · simp only [uOf, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
            Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
          simp [hz _, Matrix.one_apply]
        · simp only [uOf, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
            Matrix.fromBlocks_apply₂₂]
          simp [hz _, Matrix.one_apply]⟩ : U (Fin k))) := by
    intro f f' h
    have h' : uOf f = uOf f' := congrArg (fun x : U (Fin k) => (x.1 : BMat (Fin k))) h
    funext s
    induction s using Sym2.ind with
    | h i j =>
      have := congrFun (congrFun h' (Sum.inr i)) (Sum.inl j)
      simpa [uOf] using this
  have := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Sym2 (Fin k)), card_sym2_fin,
    Nat.card_zmod] at this
  exact this

end UFacts

theorem bound {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ} (C : StabilizerCode Q k)
    (L : LogicalBasis C) (h : ConjLE ⊤ (U (Fin k)) (TransL L)) :
    k * (k + 1) / 2 ≤ Fintype.card Q := by
  obtain ⟨r, -, hr⟩ := h
  have h1 : Nat.card (U (Fin k)) ∣ Nat.card (TransL L) := by
    have := Subgroup.card_dvd_of_le hr
    rwa [← Nat.card_congr (Subgroup.equivSMul (MulAut.conj r) (U (Fin k))).toEquiv] at this
  have h2 := h1.trans (card_TransL_dvd L)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨n, hn⟩ := (IsPGroup.iff_card).1 (U_pgroup (ι := Fin k))
  rw [hn] at h2
  have h3 : 2 ^ n ∣ 2 ^ Fintype.card Q := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, mul_pow] at h2
    exact (Nat.Coprime.dvd_of_dvd_mul_right
      (Nat.Coprime.pow _ _ (by norm_num : Nat.Coprime 2 3)) h2)
  have h4 : n ≤ Fintype.card Q := (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 h3
  have h5 := card_U_ge k
  rw [hn] at h5
  have h6 : k * (k + 1) / 2 ≤ n := (Nat.pow_le_pow_iff_right (by norm_num)).1 h5
  omega


/-! ### Part 2: the construction on `k (k + 1) / 2` qubits -/

section Construction

variable {k : ℕ} (e : Q ≃ Sym2 (Fin k))

/-- `al q i = 1` iff the logical qubit `i` belongs to the pair `e q`. -/
def al (q : Q) (i : Fin k) : ZMod 2 := if i ∈ e q then 1 else 0

/-- The physical qubit of the diagonal pair `{i, i}`. -/
def qd (i : Fin k) : Q := e.symm s(i, i)

lemma al_qd (i j : Fin k) : al e (qd e i) j = if j = i then 1 else 0 := by
  simp [al, qd]

/-- The syndrome map `z ↦ (∑_q al q i z_q)_i`. -/
def Tmap : (Q → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2) where
  toFun z i := ∑ q, al e q i * z q
  map_add' a b := by
    funext i
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c a := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    ring

lemma Tmap_apply (z : Q → ZMod 2) (i : Fin k) : Tmap e z i = ∑ q, al e q i * z q := rfl

/-- `z ↦ (0 | z)`. -/
def izMap : (Q → ZMod 2) →ₗ[ZMod 2] BVec Q where
  toFun z := Sum.elim (0 : Q → ZMod 2) z
  map_add' a b := by
    funext p
    cases p <;> simp
  map_smul' c a := by
    funext p
    cases p <;> simp

omit [Fintype Q] [DecidableEq Q] in
lemma izMap_apply (z : Q → ZMod 2) : izMap z = Sum.elim (0 : Q → ZMod 2) z := rfl

omit [Fintype Q] [DecidableEq Q] in
lemma izMap_injective : Function.Injective (izMap (Q := Q)) := by
  intro a b h
  funext q
  exact congrFun h (Sum.inr q)

lemma Tmap_single (i : Fin k) : Tmap e (Pi.single (qd e i) 1) = Pi.single i 1 := by
  funext j
  rw [Tmap_apply]
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, al_qd]

lemma Tmap_surj : Function.Surjective (Tmap e) := by
  intro y
  refine ⟨∑ i, y i • Pi.single (qd e i) 1, ?_⟩
  rw [map_sum]
  simp only [map_smul, Tmap_single]
  funext j
  simp [Finset.sum_apply, Pi.single_apply]

/-- The code with Z-stabilizers `{(0 | z) : Tmap z = 0}`. -/
def codeK (hk : 1 ≤ k) : StabilizerCode Q k where
  space := (LinearMap.ker (Tmap e)).map izMap
  isotropic := by
    rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩
    rw [symp_sum]
    apply Finset.sum_eq_zero
    intro i _
    simp [izMap_apply]
  finrank_add := by
    have h1 : Module.finrank (ZMod 2) ((LinearMap.ker (Tmap e)).map izMap) =
        Module.finrank (ZMod 2) (LinearMap.ker (Tmap e)) :=
      (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ izMap_injective _)).symm
    have h2 := LinearMap.finrank_range_add_finrank_ker (Tmap e)
    rw [LinearMap.range_eq_top.mpr (Tmap_surj e), finrank_top, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h2
    rw [h1]
    omega
  one_le_k := hk

lemma mem_codeK {hk : 1 ≤ k} {v : BVec Q} :
    v ∈ (codeK e hk).space ↔ ∃ z, Tmap e z = 0 ∧ izMap z = v := by
  show v ∈ (LinearMap.ker (Tmap e)).map izMap ↔ _
  rw [Submodule.mem_map]
  simp only [LinearMap.mem_ker]

/-- The logical basis: `X̄_i = (al · i | 0)`, `Z̄_i = (0 | e_{qd i})`. -/
def vecK : Fin k ⊕ Fin k → BVec Q
  | Sum.inl i => Sum.elim (fun q => al e q i) 0
  | Sum.inr i => Sum.elim 0 (Pi.single (qd e i) 1)

lemma symp_elim (x1 z1 x2 z2 : Q → ZMod 2) :
    symp (Sum.elim x1 z1 : BVec Q) (Sum.elim x2 z2) = ∑ q, (x1 q * z2 q + z1 q * x2 q) := by
  rw [symp_sum]
  rfl

lemma sum_al_single (i j : Fin k) :
    ∑ q, al e q i * (Pi.single (qd e j) (1 : ZMod 2) : Q → ZMod 2) q = if i = j then 1 else 0 := by
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, al_qd]

lemma sum_single_al (i j : Fin k) :
    ∑ q, (Pi.single (qd e j) (1 : ZMod 2) : Q → ZMod 2) q * al e q i = if i = j then 1 else 0 := by
  rw [← sum_al_single e i j]
  apply Finset.sum_congr rfl
  intro q _
  ring

def basisK (hk : 1 ≤ k) : LogicalBasis (codeK e hk) where
  vec := vecK e
  mem_perp a := by
    rw [mem_sympPerp]
    intro u hu
    obtain ⟨z, hz, rfl⟩ := (mem_codeK e).1 hu
    rcases a with i | i
    · show symp (Sum.elim 0 z : BVec Q) (Sum.elim (fun q => al e q i) 0) = 0
      rw [symp_elim]
      have h := congrFun hz i
      rw [Tmap_apply] at h
      simp only [Pi.zero_apply, zero_add, mul_zero] at h ⊢
      rw [← h]
      apply Finset.sum_congr rfl
      intro q _
      ring
    · show symp (Sum.elim 0 z : BVec Q) (Sum.elim 0 (Pi.single (qd e i) 1)) = 0
      rw [symp_elim]
      simp
  symp_vec a b := by
    rcases a with i | i <;> rcases b with j | j
    · show symp (Sum.elim (fun q => al e q i) 0 : BVec Q) (Sum.elim (fun q => al e q j) 0) = _
      rw [symp_elim, omegaMat_apply]
      simp
    · show symp (Sum.elim (fun q => al e q i) 0 : BVec Q) (Sum.elim 0 (Pi.single (qd e j) 1)) = _
      rw [symp_elim, omegaMat_apply]
      simp only [Pi.zero_apply, mul_zero, add_zero, sum_al_single, Sum.swap_inl, Sum.inr.injEq]
      by_cases h : i = j
      · subst h; simp
      · rw [if_neg h, if_neg (Ne.symm h)]
    · show symp (Sum.elim 0 (Pi.single (qd e i) 1) : BVec Q) (Sum.elim (fun q => al e q j) 0) = _
      rw [symp_elim, omegaMat_apply]
      simp only [Pi.zero_apply, zero_mul, zero_add, sum_single_al, Sum.swap_inr, Sum.inl.injEq]
    · show symp (Sum.elim 0 (Pi.single (qd e i) 1) : BVec Q) (Sum.elim 0 (Pi.single (qd e j) 1)) = _
      rw [symp_elim, omegaMat_apply]
      simp

lemma distance_K (hk : 1 ≤ k) : distance (codeK e hk) = 1 := by
  set i0 : Fin k := ⟨0, hk⟩
  have hmem : 1 ∈ {w | ∃ v ∈ sympPerp (codeK e hk).space, v ∉ (codeK e hk).space ∧
      weight v = w} := by
    refine ⟨vecK e (Sum.inr i0), (basisK e hk).mem_perp (Sum.inr i0), ?_, ?_⟩
    · intro hv
      have h1 := (mem_sympPerp.1 ((basisK e hk).mem_perp (Sum.inl i0))) _ hv
      change symp (vecK e (Sum.inr i0)) (vecK e (Sum.inl i0)) = 0 at h1
      have h2 := (basisK e hk).symp_vec (Sum.inr i0) (Sum.inl i0)
      change symp (vecK e (Sum.inr i0)) (vecK e (Sum.inl i0)) = _ at h2
      rw [h1, omegaMat_apply] at h2
      simp at h2
    · unfold weight bsupp
      rw [Finset.card_eq_one]
      refine ⟨qd e i0, ?_⟩
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      show (Sum.elim (0 : Q → ZMod 2) (Pi.single (qd e i0) (1 : ZMod 2)) (Sum.inl q)) ≠ 0 ∨
        (Sum.elim (0 : Q → ZMod 2) (Pi.single (qd e i0) (1 : ZMod 2)) (Sum.inr q)) ≠ 0 ↔
          q = qd e i0
      simp [Pi.single_apply]
  have h0 : 0 ∉ {w | ∃ v ∈ sympPerp (codeK e hk).space, v ∉ (codeK e hk).space ∧
      weight v = w} := by
    rintro ⟨v, -, hv, hw⟩
    apply hv
    have hv0 : v = 0 := by
      unfold weight bsupp at hw
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hw
      funext p
      rcases p with q | q
      · have := hw (Finset.mem_univ q)
        push Not at this
        exact this.1
      · have := hw (Finset.mem_univ q)
        push Not at this
        exact this.2
    rw [hv0]
    exact Submodule.zero_mem _
  unfold distance
  apply le_antisymm (Nat.sInf_le hmem)
  rw [Nat.one_le_iff_ne_zero]
  intro hzero
  apply h0
  rw [← hzero]
  exact Nat.sInf_mem ⟨1, hmem⟩

/-! #### The transversal phase gates -/

def sMatC (c : ZMod 2) : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![1, 0; c, 1]

lemma sMatC_mul (c : ZMod 2) : sMatC c * sMatC c = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sMatC, Matrix.mul_apply, Fin.sum_univ_two, zmod2_add_self']

def sGate (c : ZMod 2) : GL (Fin 2) (ZMod 2) := ⟨sMatC c, sMatC c, sMatC_mul c, sMatC_mul c⟩

lemma lmS_inl (c : Q → ZMod 2) (v : BVec Q) (q : Q) :
    (localMat (fun i => ((sGate (c i) : GL (Fin 2) (ZMod 2)) : Matrix (Fin 2) (Fin 2) (ZMod 2))) *ᵥ
      v) (Sum.inl q) = v (Sum.inl q) := by
  rw [localMat_mulVec_inl]
  simp [sGate, sMatC]

lemma lmS_inr (c : Q → ZMod 2) (v : BVec Q) (q : Q) :
    (localMat (fun i => ((sGate (c i) : GL (Fin 2) (ZMod 2)) : Matrix (Fin 2) (Fin 2) (ZMod 2))) *ᵥ
      v) (Sum.inr q) = c q * v (Sum.inl q) + v (Sum.inr q) := by
  rw [localMat_mulVec_inr]
  simp [sGate, sMatC]

lemma autMat_S (c : Q → ZMod 2) :
    autMat 1 (fun q => sGate (c q)) =
      localMat (fun i => ((sGate (c i) : GL (Fin 2) (ZMod 2)) : Matrix (Fin 2) (Fin 2) (ZMod 2))) := by
  rw [autMat, permMat_one, Matrix.one_mul]

lemma pres_S (hk : 1 ≤ k) (c : Q → ZMod 2) :
    Preserves (codeK e hk) (autMat 1 (fun q => sGate (c q))) := by
  have hfix : ∀ z : Q → ZMod 2, autMat 1 (fun q => sGate (c q)) *ᵥ izMap z = izMap z := by
    intro z
    rw [autMat_S]
    funext p
    rcases p with q | q
    · rw [lmS_inl]
    · rw [lmS_inr]
      simp [izMap_apply]
  apply le_antisymm
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨z, hz, rfl⟩ := (mem_codeK e).1 hv
    rw [Matrix.toLin'_apply, hfix]
    exact (mem_codeK e).2 ⟨z, hz, rfl⟩
  · intro v hv
    obtain ⟨z, hz, rfl⟩ := (mem_codeK e).1 hv
    exact ⟨izMap z, hv, by rw [Matrix.toLin'_apply, hfix]⟩

lemma sum_sym2_mem (i : Fin k) (f : Sym2 (Fin k) → ZMod 2) :
    ∑ s, (if i ∈ s then f s else 0) = ∑ l, f s(i, l) := by
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_nbij (fun l => s(i, l))
  · intro l _
    simp
  · intro l _ l' _ h
    exact Sym2.congr_right.mp h
  · intro s hs
    have hs' : i ∈ s := by simpa using hs
    obtain ⟨l, rfl⟩ := Sym2.mem_iff_exists.mp hs'
    exact ⟨l, by simp, rfl⟩
  · intro l _
    rfl

omit [DecidableEq Q] in
lemma exists_c (B : Matrix (Fin k) (Fin k) (ZMod 2)) (hB : ∀ i j, B i j = B j i) :
    ∃ c : Q → ZMod 2, ∀ i j, ∑ q, c q * al e q i * al e q j = B i j := by
  let F : Sym2 (Fin k) → ZMod 2 := Sym2.lift
    ⟨fun i j => if i = j then B i i + ∑ l ∈ Finset.univ.erase i, B i l else B i j, by
      intro a b
      dsimp only
      by_cases h : a = b
      · subst h; rfl
      · rw [if_neg h, if_neg (Ne.symm h), hB]⟩
  have hF : ∀ i j, F s(i, j) = if i = j then B i i + ∑ l ∈ Finset.univ.erase i, B i l else B i j :=
    fun i j => rfl
  refine ⟨fun q => F (e q), fun i j => ?_⟩
  have hre : ∑ q, F (e q) * al e q i * al e q j =
      ∑ s, F s * (if i ∈ s then 1 else 0) * (if j ∈ s then 1 else 0) :=
    Equiv.sum_comp e (fun s => F s * (if i ∈ s then 1 else 0) * (if j ∈ s then 1 else 0))
  rw [hre]
  by_cases hij : i = j
  · subst hij
    have : ∀ s : Sym2 (Fin k), F s * (if i ∈ s then (1 : ZMod 2) else 0) *
        (if i ∈ s then 1 else 0) = if i ∈ s then F s else 0 := by
      intro s
      by_cases h : i ∈ s <;> simp [h]
    simp only [this]
    rw [sum_sym2_mem, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hF, if_pos rfl]
    have hrest : ∑ l ∈ Finset.univ.erase i, F s(i, l) = ∑ l ∈ Finset.univ.erase i, B i l := by
      apply Finset.sum_congr rfl
      intro l hl
      rw [hF, if_neg (Ne.symm (Finset.ne_of_mem_erase hl))]
    rw [hrest, add_assoc, zmod2_add_self', add_zero]
  · have : ∀ s : Sym2 (Fin k), F s * (if i ∈ s then (1 : ZMod 2) else 0) *
        (if j ∈ s then 1 else 0) = if s = s(i, j) then F s else 0 := by
      intro s
      by_cases h : s = s(i, j)
      · subst h; simp
      · rw [if_neg h]
        have : ¬ (i ∈ s ∧ j ∈ s) := fun h' => h ((Sym2.mem_and_mem_iff hij).1 h')
        by_cases hi : i ∈ s
        · have hj : j ∉ s := fun hj => this ⟨hi, hj⟩
          simp [hi, hj]
        · simp [hi]
    simp only [this]
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _), hF, if_neg hij]

lemma U_le_TransL (hk : 1 ≤ k) : U (Fin k) ≤ TransL (basisK e hk) := by
  intro g hg
  obtain ⟨h1, h2, h3⟩ := U_entries g hg
  obtain ⟨c, hc⟩ := exists_c e (fun i j => toBMat g (Sum.inr i) (Sum.inl j)) h3
  apply Subgroup.subset_closure
  refine ⟨autMat 1 (fun q => sGate (c q)), ⟨_, rfl⟩, pres_S e hk c, ?_⟩
  have hvl : ∀ j, autMat 1 (fun q => sGate (c q)) *ᵥ vecK e (Sum.inl j) =
      Sum.elim (fun q => al e q j) (fun q => c q * al e q j) := by
    intro j
    rw [autMat_S]
    funext p
    rcases p with q | q
    · rw [lmS_inl]
      rfl
    · rw [lmS_inr]
      show c q * al e q j + 0 = c q * al e q j
      rw [add_zero]
  have hvr : ∀ j, autMat 1 (fun q => sGate (c q)) *ᵥ vecK e (Sum.inr j) = vecK e (Sum.inr j) := by
    intro j
    rw [autMat_S]
    funext p
    rcases p with q | q
    · rw [lmS_inl]
    · rw [lmS_inr]
      show c q * 0 + _ = _
      rw [mul_zero, zero_add]
  ext a b
  show toBMat g a b = symp (autMat 1 (fun q => sGate (c q)) *ᵥ vecK e b) (vecK e (Sum.swap a))
  rcases a with i | i <;> rcases b with j | j
  · rw [hvl, h2]
    show _ = symp (Sum.elim (fun q => al e q j) (fun q => c q * al e q j) : BVec Q)
      (Sum.elim 0 (Pi.single (qd e i) 1))
    rw [symp_elim]
    simp only [Pi.zero_apply, mul_zero, add_zero, sum_al_single]
    by_cases h : i = j
    · subst h; simp
    · rw [if_neg h, if_neg (Ne.symm h)]
  · rw [hvr, h1]
    show _ = symp (Sum.elim 0 (Pi.single (qd e j) 1) : BVec Q) (Sum.elim 0 (Pi.single (qd e i) 1))
    rw [symp_elim]
    simp
  · rw [hvl]
    show _ = symp (Sum.elim (fun q => al e q j) (fun q => c q * al e q j) : BVec Q)
      (Sum.elim (fun q => al e q i) 0)
    rw [symp_elim, ← hc i j]
    simp only [Pi.zero_apply, mul_zero, zero_add]
    apply Finset.sum_congr rfl
    intro q _
    ring
  · rw [hvr, h1]
    show _ = symp (Sum.elim 0 (Pi.single (qd e j) 1) : BVec Q) (Sum.elim (fun q => al e q i) 0)
    rw [symp_elim]
    simp only [Pi.zero_apply, zero_mul, zero_add, sum_single_al, Sum.inr.injEq]

end Construction

theorem construction (k : ℕ) (hk : 1 ≤ k) :
    ∃ (C : StabilizerCode (Fin (k * (k + 1) / 2)) k) (L : LogicalBasis C),
      distance C = 1 ∧ ConjLE ⊤ (U (Fin k)) (TransL L) := by
  have hcard : Fintype.card (Fin (k * (k + 1) / 2)) = Fintype.card (Sym2 (Fin k)) := by
    rw [Fintype.card_fin, card_sym2_fin]
  let e : Fin (k * (k + 1) / 2) ≃ Sym2 (Fin k) := Fintype.equivOfCardEq hcard
  refine ⟨codeK e hk, basisK e hk, distance_K e hk, 1, Subgroup.mem_top _, ?_⟩
  rw [map_one, one_smul]
  exact U_le_TransL e hk

end P2M_397adf9e

open P2M_397adf9e

theorem solution :
    (∀ {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ} (C : StabilizerCode Q k)
      (L : LogicalBasis C), ConjLE ⊤ (U (Fin k)) (TransL L) → k * (k + 1) / 2 ≤ Fintype.card Q) ∧
    ∀ k : ℕ, 1 ≤ k → ∃ (C : StabilizerCode (Fin (k * (k + 1) / 2)) k) (L : LogicalBasis C),
      distance C = 1 ∧ ConjLE ⊤ (U (Fin k)) (TransL L) := by
  exact ⟨fun C L h => bound C L h, construction⟩
