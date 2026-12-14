-- Prove2me | solution 1 for AutLimits.lemma_14
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:50:57.106069+00:00
-- url     : https://prove2.me/submissions/6f512aaf-1801-4831-b99d-f670060e0946

import Mathlib
import Definitions.hex_17.hex_2a.Def_AutLimits_Codes

set_option autoImplicit false

open Matrix Pointwise

open AutLimits

set_option linter.unusedSectionVars false

namespace P2M_2af4a3ba

variable {Q : Type} [Fintype Q] [DecidableEq Q]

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

/-! ### Local Clifford deformations -/

@[simp] lemma qubitOf_inl' (i : Q) : qubitOf (Sum.inl i : Q ⊕ Q) = i := rfl
@[simp] lemma qubitOf_inr' (i : Q) : qubitOf (Sum.inr i : Q ⊕ Q) = i := rfl
@[simp] lemma bitType_inl' (i : Q) : bitType (Sum.inl i : Q ⊕ Q) = 0 := rfl
@[simp] lemma bitType_inr' (i : Q) : bitType (Sum.inr i : Q ⊕ Q) = 1 := rfl

lemma sum_ite_helper (a b : Q) (x : ZMod 2) (y : Q → ZMod 2) :
    (∑ c, (if a = c then x else 0) * (if c = b then y c else 0)) =
      if a = b then x * y a else 0 := by
  rw [Finset.sum_eq_single a]
  · by_cases h : a = b <;> simp [h]
  · intro c _ hc
    simp [Ne.symm hc]
  · simp

lemma lm_ll (V : Q → Matrix (Fin 2) (Fin 2) (ZMod 2)) (a b : Q) :
    localMat V (Sum.inl a) (Sum.inl b) = if a = b then V a 0 0 else 0 := rfl
lemma lm_lr (V : Q → Matrix (Fin 2) (Fin 2) (ZMod 2)) (a b : Q) :
    localMat V (Sum.inl a) (Sum.inr b) = if a = b then V a 0 1 else 0 := rfl
lemma lm_rl (V : Q → Matrix (Fin 2) (Fin 2) (ZMod 2)) (a b : Q) :
    localMat V (Sum.inr a) (Sum.inl b) = if a = b then V a 1 0 else 0 := rfl
lemma lm_rr (V : Q → Matrix (Fin 2) (Fin 2) (ZMod 2)) (a b : Q) :
    localMat V (Sum.inr a) (Sum.inr b) = if a = b then V a 1 1 else 0 := rfl

lemma localMat_mul (V W : Q → Matrix (Fin 2) (Fin 2) (ZMod 2)) :
    localMat V * localMat W = localMat (fun i => V i * W i) := by
  ext p q
  cases p <;> cases q <;>
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type, lm_ll, lm_lr, lm_rl, lm_rr]
    rw [sum_ite_helper, sum_ite_helper]
    split_ifs with h
    · subst h
      simp [Fin.sum_univ_two]
    · simp

lemma localMat_one : localMat (fun _ : Q => (1 : Matrix (Fin 2) (Fin 2) (ZMod 2))) = 1 := by
  ext p q
  cases p <;> cases q <;>
  · simp only [lm_ll, lm_lr, lm_rl, lm_rr]
    split_ifs with h <;> simp [h, Matrix.one_apply]

lemma lm_mulVec_inl (V : Q → Matrix (Fin 2) (Fin 2) (ZMod 2)) (v : BVec Q) (a : Q) :
    (localMat V *ᵥ v) (Sum.inl a) = V a 0 0 * v (Sum.inl a) + V a 0 1 * v (Sum.inr a) := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, lm_ll, lm_lr, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq, Finset.sum_ite_eq]
  simp

lemma lm_mulVec_inr (V : Q → Matrix (Fin 2) (Fin 2) (ZMod 2)) (v : BVec Q) (a : Q) :
    (localMat V *ᵥ v) (Sum.inr a) = V a 1 0 * v (Sum.inl a) + V a 1 1 * v (Sum.inr a) := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, lm_rl, lm_rr, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq, Finset.sum_ite_eq]
  simp

lemma zmod2_eq_one_of_ne_zero : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide

lemma localMat_symp (V : Q → GL (Fin 2) (ZMod 2)) (v w : BVec Q) :
    symp (localMat (fun i => (V i : Matrix (Fin 2) (Fin 2) (ZMod 2))) *ᵥ v)
      (localMat (fun i => (V i : Matrix (Fin 2) (Fin 2) (ZMod 2))) *ᵥ w) = symp v w := by
  rw [symp_eq, symp_eq]
  simp only [dotProduct, xPart, zPart, lm_mulVec_inl, lm_mulVec_inr, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hdet : (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)).det = 1 :=
    zmod2_eq_one_of_ne_zero _ (Matrix.isUnits_det_units (V i)).ne_zero
  rw [Matrix.det_fin_two] at hdet
  have h2 : (2 : ZMod 2) = 0 := rfl
  set a := (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0
  set c := (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 1
  set b := (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 0
  set d := (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 1
  set x := v (Sum.inl i)
  set z := v (Sum.inr i)
  set x' := w (Sum.inl i)
  set z' := w (Sum.inr i)
  linear_combination (x * z' + z * x') * hdet +
    (a * b * x * x' + c * d * z * z' + b * c * (x * z' + z * x')) * h2

/-- The deformed code `D C`. -/
def deformCode (C : StabilizerCode Q k) (D D' : BMat Q) (h1 : D' * D = 1) (h2 : D * D' = 1)
    (hsymp : ∀ v w, symp (D *ᵥ v) (D *ᵥ w) = symp v w) : StabilizerCode Q k where
  space := C.space.map (Matrix.toLin' D)
  isotropic := by
    intro u' hu' v' hv'
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.1 hu'
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.1 hv'
    simp only [Matrix.toLin'_apply]
    rw [hsymp]; exact C.isotropic u hu v hv
  finrank_add := by
    have : Module.finrank (ZMod 2) (C.space.map (Matrix.toLin' D)) =
        Module.finrank (ZMod 2) C.space := by
      let e : BVec Q ≃ₗ[ZMod 2] BVec Q := LinearEquiv.ofLinearMap (Matrix.toLin' D)
        (Matrix.toLin' D') (by rw [← Matrix.toLin'_mul, h2, Matrix.toLin'_one])
        (by rw [← Matrix.toLin'_mul, h1, Matrix.toLin'_one])
      exact LinearEquiv.finrank_map_eq e C.space
    rw [this]; exact C.finrank_add
  one_le_k := C.one_le_k

/-- The transported logical basis `D L`. -/
def deformBasis {C : StabilizerCode Q k} (L : LogicalBasis C) (D D' : BMat Q) (h1 : D' * D = 1)
    (h2 : D * D' = 1) (hsymp : ∀ v w, symp (D *ᵥ v) (D *ᵥ w) = symp v w) :
    LogicalBasis (deformCode C D D' h1 h2 hsymp) where
  vec a := D *ᵥ L.vec a
  mem_perp a := by
    rw [mem_sympPerp]
    intro u' hu'
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.1 hu'
    simp only [Matrix.toLin'_apply]
    rw [hsymp]
    exact (mem_sympPerp.1 (L.mem_perp a)) u hu
  symp_vec a b := by rw [hsymp]; exact L.symp_vec a b

lemma map_eq_of_smul {C : StabilizerCode Q k} (M : Sp Q)
    (h : M • (C.space : Set (BVec Q)) = C.space) :
    C.space.map (Matrix.toLin' (toBMat M)) = C.space := by
  apply SetLike.coe_injective
  rw [Submodule.map_coe]
  have : (⇑(Matrix.toLin' (toBMat M)) '' (C.space : Set (BVec Q))) =
      M • (C.space : Set (BVec Q)) := by
    rw [← Set.image_smul]
    rfl
  rw [this, h]

end P2M_2af4a3ba

open P2M_2af4a3ba

theorem solution {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ} (C C' : StabilizerCode Q k)
    (M : Sp Q) (hM : M • (C.space : Set (BVec Q)) = C'.space) :
    (∀ v ∈ sympPerp C.space, M • v ∈ sympPerp C'.space) ∧ (∀ v ∈ C.space, M • v ∈ C'.space) ∧
    (∀ w ∈ sympPerp C'.space, ∃ v ∈ sympPerp C.space, M • v - w ∈ C'.space) ∧
    (∀ v ∈ sympPerp C.space, M • v ∈ C'.space → v ∈ C.space) ∧
    (∀ v w : BVec Q, symp (M • v) (M • w) = symp v w) ∧
    (C' = C → ∀ L : LogicalBasis C, ∃ g : Sp (Fin k), toBMat g = logicalMat L (toBMat M)) ∧
    (C' = C → ∀ L : LogicalBasis C, ∀ V : Q → GL (Fin 2) (ZMod 2),
      let D := localMat (fun i => (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)))
      (D * toBMat M * D⁻¹) * D = D * toBMat M ∧
      ∃ (CD : StabilizerCode Q k) (LD : LogicalBasis CD),
        CD.space = C.space.map (Matrix.toLin' D) ∧ (∀ a, LD.vec a = D *ᵥ L.vec a) ∧
        Preserves CD (D * toBMat M * D⁻¹) ∧
        logicalMat LD (D * toBMat M * D⁻¹) = logicalMat L (toBMat M)) := by
  have item2 : ∀ v ∈ C.space, M • v ∈ C'.space := by
    intro v hv
    have : M • v ∈ M • (C.space : Set (BVec Q)) := Set.smul_mem_smul_set hv
    rw [hM] at this
    exact this
  have item1 : ∀ v ∈ sympPerp C.space, M • v ∈ sympPerp C'.space := by
    intro v hv
    rw [mem_sympPerp] at hv ⊢
    intro u' hu'
    have : u' ∈ M • (C.space : Set (BVec Q)) := by rw [hM]; exact hu'
    obtain ⟨u, hu, rfl⟩ := Set.mem_smul_set.1 this
    rw [smul_def, smul_def, symp_mulVec]
    exact hv u hu
  refine ⟨item1, item2, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    refine ⟨M⁻¹ • w, ?_, by rw [smul_inv_smul, sub_self]; exact C'.space.zero_mem⟩
    rw [mem_sympPerp] at hw ⊢
    intro u hu
    have h1 : symp (M • u) (M • (M⁻¹ • w)) = symp u (M⁻¹ • w) := by
      rw [smul_def, smul_def, symp_mulVec]
    rw [← h1, smul_inv_smul]
    exact hw _ (item2 u hu)
  · intro v _ hv
    have : M • v ∈ M • (C.space : Set (BVec Q)) := by rw [hM]; exact hv
    obtain ⟨u, hu, huv⟩ := Set.mem_smul_set.1 this
    have : u = v := by
      have := congrArg (fun x => M⁻¹ • x) huv
      simpa using this
    rw [← this]
    exact hu
  · intro v w
    rw [smul_def, smul_def, symp_mulVec]
  · intro hCC L
    refine ⟨⟨logicalMat L (toBMat M), logicalMat_mem L M ?_⟩, rfl⟩
    intro v hv
    have := item1 v hv
    rw [hCC] at this
    exact this
  · intro hCC L V
    rw [hCC] at hM
    intro D
    have hDD' : D * localMat (fun i => ((V i)⁻¹ : GL (Fin 2) (ZMod 2)).1) = 1 := by
      rw [localMat_mul]
      simp only [Units.mul_inv]
      exact localMat_one
    have hD'D : localMat (fun i => ((V i)⁻¹ : GL (Fin 2) (ZMod 2)).1) * D = 1 := by
      rw [localMat_mul]
      simp only [Units.inv_mul]
      exact localMat_one
    have hDinv : D⁻¹ = localMat (fun i => ((V i)⁻¹ : GL (Fin 2) (ZMod 2)).1) :=
      Matrix.inv_eq_right_inv hDD'
    have hsymp : ∀ v w, symp (D *ᵥ v) (D *ᵥ w) = symp v w := localMat_symp V
    have hconj : D * toBMat M * D⁻¹ * D = D * toBMat M := by
      rw [Matrix.mul_assoc, hDinv, hD'D, Matrix.mul_one]
    refine ⟨hconj, deformCode C D _ hD'D hDD' hsymp, deformBasis L D _ hD'D hDD' hsymp, rfl,
      fun a => rfl, ?_, ?_⟩
    · show (C.space.map (Matrix.toLin' D)).map (Matrix.toLin' (D * toBMat M * D⁻¹)) =
        C.space.map (Matrix.toLin' D)
      rw [← Submodule.map_comp, ← Matrix.toLin'_mul, hconj, Matrix.toLin'_mul,
        Submodule.map_comp, map_eq_of_smul M hM]
    · ext a b
      show symp ((D * toBMat M * D⁻¹) *ᵥ (D *ᵥ L.vec b)) (D *ᵥ L.vec (Sum.swap a)) =
        symp (toBMat M *ᵥ L.vec b) (L.vec (Sum.swap a))
      rw [mulVec_mulVec, hconj, ← mulVec_mulVec, hsymp]
