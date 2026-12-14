-- Prove2me | solution 1 for AdvFTQC.HomProduct.proposition_A_3
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T16:56:08.374712+00:00
-- url     : https://prove2.me/submissions/3e492ce8-5286-4df8-a675-bcf6c0aef9a2

import Mathlib
import Definitions.hex_5e.hex_bc.Def_AdvFTQC_HomProduct_CSSCodes
import Definitions.hex_4c.hex_61.Def_AdvFTQC_HomProduct_HomologicalProduct

open scoped TensorProduct

open AdvFTQC.HomProduct

set_option linter.unusedSectionVars false

namespace P2M_12c29ffc

open Matrix

variable {F : Type*} [Field F]

section Duality
variable {α β : Type*} [Fintype α] [Fintype β]

theorem dual_easy (A : Matrix α β F) (w : β → F) :
    A *ᵥ w ∈ AdvFTQC.Codes.dual (LinearMap.ker Aᵀ.mulVecLin) := by
  intro c hc
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hc
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hc, zero_dotProduct]

theorem dual_hard [DecidableEq α] (A : Matrix α β F) :
    AdvFTQC.Codes.dual (LinearMap.ker Aᵀ.mulVecLin) ≤ LinearMap.range A.mulVecLin := by
  classical
  intro x hx
  by_contra hne
  obtain ⟨φ, hφx, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hne inferInstance
  set c : α → F := fun a => φ (fun j => if a = j then 1 else 0) with hc
  have hφv : ∀ v : α → F, φ v = v ⬝ᵥ c := by
    intro v
    rw [LinearMap.pi_apply_eq_sum_univ φ v]
    simp [dotProduct, c, smul_eq_mul]
  have hA : ∀ w : β → F, φ (A *ᵥ w) = 0 := by
    intro w
    have hmem : φ (A.mulVecLin w) ∈ Submodule.map φ (LinearMap.range A.mulVecLin) :=
      Submodule.mem_map_of_mem (LinearMap.mem_range_self _ w)
    rw [hφ, Submodule.mem_bot] at hmem
    simpa using hmem
  have hker : Aᵀ *ᵥ c = 0 := by
    funext b
    have h1 := hA (Pi.single b 1)
    rw [hφv, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_single,
      mul_one] at h1
    simpa using h1
  have h2 := hx c (by rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hker)
  exact hφx (by rw [hφv]; exact h2)

end Duality

section Kron
variable {u : ℕ} {N : Fin u → Type*} [∀ i, Fintype (N i)] [∀ i, DecidableEq (N i)]

/-- Kronecker product of a family of square matrices. -/
def K (A : ∀ i, Matrix (N i) (N i) F) : Matrix (∀ i, N i) (∀ i, N i) F :=
  Matrix.of fun x y => ∏ i, A i (x i) (y i)

theorem K_apply (A : ∀ i, Matrix (N i) (N i) F) (x y : ∀ i, N i) :
    K A x y = ∏ i, A i (x i) (y i) := rfl

theorem K_mul (A B : ∀ i, Matrix (N i) (N i) F) : K A * K B = K (fun i => A i * B i) := by
  ext x z
  simp only [Matrix.mul_apply, K_apply]
  rw [Fintype.prod_sum]
  simp_rw [Finset.prod_mul_distrib]

theorem K_mulVec (A : ∀ i, Matrix (N i) (N i) F) (c : ∀ i, N i → F) :
    K A *ᵥ AdvFTQC.Codes.tensorVec c = AdvFTQC.Codes.tensorVec (fun i => A i *ᵥ c i) := by
  ext x
  simp only [Matrix.mulVec, dotProduct, K_apply, AdvFTQC.Codes.tensorVec]
  rw [Fintype.prod_sum]
  simp_rw [Finset.prod_mul_distrib]

theorem K_one : K (fun i => (1 : Matrix (N i) (N i) F)) = 1 := by
  ext x y
  simp [K_apply, Matrix.one_apply, Finset.prod_boole, funext_iff]

theorem K_eq_zero (A : ∀ i, Matrix (N i) (N i) F) (l : Fin u) (h : A l = 0) : K A = 0 := by
  ext x y
  rw [K_apply, Matrix.zero_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ l) (by rw [h, Matrix.zero_apply])

theorem K_slot (A B : ∀ i, Matrix (N i) (N i) F) (i : Fin u) (x y : ∀ l, N l) :
    K (fun l => if l = i then B l else A l) x y =
      B i (x i) (y i) * ∏ l ∈ ({i}ᶜ : Finset (Fin u)), A l (x l) (y l) := by
  rw [K_apply, Fintype.prod_eq_mul_prod_compl i]
  congr 1
  · simp
  · apply Finset.prod_congr rfl
    intro l hl
    have : l ≠ i := by simpa using hl
    simp [this]

theorem K_slot_add (A B C : ∀ i, Matrix (N i) (N i) F) (i : Fin u) :
    K (fun l => if l = i then B l + C l else A l) =
      K (fun l => if l = i then B l else A l) + K (fun l => if l = i then C l else A l) := by
  ext x y
  rw [Matrix.add_apply, K_slot, K_slot, K_slot, Matrix.add_apply, add_mul]

theorem K_slot_sub (A B C : ∀ i, Matrix (N i) (N i) F) (i : Fin u) :
    K (fun l => if l = i then B l - C l else A l) =
      K (fun l => if l = i then B l else A l) - K (fun l => if l = i then C l else A l) := by
  ext x y
  rw [Matrix.sub_apply, K_slot, K_slot, K_slot, Matrix.sub_apply, sub_mul]

theorem tv_zero (c : ∀ i, N i → F) (l : Fin u) (h : c l = 0) :
    AdvFTQC.Codes.tensorVec c = 0 := by
  funext x
  exact Finset.prod_eq_zero (Finset.mem_univ l) (by rw [h]; rfl)

theorem single_eq_tv (y : ∀ i, N i) :
    (Pi.single y 1 : (∀ i, N i) → F) =
      AdvFTQC.Codes.tensorVec (fun i => (Pi.single (y i) (1 : F) : N i → F)) := by
  funext x
  simp only [AdvFTQC.Codes.tensorVec, Pi.single_apply]
  rw [Finset.prod_boole]
  simp [funext_iff]

theorem ssum_eq (d : ∀ i, Matrix (N i) (N i) F) :
    singleSectorSum d = ∑ j, K (fun l => if l = j then d l else 1) := by
  ext x y
  simp only [singleSectorSum, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [K_slot (fun l => (1 : Matrix (N l) (N l) F)) d j]
  by_cases hxy : ∀ l, l ≠ j → x l = y l
  · rw [if_pos hxy]
    have hz : ∏ l ∈ ({j}ᶜ : Finset (Fin u)), (1 : Matrix (N l) (N l) F) (x l) (y l) = 1 := by
      apply Finset.prod_eq_one
      intro l hl
      have : l ≠ j := by simpa using hl
      rw [hxy l this, Matrix.one_apply_eq]
    rw [hz, mul_one]
  · rw [if_neg hxy]
    simp only [not_forall] at hxy
    obtain ⟨l, hl, hne⟩ := hxy
    have hz : ∏ l ∈ ({j}ᶜ : Finset (Fin u)), (1 : Matrix (N l) (N l) F) (x l) (y l) = 0 :=
      Finset.prod_eq_zero (i := l) (by simpa using hl) (Matrix.one_apply_ne hne)
    rw [hz, mul_zero]

end Kron

section Homotopy
variable {u : ℕ} {N : Fin u → Type*} [∀ i, Fintype (N i)] [∀ i, DecidableEq (N i)]

def Dfam (d : ∀ i, Matrix (N i) (N i) F) (j : Fin u) : ∀ l, Matrix (N l) (N l) F :=
  fun l => if l = j then d l else 1

def Efam (p h : ∀ i, Matrix (N i) (N i) F) (i : Fin u) : ∀ l, Matrix (N l) (N l) F :=
  fun l => if l < i then p l else if l = i then h l else 1

def Gfam (p : ∀ i, Matrix (N i) (N i) F) (t : ℕ) : ∀ l, Matrix (N l) (N l) F :=
  fun l => if l.val < t then p l else 1

def Hm (p h : ∀ i, Matrix (N i) (N i) F) : Matrix (∀ i, N i) (∀ i, N i) F :=
  ∑ i, K (Efam p h i)

theorem ssum_eq' (d : ∀ i, Matrix (N i) (N i) F) :
    singleSectorSum d = ∑ j, K (Dfam d j) := ssum_eq d

theorem term_lt (d h p : ∀ i, Matrix (N i) (N i) F)
    (hdp : ∀ i, d i * p i = 0) (hpd : ∀ i, p i * d i = 0) (i j : Fin u) (hji : j < i) :
    K (Dfam d j) * K (Efam p h i) + K (Efam p h i) * K (Dfam d j) = 0 := by
  rw [K_mul, K_mul, K_eq_zero _ j, K_eq_zero _ j, add_zero]
  · simp [Dfam, Efam, hji, hpd]
  · simp [Dfam, Efam, hji, hdp]

theorem term_gt [CharP F 2] (d h p : ∀ i, Matrix (N i) (N i) F) (i j : Fin u) (hij : i < j) :
    K (Dfam d j) * K (Efam p h i) + K (Efam p h i) * K (Dfam d j) = 0 := by
  have hc : K (Dfam d j) * K (Efam p h i) = K (Efam p h i) * K (Dfam d j) := by
    rw [K_mul, K_mul]
    congr 1
    funext l
    by_cases hl : l = j
    · subst hl
      have h1 : ¬ l < i := not_lt_of_gt hij
      have h2 : l ≠ i := ne_of_gt hij
      simp [Dfam, Efam, h1, h2]
    · simp [Dfam, hl]
  rw [hc]
  ext x y
  rw [Matrix.add_apply, Matrix.zero_apply, CharTwo.add_self_eq_zero]

theorem term_eq (d h p : ∀ i, Matrix (N i) (N i) F)
    (hhp : ∀ i, d i * h i + h i * d i = 1 - p i) (i : Fin u) :
    K (Dfam d i) * K (Efam p h i) + K (Efam p h i) * K (Dfam d i) =
      K (Gfam p i.val) - K (Gfam p (i.val + 1)) := by
  set P : ∀ l, Matrix (N l) (N l) F := fun l => if l < i then p l else 1 with hP
  have e1 : (fun l => Dfam d i l * Efam p h i l) =
      (fun l => if l = i then d l * h l else P l) := by
    funext l
    rcases lt_trichotomy l i with hl | hl | hl
    · simp [Dfam, Efam, P, hl, ne_of_lt hl]
    · subst hl; simp [Dfam, Efam, P]
    · simp [Dfam, Efam, P, not_lt_of_gt hl, ne_of_gt hl]
  have e2 : (fun l => Efam p h i l * Dfam d i l) =
      (fun l => if l = i then h l * d l else P l) := by
    funext l
    rcases lt_trichotomy l i with hl | hl | hl
    · simp [Dfam, Efam, P, hl, ne_of_lt hl]
    · subst hl; simp [Dfam, Efam, P]
    · simp [Dfam, Efam, P, not_lt_of_gt hl, ne_of_gt hl]
  have e3 : (fun l => if l = i then d l * h l + h l * d l else P l) =
      (fun l => if l = i then (1 : Matrix (N l) (N l) F) - p l else P l) := by
    funext l
    split_ifs with hl
    · exact hhp l
    · rfl
  have e4 : (fun l => if l = i then (1 : Matrix (N l) (N l) F) else P l) = Gfam p i.val := by
    funext l
    rcases lt_trichotomy l i with hl | hl | hl
    · have : l.val < i.val := hl
      simp [Gfam, P, hl, ne_of_lt hl, this]
    · subst hl; simp [Gfam]
    · have : ¬ l.val < i.val := by have := Fin.lt_def.mp hl; omega
      simp [Gfam, P, not_lt_of_gt hl, ne_of_gt hl, this]
  have e5 : (fun l => if l = i then p l else P l) = Gfam p (i.val + 1) := by
    funext l
    rcases lt_trichotomy l i with hl | hl | hl
    · have : l.val < i.val + 1 := by have := Fin.lt_def.mp hl; omega
      simp [Gfam, P, hl, ne_of_lt hl, this]
    · subst hl; simp [Gfam]
    · have : ¬ l.val < i.val + 1 := by have := Fin.lt_def.mp hl; omega
      simp [Gfam, P, not_lt_of_gt hl, ne_of_gt hl, this]
  rw [K_mul, K_mul, e1, e2, ← K_slot_add, e3, K_slot_sub, e4, e5]

theorem K_G0 (p : ∀ i, Matrix (N i) (N i) F) : K (Gfam p 0) = 1 := by
  have : Gfam p 0 = fun l => (1 : Matrix (N l) (N l) F) := by
    funext l; simp [Gfam]
  rw [this, K_one]

theorem K_Gu (p : ∀ i, Matrix (N i) (N i) F) : K (Gfam p u) = K p := by
  have : Gfam p u = p := by
    funext l; simp [Gfam, l.isLt]
  rw [this]

theorem homotopy [CharP F 2] (d h p : ∀ i, Matrix (N i) (N i) F)
    (hdp : ∀ i, d i * p i = 0) (hpd : ∀ i, p i * d i = 0)
    (hhp : ∀ i, d i * h i + h i * d i = 1 - p i) :
    singleSectorSum d * Hm p h + Hm p h * singleSectorSum d = 1 - K p := by
  rw [ssum_eq', Hm, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm,
    ← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib]
  have hrow : ∀ i : Fin u, (∑ j, (K (Dfam d j) * K (Efam p h i) + K (Efam p h i) * K (Dfam d j)))
      = K (Gfam p i.val) - K (Gfam p (i.val + 1)) := by
    intro i
    rw [Finset.sum_eq_single i, term_eq d h p hhp i]
    · intro j _ hji
      rcases lt_or_gt_of_ne hji with hlt | hgt
      · exact term_lt d h p hdp hpd i j hlt
      · exact term_gt d h p i j hgt
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [Finset.sum_congr rfl (fun i _ => hrow i)]
  rw [Fin.sum_univ_eq_sum_range (fun t => K (Gfam p t) - K (Gfam p (t + 1))) u,
    Finset.sum_range_sub', K_G0, K_Gu]

theorem ssum_mul_K (d p : ∀ i, Matrix (N i) (N i) F) (hdp : ∀ i, d i * p i = 0) :
    singleSectorSum d * K p = 0 := by
  rw [ssum_eq', Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro j _
  rw [K_mul, K_eq_zero _ j]
  simp [Dfam, hdp]

end Homotopy

section Factor
variable {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r]

theorem exists_inner_inv (M : Matrix n n F) : ∃ h : Matrix n n F, M * h * M = M := by
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective (Matrix.toLin' M).rangeRestrict
    (LinearMap.range_rangeRestrict _)
  obtain ⟨P, hP⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.range (Matrix.toLin' M)).subtype
    (Submodule.ker_subtype _)
  refine ⟨LinearMap.toMatrix' (s ∘ₗ P), ?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
  apply LinearMap.ext
  intro v
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  have hv : Matrix.toLin' M v ∈ LinearMap.range (Matrix.toLin' M) := LinearMap.mem_range_self _ v
  have h1 : P (Matrix.toLin' M v) = ⟨Matrix.toLin' M v, hv⟩ := by
    have := LinearMap.congr_fun hP ⟨Matrix.toLin' M v, hv⟩
    simpa using this
  rw [h1]
  have h2 := LinearMap.congr_fun hs ⟨Matrix.toLin' M v, hv⟩
  rw [LinearMap.comp_apply, LinearMap.id_apply] at h2
  have h3 := congrArg Subtype.val h2
  simpa using h3

theorem HZ_mul_HXt (HX HZ : Matrix r n F) (hH : IsHomProductFactor HX HZ) : HZ * HXᵀ = 0 := by
  classical
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
  have hmem : HXᵀ *ᵥ Pi.single j 1 ∈ AdvFTQC.Codes.dual (LinearMap.ker HX.mulVecLin) := by
    have := dual_easy HXᵀ (Pi.single j 1)
    rwa [Matrix.transpose_transpose] at this
  have h2 : HXᵀ *ᵥ Pi.single j 1 ∈ LinearMap.ker HZ.mulVecLin := hH.nonSubsystem hmem
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at h2
  exact h2

theorem fac_dd (HX HZ : Matrix r n F) (hH : IsHomProductFactor HX HZ) :
    (HXᵀ * HZ) * (HXᵀ * HZ) = 0 := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc HZ, HZ_mul_HXt HX HZ hH, Matrix.zero_mul,
    Matrix.mul_zero]

theorem HXt_inj (HX HZ : Matrix r n F) (hH : IsHomProductFactor HX HZ) (w : r → F)
    (hw : HXᵀ *ᵥ w = 0) : w = 0 := by
  classical
  have hrank : HXᵀ.rank = Fintype.card r := by rw [Matrix.rank_transpose]; exact hH.rank_HX
  have hk := LinearMap.finrank_range_add_finrank_ker HXᵀ.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at hk
  have hk0 : Module.finrank F (LinearMap.ker HXᵀ.mulVecLin) = 0 := by
    unfold Matrix.rank at hrank; omega
  rw [Submodule.finrank_eq_zero] at hk0
  have : w ∈ LinearMap.ker HXᵀ.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hw
  rw [hk0, Submodule.mem_bot] at this
  exact this

theorem HZ_surj (HX HZ : Matrix r n F) (hH : IsHomProductFactor HX HZ) (w : r → F) :
    ∃ v, HZ *ᵥ v = w := by
  have hrank := hH.rank_HZ
  unfold Matrix.rank at hrank
  rw [← Module.finrank_fintype_fun_eq_card F] at hrank
  have htop := Submodule.eq_top_of_finrank_eq hrank
  have : w ∈ LinearMap.range HZ.mulVecLin := by rw [htop]; trivial
  obtain ⟨v, hv⟩ := this
  exact ⟨v, hv⟩

theorem fac_ker (HX HZ : Matrix r n F) (hH : IsHomProductFactor HX HZ) (v : n → F)
    (hv : (HXᵀ * HZ) *ᵥ v = 0) : HZ *ᵥ v = 0 := by
  rw [← Matrix.mulVec_mulVec] at hv
  exact HXt_inj HX HZ hH _ hv

theorem fac_range (HX HZ : Matrix r n F) (v : n → F) :
    (HXᵀ * HZ) *ᵥ v ∈ AdvFTQC.Codes.dual (LinearMap.ker HX.mulVecLin) := by
  rw [← Matrix.mulVec_mulVec]
  have := dual_easy HXᵀ (HZ *ᵥ v)
  rwa [Matrix.transpose_transpose] at this

theorem fac_dual (HX HZ : Matrix r n F) (hH : IsHomProductFactor HX HZ) (x : n → F)
    (hx : x ∈ AdvFTQC.Codes.dual (LinearMap.ker HX.mulVecLin)) :
    ∃ v, x = (HXᵀ * HZ) *ᵥ v := by
  have h1 : AdvFTQC.Codes.dual (LinearMap.ker HXᵀᵀ.mulVecLin) ≤
      LinearMap.range HXᵀ.mulVecLin := dual_hard HXᵀ
  rw [Matrix.transpose_transpose] at h1
  obtain ⟨w, hw⟩ := h1 hx
  obtain ⟨v, hv⟩ := HZ_surj HX HZ hH w
  refine ⟨v, ?_⟩
  rw [← Matrix.mulVec_mulVec, hv, ← hw, Matrix.mulVecLin_apply]

end Factor

section Abstract
variable {u : ℕ} {N : Fin u → Type*} [∀ i, Fintype (N i)] [∀ i, DecidableEq (N i)]
variable (Z Bd : ∀ i, Submodule F (N i → F)) (Zp Bp : Submodule F ((∀ i, N i) → F))
  (p : ∀ i, Matrix (N i) (N i) F)

/-- `v ↦ [p_i v]`. -/
def piF (hpZ : ∀ i v, p i *ᵥ v ∈ Z i) (i : Fin u) :
    (N i → F) →ₗ[F] (↥(Z i) ⧸ (Bd i).comap (Z i).subtype) :=
  ((Bd i).comap (Z i).subtype).mkQ ∘ₗ
    (LinearMap.codRestrict (Z i) (p i).mulVecLin (fun v => hpZ i v))

theorem piF_apply (hpZ : ∀ i v, p i *ᵥ v ∈ Z i) (i : Fin u) (v : N i → F) :
    piF Z Bd p hpZ i v = Submodule.Quotient.mk ⟨p i *ᵥ v, hpZ i v⟩ := rfl

/-- `[z] ↦ p_i z`. -/
def ptil (hpB : ∀ i z, z ∈ Z i → z ∈ Bd i → p i *ᵥ z = 0) (i : Fin u) :
    (↥(Z i) ⧸ (Bd i).comap (Z i).subtype) →ₗ[F] (N i → F) :=
  ((Bd i).comap (Z i).subtype).liftQ ((p i).mulVecLin ∘ₗ (Z i).subtype) (by
    intro z hz
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply, Matrix.mulVecLin_apply]
    exact hpB i z z.2 hz)

theorem ptil_mk (hpB : ∀ i z, z ∈ Z i → z ∈ Bd i → p i *ᵥ z = 0) (i : Fin u) (z : Z i) :
    ptil Z Bd p hpB i (Submodule.Quotient.mk z) = p i *ᵥ (z : N i → F) := rfl

omit [∀ i, DecidableEq (N i)] in
/-- the tensor-vector map as a multilinear map -/
def tvML : MultilinearMap F (fun i : Fin u => N i → F) ((∀ i, N i) → F) :=
  MultilinearMap.pi (fun x => (MultilinearMap.mkPiAlgebra F (Fin u) F).compLinearMap
    (fun i => LinearMap.proj (x i)))

omit [∀ i, DecidableEq (N i)] in
theorem tvML_apply (c : ∀ i, N i → F) : tvML c = AdvFTQC.Codes.tensorVec c := by
  funext x
  simp [tvML, AdvFTQC.Codes.tensorVec]

theorem tv_ptil_mem (hpB : ∀ i z, z ∈ Z i → z ∈ Bd i → p i *ᵥ z = 0)
    (hKZ : ∀ v, K p *ᵥ v ∈ Zp) (m : ∀ i, ↥(Z i) ⧸ (Bd i).comap (Z i).subtype) :
    AdvFTQC.Codes.tensorVec (fun i => ptil Z Bd p hpB i (m i)) ∈ Zp := by
  choose z hz using fun i => Submodule.Quotient.mk_surjective _ (m i)
  have : (fun i => ptil Z Bd p hpB i (m i)) = fun i => p i *ᵥ (z i : N i → F) := by
    funext i; rw [← hz i]; rfl
  rw [this, ← K_mulVec]
  exact hKZ _

def Mphi (hpB : ∀ i z, z ∈ Z i → z ∈ Bd i → p i *ᵥ z = 0) (hKZ : ∀ v, K p *ᵥ v ∈ Zp) :
    MultilinearMap F (fun i => ↥(Z i) ⧸ (Bd i).comap (Z i).subtype)
      (↥Zp ⧸ Bp.comap Zp.subtype) :=
  (Bp.comap Zp.subtype).mkQ.compMultilinearMap
    (((tvML).compLinearMap (ptil Z Bd p hpB)).codRestrict Zp (fun m => by
      rw [MultilinearMap.compLinearMap_apply, tvML_apply]
      exact tv_ptil_mem Z Bd Zp p hpB hKZ m))

theorem Mphi_apply (hpB : ∀ i z, z ∈ Z i → z ∈ Bd i → p i *ᵥ z = 0) (hKZ : ∀ v, K p *ᵥ v ∈ Zp)
    (m : ∀ i, ↥(Z i) ⧸ (Bd i).comap (Z i).subtype) :
    Mphi Z Bd Zp Bp p hpB hKZ m = Submodule.Quotient.mk
      ⟨AdvFTQC.Codes.tensorVec (fun i => ptil Z Bd p hpB i (m i)), tv_ptil_mem Z Bd Zp p hpB hKZ m⟩ := by
  simp only [Mphi, LinearMap.compMultilinearMap_apply, Submodule.mkQ_apply]
  congr 1

def Tvec (hpZ : ∀ i v, p i *ᵥ v ∈ Z i) (y : ∀ i, N i) :
    ⨂[F] i, (↥(Z i) ⧸ (Bd i).comap (Z i).subtype) :=
  ⨂ₜ[F] i, piF Z Bd p hpZ i (Pi.single (y i) 1)

def Theta (hpZ : ∀ i v, p i *ᵥ v ∈ Z i) :
    ((∀ i, N i) → F) →ₗ[F] ⨂[F] i, (↥(Z i) ⧸ (Bd i).comap (Z i).subtype) :=
  Fintype.linearCombination F (Tvec Z Bd p hpZ)

theorem Theta_apply (hpZ : ∀ i v, p i *ᵥ v ∈ Z i) (v : (∀ i, N i) → F) :
    Theta Z Bd p hpZ v = ∑ y, v y • Tvec Z Bd p hpZ y :=
  Fintype.linearCombination_apply F _ v

theorem Theta_tv (hpZ : ∀ i v, p i *ᵥ v ∈ Z i) (c : ∀ i, N i → F) :
    Theta Z Bd p hpZ (AdvFTQC.Codes.tensorVec c) = ⨂ₜ[F] i, piF Z Bd p hpZ i (c i) := by
  have hc : (fun i => piF Z Bd p hpZ i (c i)) =
      fun i => ∑ j, c i j • piF Z Bd p hpZ i (Pi.single j 1) := by
    funext i
    conv_lhs => rw [← Finset.univ_sum_single (c i)]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← map_smul, ← Pi.single_smul', smul_eq_mul, mul_one]
  rw [Theta_apply, hc, MultilinearMap.map_sum (PiTensorProduct.tprod F)
    (fun i j => c i j • piF Z Bd p hpZ i (Pi.single j 1))]
  apply Finset.sum_congr rfl
  intro y _
  rw [MultilinearMap.map_smul_univ]
  rfl

theorem Theta_ssum (hpZ : ∀ i v, p i *ᵥ v ∈ Z i) (d : ∀ i, Matrix (N i) (N i) F)
    (hpd : ∀ i v, p i *ᵥ (d i *ᵥ v) = 0) (w : (∀ i, N i) → F) :
    Theta Z Bd p hpZ (singleSectorSum d *ᵥ w) = 0 := by
  have hlin : (Theta Z Bd p hpZ) ∘ₗ (singleSectorSum d).mulVecLin = 0 := by
    apply (Pi.basisFun F (∀ i, N i)).ext
    intro y
    rw [Pi.basisFun_apply, LinearMap.comp_apply, Matrix.mulVecLin_apply, LinearMap.zero_apply,
      single_eq_tv, ssum_eq', Matrix.sum_mulVec, map_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [K_mulVec, Theta_tv]
    apply MultilinearMap.map_coord_zero _ j
    have hD : Dfam d j j = d j := by simp [Dfam]
    show piF Z Bd p hpZ j (Dfam d j j *ᵥ Pi.single (y j) 1) = 0
    rw [hD, piF_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply]
    show p j *ᵥ (d j *ᵥ Pi.single (y j) 1) ∈ Bd j
    rw [hpd]
    exact Submodule.zero_mem _
  have := LinearMap.congr_fun hlin w
  simpa using this

end Abstract

section Abstract2
variable {u : ℕ} {N : Fin u → Type*} [∀ i, Fintype (N i)] [∀ i, DecidableEq (N i)]
variable (Z Bd : ∀ i, Submodule F (N i → F)) (Zp Bp : Submodule F ((∀ i, N i) → F))
  (p : ∀ i, Matrix (N i) (N i) F)

theorem kunneth_abstract
    (hpZ : ∀ i v, p i *ᵥ v ∈ Z i)
    (hpB : ∀ i z, z ∈ Z i → z ∈ Bd i → p i *ᵥ z = 0)
    (hzp : ∀ i z, z ∈ Z i → z - p i *ᵥ z ∈ Bd i)
    (hKZ : ∀ v, K p *ᵥ v ∈ Zp)
    (hKz : ∀ z ∈ Zp, z - K p *ᵥ z ∈ Bp)
    (d : ∀ i, Matrix (N i) (N i) F)
    (hpd : ∀ i v, p i *ᵥ (d i *ᵥ v) = 0)
    (hBp : ∀ z ∈ Zp, z ∈ Bp → ∃ w, z = singleSectorSum d *ᵥ w) :
    ∃ e : (⨂[F] i, ↥(Z i) ⧸ (Bd i).comap (Z i).subtype) ≃ₗ[F] (↥Zp ⧸ Bp.comap Zp.subtype),
      ∀ (c : ∀ i, ↥(Z i)) (hc : AdvFTQC.Codes.tensorVec (fun i => (c i : N i → F)) ∈ Zp),
        e (⨂ₜ[F] i, Submodule.Quotient.mk (c i)) =
          Submodule.Quotient.mk ⟨AdvFTQC.Codes.tensorVec (fun i => (c i : N i → F)), hc⟩ := by
  set Φ := PiTensorProduct.lift (Mphi Z Bd Zp Bp p hpB hKZ) with hΦdef
  have hΦmk : ∀ c : ∀ i, ↥(Z i), Φ (⨂ₜ[F] i, Submodule.Quotient.mk (c i)) =
      Submodule.Quotient.mk
        ⟨K p *ᵥ AdvFTQC.Codes.tensorVec (fun i => (c i : N i → F)), hKZ _⟩ := by
    intro c
    rw [hΦdef, PiTensorProduct.lift.tprod, Mphi_apply]
    congr 1
    apply Subtype.ext
    show AdvFTQC.Codes.tensorVec (fun i => ptil Z Bd p hpB i (Submodule.Quotient.mk (c i))) =
      K p *ᵥ AdvFTQC.Codes.tensorVec (fun i => (c i : N i → F))
    rw [K_mulVec]
    rfl
  have hKK : ∀ z ∈ Zp, K p *ᵥ (K p *ᵥ z) - z ∈ Bp := by
    intro z hz
    have h1 := hKz z hz
    have h2 := hKz (K p *ᵥ z) (hKZ z)
    have h4 := Bp.neg_mem (Bp.add_mem h1 h2)
    convert h4 using 1
    abel
  have hΦΘ : ∀ v, Φ (Theta Z Bd p hpZ v) =
      Submodule.Quotient.mk ⟨K p *ᵥ (K p *ᵥ v), hKZ _⟩ := by
    have hlin : Φ ∘ₗ Theta Z Bd p hpZ = (Bp.comap Zp.subtype).mkQ ∘ₗ
        (LinearMap.codRestrict Zp ((K p).mulVecLin ∘ₗ (K p).mulVecLin) (fun v => hKZ _)) := by
      apply (Pi.basisFun F (∀ i, N i)).ext
      intro y
      rw [Pi.basisFun_apply, LinearMap.comp_apply, LinearMap.comp_apply, single_eq_tv, Theta_tv]
      have := hΦmk (fun i => ⟨p i *ᵥ Pi.single (y i) 1, hpZ i _⟩)
      rw [show (⨂ₜ[F] i, piF Z Bd p hpZ i (Pi.single (y i) 1)) =
        ⨂ₜ[F] i, Submodule.Quotient.mk
          (⟨p i *ᵥ Pi.single (y i) 1, hpZ i _⟩ : ↥(Z i)) from rfl, this]
      rw [Submodule.mkQ_apply]
      congr 1
      apply Subtype.ext
      show K p *ᵥ AdvFTQC.Codes.tensorVec (fun i => p i *ᵥ Pi.single (y i) 1) =
        K p *ᵥ (K p *ᵥ AdvFTQC.Codes.tensorVec (fun i => (Pi.single (y i) (1 : F) : N i → F)))
      rw [K_mulVec p (fun i => (Pi.single (y i) (1 : F) : N i → F))]
    intro v
    have := LinearMap.congr_fun hlin v
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.mkQ_apply] at this
    rw [this]
    rfl
  have hΘB : ∀ w : (∀ i, N i) → F, w ∈ Zp → w ∈ Bp → Theta Z Bd p hpZ w = 0 := by
    intro w hw1 hw2
    obtain ⟨v, hv⟩ := hBp w hw1 hw2
    rw [hv]
    exact Theta_ssum Z Bd p hpZ d hpd v
  have hpp : ∀ (i : Fin u) (c : ↥(Z i)), piF Z Bd p hpZ i (p i *ᵥ (c : N i → F)) =
      Submodule.Quotient.mk c := by
    intro i c
    rw [piF_apply]
    apply (Submodule.Quotient.eq _).mpr
    rw [Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_sub]
    show p i *ᵥ (p i *ᵥ (c : N i → F)) - (c : N i → F) ∈ Bd i
    have e1 := hzp i c c.2
    have e2 := hzp i (p i *ᵥ (c : N i → F)) (hpZ i _)
    have e4 := (Bd i).neg_mem ((Bd i).add_mem e1 e2)
    convert e4 using 1
    abel
  have hrep : ∀ x, ∃ z : ↥Zp, Submodule.Quotient.mk z = Φ x ∧
      Theta Z Bd p hpZ (z : (∀ i, N i) → F) = x := by
    intro x
    induction x using PiTensorProduct.induction_on with
    | smul_tprod r m =>
      choose c hc using fun i => Submodule.Quotient.mk_surjective _ (m i)
      have hm : m = fun i => Submodule.Quotient.mk (c i) := funext fun i => (hc i).symm
      rw [hm]
      refine ⟨r • ⟨K p *ᵥ AdvFTQC.Codes.tensorVec (fun i => (c i : N i → F)), hKZ _⟩, ?_, ?_⟩
      · rw [map_smul, hΦmk, Submodule.Quotient.mk_smul]
      · rw [Submodule.coe_smul, map_smul]
        congr 1
        show Theta Z Bd p hpZ (K p *ᵥ AdvFTQC.Codes.tensorVec (fun i => (c i : N i → F))) = _
        rw [K_mulVec, Theta_tv]
        congr 1
        funext i
        exact hpp i (c i)
    | add x y hx hy =>
      obtain ⟨z1, h1, h1'⟩ := hx
      obtain ⟨z2, h2, h2'⟩ := hy
      refine ⟨z1 + z2, ?_, ?_⟩
      · rw [Submodule.Quotient.mk_add, h1, h2, map_add]
      · rw [Submodule.coe_add, map_add, h1', h2']
  have hinj : Function.Injective Φ := by
    intro x x' hxx'
    obtain ⟨z, hz, hz'⟩ := hrep x
    obtain ⟨z', hw, hw'⟩ := hrep x'
    have hzz : z - z' ∈ Bp.comap Zp.subtype :=
      (Submodule.Quotient.eq _).mp (by rw [hz, hw, hxx'])
    have h0 : Theta Z Bd p hpZ ((z - z' : ↥Zp) : (∀ i, N i) → F) = 0 :=
      hΘB _ (z - z').2 hzz
    have hsplit : (z : (∀ i, N i) → F) = (z' : (∀ i, N i) → F) + ((z - z' : ↥Zp) : _) := by
      rw [Submodule.coe_sub]; abel
    rw [← hz', ← hw', hsplit, map_add, h0, add_zero]
  have hsurj : Function.Surjective Φ := by
    intro q
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    refine ⟨Theta Z Bd p hpZ z, ?_⟩
    rw [hΦΘ]
    apply (Submodule.Quotient.eq _).mpr
    rw [Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_sub]
    exact hKK z z.2
  have hbij : Function.Bijective Φ := ⟨hinj, hsurj⟩
  refine ⟨LinearEquiv.ofBijective Φ hbij, ?_⟩
  intro c hc
  rw [LinearEquiv.ofBijective_apply, hΦmk]
  apply (Submodule.Quotient.eq _).mpr
  rw [Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_sub]
  show K p *ᵥ AdvFTQC.Codes.tensorVec (fun i => (c i : N i → F)) -
    AdvFTQC.Codes.tensorVec (fun i => (c i : N i → F)) ∈ Bp
  have := Bp.neg_mem (hKz _ hc)
  rwa [neg_sub] at this

end Abstract2

end P2M_12c29ffc

open scoped Matrix in
open P2M_12c29ffc in
theorem solution {F : Type*} [Field F] [Fintype F] [CharP F 2] (u : ℕ)
    {N R : Fin u → Type*} [∀ i, Fintype (N i)] [∀ i, DecidableEq (N i)]
    [∀ i, Fintype (R i)]
    (HX : ∀ i, Matrix (R i) (N i) F) (HZ : ∀ i, Matrix (R i) (N i) F)
    (hH : ∀ i, IsHomProductFactor (HX i) (HZ i)) :
    (∀ c : ∀ i, N i → F, (∀ i, c i ∈ (parityCheckCode (HX i) (HZ i)).CZ) →
        AdvFTQC.Codes.tensorVec c ∈ (homologicalProduct HX HZ).CZ) ∧
      ∃ e : (⨂[F] i, (parityCheckCode (HX i) (HZ i)).LogicalZ) ≃ₗ[F]
          (homologicalProduct HX HZ).LogicalZ,
        ∀ (c : ∀ i, ↥(parityCheckCode (HX i) (HZ i)).CZ)
          (hc : AdvFTQC.Codes.tensorVec (fun i => (c i : N i → F)) ∈ (homologicalProduct HX HZ).CZ),
          e (⨂ₜ[F] i, Submodule.Quotient.mk (c i)) =
            Submodule.Quotient.mk ⟨AdvFTQC.Codes.tensorVec (fun i => (c i : N i → F)), hc⟩ := by
  classical
  obtain ⟨d, hd⟩ : ∃ d : ∀ i, Matrix (N i) (N i) F, d = fun i => (HX i)ᵀ * HZ i := ⟨_, rfl⟩
  have hdi : ∀ i, d i = (HX i)ᵀ * HZ i := fun i => by rw [hd]
  have hdd : ∀ i, d i * d i = 0 := fun i => by rw [hdi i]; exact fac_dd (HX i) (HZ i) (hH i)
  choose h hh using fun i => exists_inner_inv (d i)
  obtain ⟨p, hp⟩ : ∃ p : ∀ i, Matrix (N i) (N i) F, ∀ i, p i = 1 - d i * h i - h i * d i :=
    ⟨fun i => 1 - d i * h i - h i * d i, fun i => rfl⟩
  have hdp : ∀ i, d i * p i = 0 := by
    intro i
    rw [hp i, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hdd,
      Matrix.zero_mul, sub_zero, ← Matrix.mul_assoc, hh, sub_self]
  have hpd : ∀ i, p i * d i = 0 := by
    intro i
    rw [hp i, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, hh, sub_self, Matrix.mul_assoc, hdd,
      Matrix.mul_zero, sub_zero]
  have hhp : ∀ i, d i * h i + h i * d i = 1 - p i := by
    intro i; rw [hp i]; abel
  have hbd : homBoundary HX HZ = singleSectorSum d := by rw [hd]; rfl
  have hhom := homotopy d h p hdp hpd hhp
  have hZ0 : ∀ i (z : N i → F), z ∈ (parityCheckCode (HX i) (HZ i)).CZ → d i *ᵥ z = 0 := by
    intro i z hz
    have hz' : HZ i *ᵥ z = 0 := by
      have := LinearMap.mem_ker.mp hz
      rwa [Matrix.mulVecLin_apply] at this
    rw [hdi i, ← Matrix.mulVec_mulVec, hz', Matrix.mulVec_zero]
  have hCZ : ∀ z : (∀ i, N i) → F, z ∈ (homologicalProduct HX HZ).CZ ↔
      singleSectorSum d *ᵥ z = 0 := by
    intro z
    show z ∈ LinearMap.ker (homBoundary HX HZ).mulVecLin ↔ _
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hbd]
  have hCX : AdvFTQC.Codes.dual (homologicalProduct HX HZ).CX =
      AdvFTQC.Codes.dual (LinearMap.ker (singleSectorSum d)ᵀ.mulVecLin) := by
    show AdvFTQC.Codes.dual (LinearMap.ker (homBoundary HX HZ)ᵀ.mulVecLin) = _
    rw [hbd]
  refine ⟨?_, ?_⟩
  · intro c hc
    rw [hCZ, ssum_eq', Matrix.sum_mulVec]
    apply Finset.sum_eq_zero
    intro j _
    rw [K_mulVec]
    apply tv_zero _ j
    show Dfam d j j *ᵥ c j = 0
    have hD : Dfam d j j = d j := by simp [Dfam]
    rw [hD]
    exact hZ0 j (c j) (hc j)
  · refine kunneth_abstract (fun i => (parityCheckCode (HX i) (HZ i)).CZ)
      (fun i => AdvFTQC.Codes.dual (parityCheckCode (HX i) (HZ i)).CX)
      (homologicalProduct HX HZ).CZ (AdvFTQC.Codes.dual (homologicalProduct HX HZ).CX) p
      ?_ ?_ ?_ ?_ ?_ d ?_ ?_
    · -- p_i v ∈ CZ_i
      intro i v
      show p i *ᵥ v ∈ LinearMap.ker (HZ i).mulVecLin
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      apply fac_ker (HX i) (HZ i) (hH i)
      rw [← hdi i, Matrix.mulVec_mulVec, hdp, Matrix.zero_mulVec]
    · -- p_i kills dual CX_i
      intro i z _ hz
      obtain ⟨w, hw⟩ := fac_dual (HX i) (HZ i) (hH i) z hz
      rw [hw, ← hdi i, Matrix.mulVec_mulVec, hpd, Matrix.zero_mulVec]
    · -- z - p_i z ∈ dual CX_i
      intro i z hz
      have h1 : z - p i *ᵥ z = d i *ᵥ (h i *ᵥ z) := by
        have : z - p i *ᵥ z = (1 - p i) *ᵥ z := by rw [Matrix.sub_mulVec, Matrix.one_mulVec]
        rw [this, ← hhp i, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          hZ0 i z hz, Matrix.mulVec_zero, add_zero]
      rw [h1, hdi i]
      exact fac_range (HX i) (HZ i) (h i *ᵥ z)
    · -- K p v ∈ CZ
      intro v
      rw [hCZ, Matrix.mulVec_mulVec, ssum_mul_K d p hdp, Matrix.zero_mulVec]
    · -- z - K p z ∈ dual CX
      intro z hz
      have hz' : singleSectorSum d *ᵥ z = 0 := (hCZ z).mp hz
      have h1 : z - K p *ᵥ z = singleSectorSum d *ᵥ (Hm p h *ᵥ z) := by
        have : z - K p *ᵥ z = (1 - K p) *ᵥ z := by rw [Matrix.sub_mulVec, Matrix.one_mulVec]
        rw [this, ← hhom, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hz',
          Matrix.mulVec_zero, add_zero]
      rw [h1, hCX]
      exact dual_easy (singleSectorSum d) _
    · -- p_i d_i = 0
      intro i v
      rw [Matrix.mulVec_mulVec, hpd, Matrix.zero_mulVec]
    · -- dual CX ⊆ range ∂
      intro z _ hz
      rw [hCX] at hz
      obtain ⟨w, hw⟩ := dual_hard (singleSectorSum d) hz
      exact ⟨w, by rw [← hw, Matrix.mulVecLin_apply]⟩

#print axioms solution
