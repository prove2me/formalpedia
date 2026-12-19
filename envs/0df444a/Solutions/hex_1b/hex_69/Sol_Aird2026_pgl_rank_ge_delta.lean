-- Prove2me | solution 1 for Aird2026.pgl_rank_ge_delta
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T19:44:58.413505+00:00
-- url     : https://prove2.me/submissions/e1643f22-6285-4f32-bb4d-9d0b82dc23f4

import Definitions.hex_67.hex_f2.Def_Aird2026_Defs
import Mathlib
set_option autoImplicit false
namespace Aird2026
open Matrix
open scoped MatrixGroups

lemma grank_le_of_surj {G H : Type*} [Group G] [Group H] [Finite G] (f : G →* H)
    (hf : Function.Surjective f) : grank H ≤ grank G := by
  classical
  haveI := Fintype.ofFinite G
  have hne : {k : ℕ | ∃ S : Finset G, S.card = k ∧ Subgroup.closure (S : Set G) = ⊤}.Nonempty :=
    ⟨_, Finset.univ, rfl, by simp⟩
  obtain ⟨S, hS, hcl⟩ := Nat.sInf_mem hne
  have : grank H ≤ (S.image f).card := by
    apply Nat.sInf_le
    refine ⟨S.image f, rfl, ?_⟩
    rw [Finset.coe_image, ← MonoidHom.map_closure, hcl, ← MonoidHom.range_eq_map]
    exact MonoidHom.range_eq_top.mpr hf
  have h2 : (S.image f).card ≤ S.card := Finset.card_image_le
  unfold grank at *
  omega

lemma two_le_grank {G : Type*} [Group G] [Finite G] (a b : G) (hab : a * b ≠ b * a) :
    2 ≤ grank G := by
  classical
  haveI := Fintype.ofFinite G
  have hne : {k : ℕ | ∃ S : Finset G, S.card = k ∧ Subgroup.closure (S : Set G) = ⊤}.Nonempty :=
    ⟨_, Finset.univ, rfl, by simp⟩
  obtain ⟨S, hS, hcl⟩ := Nat.sInf_mem hne
  by_contra hlt
  have hc : S.card ≤ 1 := by unfold grank at hlt; omega
  have hcomm : ∃ g : G, (S : Set G) ⊆ (Subgroup.zpowers g : Set G) := by
    rcases Finset.card_le_one_iff_subset_singleton.mp hc with ⟨g, hg⟩
    · exact ⟨g, fun x hx => by
        have := hg hx
        simp at this; subst this; exact Subgroup.mem_zpowers _⟩
  obtain ⟨g, hg⟩ := hcomm
  have hle : Subgroup.closure (S : Set G) ≤ Subgroup.zpowers g := Subgroup.closure_le _ |>.mpr hg
  rw [hcl] at hle
  have ha : a ∈ Subgroup.zpowers g := hle (Subgroup.mem_top a)
  have hb : b ∈ Subgroup.zpowers g := hle (Subgroup.mem_top b)
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
  exact hab ((zpow_add g i j).symm.trans ((add_comm i j ▸ zpow_add g j i : g ^ (i + j) = g ^ j * g ^ i)))

lemma single_sq0 {n m : ℕ} (i j : Fin n) (h : i ≠ j) :
    Matrix.single i j (1 : ZMod m) * Matrix.single i j 1 = 0 :=
  Matrix.single_mul_single_of_ne _ _ _ _ h.symm _

def tvU (n m : ℕ) (i j : Fin n) (h : i ≠ j) : GL (Fin n) (ZMod m) where
  val := 1 + Matrix.single i j 1
  inv := 1 - Matrix.single i j 1
  val_inv := by
    have := single_sq0 (m := m) i j h
    simp [add_mul, mul_sub, this]
  inv_val := by
    have := single_sq0 (m := m) i j h
    simp [sub_mul, mul_add, this]

lemma gl_noncomm (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    ∃ a b : GL (Fin n) (ZMod m), a * b ≠ b * a := by
  haveI : Fact (1 < m) := ⟨hm⟩
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  refine ⟨tvU n m i j hij, tvU n m j i hij.symm, fun h => ?_⟩
  have h2 := congrArg (fun M : GL (Fin n) (ZMod m) => (M : Matrix (Fin n) (Fin n) (ZMod m)) i i) h
  simp [tvU, add_mul, mul_add, Matrix.single_mul_single_of_ne _ _ _ _ hij.symm, Matrix.add_apply, Matrix.one_apply,
    Matrix.single_apply] at h2
  exact hij h2.symm

lemma unitRank_le (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) : unitRank m ≤ grank (GLnm n m) := by
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  haveI : Fact (1 < m) := ⟨hm⟩
  haveI : NeZero m := ⟨by omega⟩
  exact grank_le_of_surj (Matrix.GeneralLinearGroup.det : GL (Fin n) (ZMod m) →* _)
    Matrix.GeneralLinearGroup.det_surjective


def permHom2 : GL (Fin 2) (ZMod 2) →* Equiv.Perm (Fin 2 → ZMod 2) where
  toFun g := { toFun := fun v => (g : Matrix (Fin 2) (Fin 2) (ZMod 2)) *ᵥ v
               invFun := fun v => ((g⁻¹ : GL (Fin 2) (ZMod 2)) : Matrix (Fin 2) (Fin 2) (ZMod 2)) *ᵥ v
               left_inv := fun v => by
                 show _ *ᵥ (_ *ᵥ v) = v
                 rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
                   Matrix.one_mulVec]
               right_inv := fun v => by
                 show _ *ᵥ (_ *ᵥ v) = v
                 rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
                   Matrix.one_mulVec] }
  map_one' := by ext v; simp
  map_mul' := fun g h => by
    refine Equiv.ext fun v => ?_
    show Matrix.mulVec ((g * h : GL (Fin 2) (ZMod 2)) : Matrix (Fin 2) (Fin 2) (ZMod 2)) v =
      Matrix.mulVec (g : Matrix (Fin 2) (Fin 2) (ZMod 2))
        (Matrix.mulVec (h : Matrix (Fin 2) (Fin 2) (ZMod 2)) v)
    rw [Matrix.mulVec_mulVec, Units.val_mul]

def tvT : GL (Fin 2) (ZMod 2) := tvU 2 2 0 1 (by decide)

example : (Equiv.Perm.sign : Equiv.Perm (Fin 2 → ZMod 2) →* ℤˣ) (permHom2 tvT) = (-1 : ℤˣ) := by
  decide +kernel


lemma sign_tvT : (Equiv.Perm.sign : Equiv.Perm (Fin 2 → ZMod 2) →* ℤˣ) (permHom2 tvT) = (-1 : ℤˣ) := by
  decide +kernel

noncomputable def fHom (m : ℕ) (h : 2 ∣ m) :
    GL (Fin 2) (ZMod m) →* (ZMod m)ˣ × ℤˣ :=
  (Matrix.GeneralLinearGroup.det : GL (Fin 2) (ZMod m) →* _).prod
    (((Equiv.Perm.sign : Equiv.Perm (Fin 2 → ZMod 2) →* ℤˣ).comp permHom2).comp
      (Matrix.GeneralLinearGroup.map (ZMod.castHom h (ZMod 2))))

lemma cast_unit_one (m : ℕ) (h : 2 ∣ m) (u : (ZMod m)ˣ) : ZMod.castHom h (ZMod 2) (u : ZMod m) = 1 := by
  have hu : IsUnit (ZMod.castHom h (ZMod 2) (u : ZMod m)) := u.isUnit.map _
  generalize ZMod.castHom h (ZMod 2) (u : ZMod m) = c at hu
  revert c; decide

def dU (m : ℕ) (u : (ZMod m)ˣ) : GL (Fin 2) (ZMod m) where
  val := !![(u : ZMod m), 0; 0, 1]
  inv := !![((u⁻¹ : (ZMod m)ˣ) : ZMod m), 0; 0, 1]
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma fHom_surj (m : ℕ) (h : 2 ∣ m) : Function.Surjective (fHom m h) := by
  have key : ∀ x : (ZMod m)ˣ × ℤˣ, x ∈ (fHom m h).range := by
    intro ⟨u, s⟩
    have h1 : ((u, 1) : (ZMod m)ˣ × ℤˣ) ∈ (fHom m h).range := by
      refine ⟨dU m u, ?_⟩
      have hmap : Matrix.GeneralLinearGroup.map (ZMod.castHom h (ZMod 2)) (dU m u) = 1 := by
        refine Units.ext (Matrix.ext fun i j => ?_)
        rw [Matrix.GeneralLinearGroup.map_apply]
        have h1 : (ZMod.cast (1 : ZMod m) : ZMod 2) = 1 := map_one (ZMod.castHom h (ZMod 2))
        fin_cases i <;> fin_cases j <;> simp [dU, cast_unit_one m h u, h1]
      have hdet : Matrix.GeneralLinearGroup.det (dU m u) = u := by
        refine Units.ext ?_
        simp [dU, Matrix.det_fin_two]
      simp [fHom, hmap, hdet]
    have h2 : ((1, -1) : (ZMod m)ˣ × ℤˣ) ∈ (fHom m h).range := by
      refine ⟨tvU 2 m 0 1 (by decide), ?_⟩
      have hmap : Matrix.GeneralLinearGroup.map (ZMod.castHom h (ZMod 2)) (tvU 2 m 0 1 (by decide)) = tvT := by
        refine Units.ext (Matrix.ext fun i j => ?_)
        rw [Matrix.GeneralLinearGroup.map_apply]
        have h1 : (ZMod.cast (1 : ZMod m) : ZMod 2) = 1 := map_one (ZMod.castHom h (ZMod 2))
        fin_cases i <;> fin_cases j <;> simp [tvT, tvU, h1, Matrix.single_apply]
      have hdet : Matrix.GeneralLinearGroup.det (tvU 2 m 0 1 (by decide)) = 1 := by
        refine Units.ext ?_
        simp [tvU, Matrix.det_fin_two, Matrix.single_apply]
      simp [fHom, hmap, hdet, sign_tvT]
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact h1
    · have := (fHom m h).range.mul_mem h1 h2
      simpa using this
  intro x; exact key x



def sqSub (A : Type*) [CommGroup A] : Subgroup A := (powMonoidHom 2 : A →* A).range

lemma mem_sqSub {A : Type*} [CommGroup A] (x : A) : x ∈ sqSub A ↔ ∃ y, y ^ 2 = x := by
  simp [sqSub]

lemma sqQ_two_nsmul {A : Type*} [CommGroup A] (x : Additive (A ⧸ sqSub A)) : 2 • x = 0 := by
  induction x using Additive.rec with
  | ofMul x =>
    induction x using QuotientGroup.induction_on with
    | H a =>
      rw [← ofMul_pow, ← ofMul_one]
      congr 1
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      exact (mem_sqSub _).2 ⟨a, rfl⟩

lemma index_sq_le {A : Type*} [CommGroup A] [Finite A] (S : Finset A)
    (hS : Subgroup.closure (S : Set A) = ⊤) : (sqSub A).index ≤ 2 ^ S.card := by
  classical
  letI : Module (ZMod 2) (Additive (A ⧸ sqSub A)) := AddCommGroup.zmodModule sqQ_two_nsmul
  let f : A → Additive (A ⧸ sqSub A) := fun a => Additive.ofMul (QuotientGroup.mk a)
  let T : Finset (Additive (A ⧸ sqSub A)) := S.image f
  have hspan : Submodule.span (ZMod 2) (T : Set (Additive (A ⧸ sqSub A))) = ⊤ := by
    rw [eq_top_iff]
    intro v hv0
    clear hv0
    induction v using Additive.rec with
    | ofMul x =>
      induction x using QuotientGroup.induction_on with
      | H a =>
        have ha : a ∈ Subgroup.closure (S : Set A) := by rw [hS]; trivial
        induction ha using Subgroup.closure_induction with
        | mem x hx => exact Submodule.subset_span (by simp only [T, Finset.coe_image]; exact ⟨x, hx, rfl⟩)
        | one => exact zero_mem _
        | mul x y _ _ hx hy => exact add_mem hx hy
        | inv x _ hx => exact neg_mem hx
  have h1 : Module.finrank (ZMod 2) (Additive (A ⧸ sqSub A)) ≤ T.card := by
    have := finrank_span_finset_le_card (R := ZMod 2) T
    rw [Set.finrank, hspan] at this
    simpa using this
  have h2 : T.card ≤ S.card := Finset.card_image_le
  have hfin : Module.Finite (ZMod 2) (Additive (A ⧸ sqSub A)) := inferInstance
  have h3 := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := Additive (A ⧸ sqSub A))
  have h4 : (sqSub A).index = Nat.card (Additive (A ⧸ sqSub A)) := rfl
  rw [h4, h3, Nat.card_zmod]
  exact Nat.pow_le_pow_right (by norm_num) (h1.trans h2)


lemma exists_gen_two_group {A : Type*} [CommGroup A] [Finite A] (s : ℕ) (hA : Nat.card A = 2 ^ s) :
    ∃ S : Finset A, Subgroup.closure (S : Set A) = ⊤ ∧ 2 ^ S.card ≤ (sqSub A).index := by
  classical
  letI : Module (ZMod 2) (Additive (A ⧸ sqSub A)) := AddCommGroup.zmodModule sqQ_two_nsmul
  let t := Module.finrank (ZMod 2) (Additive (A ⧸ sqSub A))
  let b := Module.finBasis (ZMod 2) (Additive (A ⧸ sqSub A))
  let a : Fin t → A := fun i => Quotient.out (Additive.toMul (b i))
  have hab : ∀ i, Additive.ofMul (QuotientGroup.mk (a i) : A ⧸ sqSub A) = b i := by
    intro i
    have : (QuotientGroup.mk (a i) : A ⧸ sqSub A) = Additive.toMul (b i) := Quotient.out_eq' _
    rw [this]; rfl
  let H := Subgroup.closure (Set.range a)
  have hspan : ∀ v : Additive (A ⧸ sqSub A), ∃ h ∈ H, Additive.ofMul (QuotientGroup.mk h : A ⧸ sqSub A) = v := by
    intro v
    have hv : v ∈ Submodule.span (ZMod 2) (Set.range b) := by rw [b.span_eq]; trivial
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact ⟨a i, Subgroup.subset_closure ⟨i, rfl⟩, hab i⟩
    | zero => exact ⟨1, one_mem _, rfl⟩
    | add x y _ _ hx hy =>
      obtain ⟨h1, hh1, e1⟩ := hx
      obtain ⟨h2, hh2, e2⟩ := hy
      exact ⟨h1 * h2, mul_mem hh1 hh2, by rw [← e1, ← e2]; rfl⟩
    | smul c x _ hx =>
      obtain ⟨h1, hh1, e1⟩ := hx
      rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) c with rfl | rfl
      · exact ⟨1, one_mem _, by rw [zero_smul]; rfl⟩
      · exact ⟨h1, hh1, by rw [one_smul]; exact e1⟩
  have hcov : ∀ x : A, ∃ h ∈ H, ∃ z : A, x = h * z ^ 2 := by
    intro x
    obtain ⟨h, hh, e⟩ := hspan (Additive.ofMul (QuotientGroup.mk x))
    refine ⟨h, hh, ?_⟩
    have e' : (QuotientGroup.mk h : A ⧸ sqSub A) = QuotientGroup.mk x := e
    have := (QuotientGroup.eq).1 e'
    obtain ⟨z, hz⟩ := (mem_sqSub _).1 this
    exact ⟨z, by rw [hz]; group⟩
  have hiter : ∀ i : ℕ, ∀ x : A, ∃ h ∈ H, ∃ y : A, x = h * y ^ (2 ^ i) := by
    intro i
    induction i with
    | zero => intro x; exact ⟨1, one_mem _, x, by simp⟩
    | succ i ih =>
      intro x
      obtain ⟨h, hh, y, rfl⟩ := ih x
      obtain ⟨h', hh', z, rfl⟩ := hcov y
      refine ⟨h * h' ^ (2 ^ i), mul_mem hh (pow_mem hh' _), z, ?_⟩
      rw [mul_pow, ← pow_mul, pow_succ', mul_assoc]
  have hH : H = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨h, hh, y, rfl⟩ := hiter s x
    have : y ^ (2 ^ s) = 1 := by rw [← hA]; exact pow_card_eq_one'
    rw [this, mul_one]; exact hh
  refine ⟨Finset.univ.image a, ?_, ?_⟩
  · have : ((Finset.univ.image a : Finset A) : Set A) = Set.range a := by simp
    rw [this]; exact hH
  · have h1 := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := Additive (A ⧸ sqSub A))
    have h4 : (sqSub A).index = Nat.card (Additive (A ⧸ sqSub A)) := rfl
    rw [h4, h1, Nat.card_zmod]
    calc 2 ^ (Finset.univ.image a).card ≤ 2 ^ t := by
          apply Nat.pow_le_pow_right (by norm_num)
          calc _ ≤ (Finset.univ : Finset (Fin t)).card := Finset.card_image_le
            _ = t := by simp
      _ = _ := rfl


def Qd (A : Type*) [CommGroup A] : Prop :=
  ∃ S : Finset A, Subgroup.closure (S : Set A) = ⊤ ∧ 2 ^ S.card ≤ (sqSub A).index

lemma Qd_equiv {A B : Type*} [CommGroup A] [CommGroup B] (e : A ≃* B) (h : Qd A) : Qd B := by
  classical
  obtain ⟨S, hS, hi⟩ := h
  refine ⟨S.image e, ?_, ?_⟩
  · have := MonoidHom.map_closure (e : A →* B) (S : Set A)
    rw [Finset.coe_image]
    change Subgroup.closure ((e : A →* B) '' (S : Set A)) = ⊤
    rw [← this, hS, ← MonoidHom.range_eq_map]
    exact MonoidHom.range_eq_top.mpr e.surjective
  · have : (sqSub A).map (e : A →* B) = sqSub B := by
      ext y
      rw [Subgroup.mem_map, mem_sqSub]
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨z, rfl⟩ := (mem_sqSub x).1 hx
        exact ⟨e z, by simp⟩
      · rintro ⟨z, rfl⟩
        exact ⟨(e.symm z) ^ 2, (mem_sqSub _).2 ⟨_, rfl⟩, by simp⟩
    rw [← this, Subgroup.index_map_equiv]
    exact (Nat.pow_le_pow_right (by norm_num) Finset.card_image_le).trans hi

lemma Qd_prod {A B : Type*} [CommGroup A] [CommGroup B] (hA : Qd A) (hB : Qd B) : Qd (A × B) := by
  classical
  obtain ⟨S, hS, hi⟩ := hA
  obtain ⟨T, hT, hj⟩ := hB
  refine ⟨S.image (fun a => (a, 1)) ∪ T.image (fun b => (1, b)), ?_, ?_⟩
  · set C := Subgroup.closure (↑(S.image (fun a => (a, (1 : B))) ∪ T.image (fun b => ((1 : A), b))) : Set (A × B)) with hC
    have h1 : ∀ a : A, ((a, (1 : B)) : A × B) ∈ C := by
      intro a
      have ha : a ∈ Subgroup.closure (S : Set A) := by rw [hS]; trivial
      have hle : Subgroup.closure (S : Set A) ≤ C.comap (MonoidHom.inl A B) := by
        rw [Subgroup.closure_le]
        intro x hx
        exact Subgroup.subset_closure (by simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image]; exact Or.inl ⟨x, hx, rfl⟩)
      exact hle ha
    have h2 : ∀ b : B, (((1 : A), b) : A × B) ∈ C := by
      intro b
      have hb : b ∈ Subgroup.closure (T : Set B) := by rw [hT]; trivial
      have hle : Subgroup.closure (T : Set B) ≤ C.comap (MonoidHom.inr A B) := by
        rw [Subgroup.closure_le]
        intro x hx
        exact Subgroup.subset_closure (by simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image]; exact Or.inr ⟨x, hx, rfl⟩)
      exact hle hb
    rw [eq_top_iff]
    rintro ⟨a, b⟩ _
    have := mul_mem (h1 a) (h2 b)
    simpa using this
  · have hsq : sqSub (A × B) = (sqSub A).prod (sqSub B) := by
      ext ⟨a, b⟩
      rw [mem_sqSub, Subgroup.mem_prod, mem_sqSub, mem_sqSub]
      constructor
      · rintro ⟨⟨y, z⟩, h⟩
        exact ⟨⟨y, congrArg Prod.fst h⟩, ⟨z, congrArg Prod.snd h⟩⟩
      · rintro ⟨⟨y, hy⟩, ⟨z, hz⟩⟩
        exact ⟨(y, z), by simp [hy, hz]⟩
    rw [hsq, Subgroup.index_prod]
    calc 2 ^ (S.image (fun a => (a, (1 : B))) ∪ T.image (fun b => ((1 : A), b))).card
        ≤ 2 ^ (S.card + T.card) := by
          apply Nat.pow_le_pow_right (by norm_num)
          calc _ ≤ (S.image (fun a => (a, (1 : B)))).card + (T.image (fun b => ((1 : A), b))).card :=
                Finset.card_union_le _ _
            _ ≤ _ := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 ^ S.card * 2 ^ T.card := pow_add _ _ _
      _ ≤ _ := Nat.mul_le_mul hi hj


lemma Qd_cyclic_even {A : Type*} [CommGroup A] [Finite A] [IsCyclic A] (h : 2 ∣ Nat.card A) :
    Qd A := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := A)
  refine ⟨{g}, ?_, ?_⟩
  · rw [Finset.coe_singleton, eq_top_iff]
    intro x _
    rw [← Subgroup.zpowers_eq_closure]
    exact hg x
  · have hne : (sqSub A).index ≠ 0 := Subgroup.index_ne_zero_of_finite
    have h1 : (sqSub A).index ≠ 1 := by
      intro h1
      rw [Subgroup.index_eq_one] at h1
      have : g ∈ sqSub A := by rw [h1]; trivial
      obtain ⟨y, hy⟩ := (mem_sqSub g).1 this
      obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hg y)
      have e : g ^ (i * 2) = g ^ (1 : ℤ) := by
        rw [_root_.zpow_mul]; simpa using hy
      have hord : orderOf g = Nat.card A := orderOf_eq_card_of_forall_mem_zpowers hg
      have hm := (zpow_eq_zpow_iff_modEq).1 e
      have hd := (Int.modEq_iff_dvd).1 hm
      have h2 : (2 : ℤ) ∣ (orderOf g : ℤ) := by rw [hord]; exact_mod_cast h
      have := h2.trans hd
      omega
    simp only [Finset.card_singleton, pow_one]
    omega


lemma Qd_units (m : ℕ) : Qd (ZMod m)ˣ := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | prime_pow p n hp hn =>
    haveI : Fact p.Prime := ⟨hp⟩
    haveI : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
    have hcard : Nat.card (ZMod (p ^ n))ˣ = p ^ (n - 1) * (p - 1) := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow hp hn]
    rcases hp.eq_two_or_odd' with rfl | hodd
    · exact exists_gen_two_group (A := (ZMod (2 ^ n))ˣ) (n - 1) (by rw [hcard]; simp)
    · haveI := ZMod.isCyclic_units_of_prime_pow p hp (by rintro rfl; exact absurd hodd (by decide)) n
      apply Qd_cyclic_even
      rw [hcard]
      obtain ⟨k, hk⟩ := hodd
      exact Dvd.dvd.mul_left ⟨k, by omega⟩ _
  | zero =>
    haveI : Finite (ZMod 0)ˣ := inferInstanceAs (Finite ℤˣ)
    refine exists_gen_two_group (A := (ZMod 0)ˣ) 1 ?_
    show Nat.card ℤˣ = 2 ^ 1
    rw [Nat.card_eq_fintype_card]
    exact (by decide : Fintype.card ℤˣ = 2 ^ 1)
  | one =>
    haveI : Finite (ZMod 1)ˣ := inferInstance
    refine exists_gen_two_group (A := (ZMod 1)ˣ) 0 ?_
    rw [Nat.card_eq_one_iff_unique.2]
    · rfl
    · exact ⟨inferInstance, ⟨1⟩⟩
  | coprime a b ha hb hab iha ihb =>
    haveI : NeZero a := ⟨by omega⟩
    haveI : NeZero b := ⟨by omega⟩
    exact Qd_equiv ((Units.mapEquiv (ZMod.chineseRemainder hab).toMulEquiv).trans
      MulEquiv.prodUnits).symm (Qd_prod iha ihb)


lemma sqSub_prod {A B : Type*} [CommGroup A] [CommGroup B] :
    sqSub (A × B) = (sqSub A).prod (sqSub B) := by
  ext ⟨a, b⟩
  rw [mem_sqSub, Subgroup.mem_prod, mem_sqSub, mem_sqSub]
  constructor
  · rintro ⟨⟨y, z⟩, h⟩
    exact ⟨⟨y, congrArg Prod.fst h⟩, ⟨z, congrArg Prod.snd h⟩⟩
  · rintro ⟨⟨y, hy⟩, ⟨z, hz⟩⟩
    exact ⟨(y, z), by simp [hy, hz]⟩

lemma index_sq_int : (sqSub ℤˣ).index = 2 := by
  have : sqSub ℤˣ = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨y, rfl⟩ := (mem_sqSub x).1 hx
    rcases Int.units_eq_one_or y with rfl | rfl <;> simp
  rw [this, Subgroup.index_bot, Nat.card_eq_fintype_card]
  decide

lemma child_rank (m : ℕ) (hm : 2 ≤ m) (h2 : 2 ∣ m) :
    unitRank m + 1 ≤ grank ((ZMod m)ˣ × ℤˣ) := by
  classical
  haveI : NeZero m := ⟨by omega⟩
  obtain ⟨S, hS, hi⟩ := Qd_units m
  have hr : unitRank m ≤ S.card := Nat.sInf_le ⟨S, rfl, hS⟩
  have hne : {k : ℕ | ∃ T : Finset ((ZMod m)ˣ × ℤˣ), T.card = k ∧
      Subgroup.closure (T : Set ((ZMod m)ˣ × ℤˣ)) = ⊤}.Nonempty :=
    ⟨_, Finset.univ, rfl, by simp⟩
  obtain ⟨T, hT, hcl⟩ := Nat.sInf_mem hne
  have h1 := index_sq_le T hcl
  rw [sqSub_prod, Subgroup.index_prod, index_sq_int, hT] at h1
  have h3 : 2 ^ (S.card + 1) ≤ 2 ^ (grank ((ZMod m)ˣ × ℤˣ)) := by
    rw [pow_succ]
    exact (Nat.mul_le_mul_right 2 hi).trans h1
  have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 h3
  omega



lemma fHom_scalar (m : ℕ) (h : 2 ∣ m) (u : (ZMod m)ˣ) :
    fHom m h (Matrix.GeneralLinearGroup.scalar (Fin 2) u) = (u ^ 2, 1) := by
  have hmap : Matrix.GeneralLinearGroup.map (ZMod.castHom h (ZMod 2))
      (Matrix.GeneralLinearGroup.scalar (Fin 2) u) = 1 := by
    refine Units.ext (Matrix.ext fun i j => ?_)
    rw [Matrix.GeneralLinearGroup.map_apply]
    have h1 : (ZMod.cast (1 : ZMod m) : ZMod 2) = 1 := map_one (ZMod.castHom h (ZMod 2))
    have h2 := cast_unit_one m h u
    fin_cases i <;> fin_cases j <;> simp_all [Matrix.GeneralLinearGroup.scalar, Matrix.one_apply]
  have hdet : Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.scalar (Fin 2) u) = u ^ 2 := by
    refine Units.ext ?_
    simp [Matrix.GeneralLinearGroup.scalar, Matrix.det_fin_two, pow_two]
  simp [fHom, hmap, hdet]

noncomputable def qHom (m : ℕ) (h : 2 ∣ m) :
    GL (Fin 2) (ZMod m) →* (((ZMod m)ˣ × ℤˣ) ⧸ sqSub ((ZMod m)ˣ × ℤˣ)) :=
  (QuotientGroup.mk' (sqSub ((ZMod m)ˣ × ℤˣ))).comp (fHom m h)

lemma center_le (m : ℕ) (h : 2 ∣ m) :
    Subgroup.center (GL (Fin 2) (ZMod m)) ≤ (qHom m h).ker := by
  intro z hz
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hz
  obtain ⟨u, rfl⟩ := hz
  rw [MonoidHom.mem_ker]
  show QuotientGroup.mk' (sqSub ((ZMod m)ˣ × ℤˣ)) (fHom m h _) = 1
  rw [fHom_scalar, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  exact (mem_sqSub _).2 ⟨(u, 1), by simp [pow_two]⟩

noncomputable def pHom (m : ℕ) (h : 2 ∣ m) :
    PGLnm 2 m →* (((ZMod m)ˣ × ℤˣ) ⧸ sqSub ((ZMod m)ˣ × ℤˣ)) :=
  QuotientGroup.lift (Subgroup.center (GL (Fin 2) (ZMod m))) (qHom m h) (center_le m h)

instance pgl_fin (m : ℕ) [NeZero m] : Finite (PGLnm 2 m) :=
  Finite.of_surjective (QuotientGroup.mk : GL (Fin 2) (ZMod m) → PGLnm 2 m) QuotientGroup.mk_surjective

lemma pHom_surj (m : ℕ) (h : 2 ∣ m) : Function.Surjective (pHom m h) := by
  intro q
  induction q using QuotientGroup.induction_on with
  | H a =>
    obtain ⟨g, rfl⟩ := fHom_surj m h a
    exact ⟨(QuotientGroup.mk g : PGLnm 2 m), rfl⟩

lemma sqSub_quot_bot {A : Type*} [CommGroup A] : sqSub (A ⧸ sqSub A) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨y, rfl⟩ := (mem_sqSub x).1 hx
  induction y using QuotientGroup.induction_on with
  | H a =>
    rw [← QuotientGroup.mk_pow, Subgroup.mem_bot, QuotientGroup.eq_one_iff]
    exact (mem_sqSub _).2 ⟨a, rfl⟩

theorem main (m : ℕ) (hm : 2 ≤ m) (he : 2 ∣ m) :
    projUnitRank 2 m + 1 ≤ grank (PGLnm 2 m) := by
  classical
  haveI : NeZero m := ⟨by omega⟩
  obtain ⟨S, hS, hi⟩ := Qd_units m
  have hr : unitRank m ≤ S.card := Nat.sInf_le ⟨S, rfl, hS⟩
  have hr2 : projUnitRank 2 m ≤ unitRank m :=
    grank_le_of_surj (QuotientGroup.mk' (powSubgroup 2 m)) (QuotientGroup.mk'_surjective _)
  set Q := (((ZMod m)ˣ × ℤˣ) ⧸ sqSub ((ZMod m)ˣ × ℤˣ)) with hQ
  have hgq : grank Q ≤ grank (PGLnm 2 m) := grank_le_of_surj (pHom m he) (pHom_surj m he)
  have hne : {k : ℕ | ∃ T : Finset Q, T.card = k ∧ Subgroup.closure (T : Set Q) = ⊤}.Nonempty :=
    ⟨_, Finset.univ, rfl, by simp⟩
  obtain ⟨T, hT, hcl⟩ := Nat.sInf_mem hne
  have h1 := index_sq_le T hcl
  rw [sqSub_quot_bot, Subgroup.index_bot] at h1
  have h2 : Nat.card Q = (sqSub ((ZMod m)ˣ × ℤˣ)).index := rfl
  rw [h2, sqSub_prod, Subgroup.index_prod, index_sq_int] at h1
  have h3 : 2 ^ (S.card + 1) ≤ 2 ^ (grank Q) := by
    have : grank Q = T.card := hT.symm
    rw [this, pow_succ]
    calc 2 ^ S.card * 2 ≤ (sqSub (ZMod m)ˣ).index * 2 := Nat.mul_le_mul_right 2 hi
      _ ≤ _ := h1
  have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 h3
  omega

end Aird2026

theorem solution (m : ℕ) (hm : 2 ≤ m) (he : 2 ∣ m) :
    Aird2026.projUnitRank 2 m + 1 ≤ Aird2026.grank (Aird2026.PGLnm 2 m) :=
  Aird2026.main m hm he
