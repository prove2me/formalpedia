-- Prove2me | solution 1 for Aird2026.lem_elem_generate
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T17:43:17.45611+00:00
-- url     : https://prove2.me/submissions/ab7c275d-21a2-4e7d-99d1-88d0dde8fb91

import Definitions.hex_67.hex_f2.Def_Aird2026_Defs
import Mathlib
set_option autoImplicit false
namespace Aird2026
open Matrix
open scoped MatrixGroups commutatorElement


def Egen (n m : ℕ) : Subgroup (SpecialLinearGroup (Fin n) (ZMod m)) :=
  Subgroup.closure {g | ∃ (i j : Fin n) (a : ZMod m) (h : i ≠ j), g = SpecialLinearGroup.transvection h a}

lemma tv_mem {n m : ℕ} {i j : Fin n} (h : i ≠ j) (a : ZMod m) :
    SpecialLinearGroup.transvection h a ∈ Egen n m :=
  Subgroup.subset_closure ⟨i, j, a, h, rfl⟩

lemma nc_aux {A : Type*} [Ring A] (X Y Z : A) (hXX : X * X = 0) (hYY : Y * Y = 0)
    (hYX : Y * X = 0) (hXY : X * Y = Z) (hZX : Z * X = 0) (hZY : Z * Y = 0) (hXZ : X * Z = 0)
    (hYZ : Y * Z = 0) (hZZ : Z * Z = 0) :
    (1 + X) * (1 + Y) * (1 + -X) * (1 + -Y) = 1 + Z := by
  have h1 : (1 + X) * (1 + Y) = 1 + X + Y + Z := by
    simp only [mul_add, add_mul, mul_one, one_mul, hXY]; abel
  have h2 : (1 + -X) * (1 + -Y) = 1 + -X + -Y + Z := by
    simp only [mul_add, add_mul, mul_one, one_mul, mul_neg, neg_mul, neg_neg, hXY]; abel
  rw [mul_assoc, h1, h2]
  simp only [mul_add, add_mul, mul_one, one_mul, mul_neg, neg_mul, neg_neg, hXX, hYY, hYX, hXY,
    hZX, hZY, hXZ, hYZ, hZZ]
  abel

lemma comm_tv {n m : ℕ} {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (a b : ZMod m) :
    ⁅SpecialLinearGroup.transvection hij a, SpecialLinearGroup.transvection hjk b⁆
      = SpecialLinearGroup.transvection hik (a * b) := by
  rw [commutatorElement_def, SpecialLinearGroup.transvection_inv, SpecialLinearGroup.transvection_inv]
  apply Subtype.ext
  have e1 : ∀ (p q r s : Fin n) (x y : ZMod m), q ≠ r → single p q x * single r s y = 0 :=
    fun p q r s x y h => by simp [h]
  have hkj : k ≠ j := hjk.symm
  have hji : j ≠ i := hij.symm
  have hki : k ≠ i := hik.symm
  have hjk' := hjk.symm
  have hij' := hij
  have key := nc_aux (single i j a) (single j k b) (single i k (a * b))
    (e1 _ _ _ _ _ _ (by assumption)) (e1 _ _ _ _ _ _ (by assumption)) (e1 _ _ _ _ _ _ (by assumption)) (by simp)
    (e1 _ _ _ _ _ _ (by assumption)) (e1 _ _ _ _ _ _ (by assumption)) (e1 _ _ _ _ _ _ (by assumption)) (e1 _ _ _ _ _ _ (by assumption))
    (e1 _ _ _ _ _ _ (by assumption))
  simpa [SpecialLinearGroup.transvection_coe, Matrix.single_neg] using key


lemma exists_third {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) : ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
  by_contra hcon
  push_neg at hcon
  have : (Finset.univ : Finset (Fin n)) ⊆ {i, j} := by
    intro k _
    by_cases hk : k = i
    · simp [hk]
    · simp [hcon k hk]
  have h2 := Finset.card_le_card this
  have h3 : ({i, j} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
  simp at h2
  omega

lemma egen_le_comm {n m : ℕ} (hn : 3 ≤ n) : Egen n m ≤ commutator (SpecialLinearGroup (Fin n) (ZMod m)) := by
  unfold Egen
  rw [Subgroup.closure_le]
  rintro g ⟨i, j, a, h, rfl⟩
  obtain ⟨k, hki, hkj⟩ := exists_third hn i j
  have := comm_tv (m := m) (Ne.symm hki) hkj h a 1
  rw [mul_one] at this
  rw [← this]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)


def Step (n m k : ℕ) (v w : Fin n → ZMod m) : Prop :=
  ∃ (i j : Fin n) (a : ZMod m) , i ≠ j ∧ k ≤ j.val ∧ w = v + (a * v j) • (Pi.single i 1 : Fin n → ZMod m)

abbrev Reach (n m k : ℕ) := Relation.ReflTransGen (Step n m k)

lemma tv_mulVec {n m : ℕ} {i j : Fin n} (h : i ≠ j) (a : ZMod m) (v : Fin n → ZMod m) :
    ((SpecialLinearGroup.transvection h a : SpecialLinearGroup (Fin n) (ZMod m)) : Matrix (Fin n) (Fin n) (ZMod m)) *ᵥ v
      = v + (a * v j) • (Pi.single i 1 : Fin n → ZMod m) := by
  rw [SpecialLinearGroup.transvection_coe, Matrix.add_mulVec, Matrix.one_mulVec]
  congr 1
  ext l
  simp [Matrix.mulVec, dotProduct, Matrix.single_apply, Pi.single_apply]
  by_cases hl : i = l
  · subst hl; simp
  · simp [hl, Ne.symm hl]

lemma reach_group {n m k : ℕ} {v w : Fin n → ZMod m} (h : Reach n m k v w) :
    ∃ g ∈ Egen n m, (∀ c : Fin n, c.val < k → (g : Matrix (Fin n) (Fin n) (ZMod m)) *ᵥ (Pi.single c 1 : Fin n → ZMod m) = Pi.single c 1) ∧
      (g : Matrix (Fin n) (Fin n) (ZMod m)) *ᵥ v = w := by
  induction h with
  | refl =>
    refine ⟨1, Subgroup.one_mem _, fun c _ => ?_, ?_⟩
    · show (1 : Matrix (Fin n) (Fin n) (ZMod m)) *ᵥ _ = _
      rw [Matrix.one_mulVec]
    · show (1 : Matrix (Fin n) (Fin n) (ZMod m)) *ᵥ _ = _
      rw [Matrix.one_mulVec]
  | tail _ hs ih =>
    obtain ⟨g, hg, hf, hv⟩ := ih
    obtain ⟨i, j, a, hij, hjk, rfl⟩ := hs
    refine ⟨SpecialLinearGroup.transvection hij a * g, Subgroup.mul_mem _ (tv_mem hij a) hg, ?_, ?_⟩
    · intro c hc
      show (((SpecialLinearGroup.transvection hij a : SpecialLinearGroup (Fin n) (ZMod m)) : Matrix (Fin n) (Fin n) (ZMod m)) * (g : Matrix (Fin n) (Fin n) (ZMod m))) *ᵥ _ = _
      rw [← Matrix.mulVec_mulVec, hf c hc, tv_mulVec]
      have hcj : j ≠ c := by intro h; subst h; omega
      simp [Pi.single_apply, hcj]
    · show (((SpecialLinearGroup.transvection hij a : SpecialLinearGroup (Fin n) (ZMod m)) : Matrix (Fin n) (Fin n) (ZMod m)) * (g : Matrix (Fin n) (Fin n) (ZMod m))) *ᵥ _ = _
      rw [← Matrix.mulVec_mulVec, hv, tv_mulVec]


def Tail (n m k : ℕ) (v : Fin n → ZMod m) : Ideal (ZMod m) :=
  Ideal.span (v '' {l : Fin n | k ≤ l.val})

lemma step_tail_le {n m k : ℕ} {v w : Fin n → ZMod m} (h : Step n m k v w) :
    Tail n m k w ≤ Tail n m k v := by
  obtain ⟨i, j, a, hij, hjk, rfl⟩ := h
  unfold Tail
  rw [Ideal.span_le]
  rintro x ⟨l, hl, rfl⟩
  have hj : v j ∈ Ideal.span (v '' {l : Fin n | k ≤ l.val}) := Ideal.subset_span ⟨j, hjk, rfl⟩
  have hl' : v l ∈ Ideal.span (v '' {l : Fin n | k ≤ l.val}) := Ideal.subset_span ⟨l, hl, rfl⟩
  by_cases hli : l = i
  · subst hli
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    exact Ideal.add_mem _ hl' (Ideal.mul_mem_left _ _ hj)
  · simpa [Pi.single_apply, hli] using hl'

lemma step_symm {n m k : ℕ} {v w : Fin n → ZMod m} (h : Step n m k v w) : Step n m k w v := by
  obtain ⟨i, j, a, hij, hjk, rfl⟩ := h
  refine ⟨i, j, -a, hij, hjk, ?_⟩
  funext l
  by_cases hli : l = i
  · subst hli; simp [hij.symm]
  · simp [Pi.single_apply, hli]

lemma reach_tail {n m k : ℕ} {v w : Fin n → ZMod m} (h : Reach n m k v w) :
    Tail n m k w = Tail n m k v := by
  induction h with
  | refl => rfl
  | tail _ hs ih => exact le_antisymm (ih ▸ step_tail_le hs) (ih ▸ step_tail_le (step_symm hs))


/-- one Euclidean reduction step on integer lifts -/
lemma euclid_step {n m k : ℕ} (x : Fin n → ℤ) (a b : Fin n) (hab : a ≠ b) (hb : k ≤ b.val)
    (v : Fin n → ZMod m) (hv : ∀ j, v j = (x j : ZMod m)) :
    ∃ v' : Fin n → ZMod m, Step n m k v v' ∧
      ∀ j, v' j = ((Function.update x a (x a % x b) j : ℤ) : ZMod m) := by
  refine ⟨v + (((-(x a / x b) : ℤ) : ZMod m) * v b) • (Pi.single a 1 : Fin n → ZMod m),
    ⟨a, b, ((-(x a / x b) : ℤ) : ZMod m), hab, hb, rfl⟩, ?_⟩
  intro j
  by_cases hj : j = a
  · subst hj
    have := Int.emod_def (x j) (x b)
    simp [hv, Function.update, this]
    ring
  · simp [hv, hj, Function.update_of_ne hj]


lemma reduce_pair {n m k : ℕ} (x : Fin n → ℤ) (a b : Fin n) (hab : a ≠ b) (ha : k ≤ a.val)
    (hb : k ≤ b.val) (hxb : x b ≠ 0) (hle : (x b).natAbs ≤ (x a).natAbs)
    (v : Fin n → ZMod m) (hv : ∀ j, v j = (x j : ZMod m)) :
    ∃ (x' : Fin n → ℤ) (v' : Fin n → ZMod m), Step n m k v v' ∧ (∀ j, v' j = (x' j : ZMod m)) ∧
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => k ≤ j.val), (x' j).natAbs
        < ∑ j ∈ Finset.univ.filter (fun j : Fin n => k ≤ j.val), (x j).natAbs := by
  obtain ⟨v', hs, hv'⟩ := euclid_step (k := k) x a b hab hb v hv
  refine ⟨Function.update x a (x a % x b), v', hs, hv', ?_⟩
  apply Finset.sum_lt_sum
  · intro j hj
    by_cases hja : j = a
    · subst hja
      have h0 := Int.emod_nonneg (x j) hxb
      have h1 := Int.emod_lt (x j) hxb
      simp only [Function.update_self]
      omega
    · simp [Function.update_of_ne hja]
  · refine ⟨a, by simp [ha], ?_⟩
    have h0 := Int.emod_nonneg (x a) hxb
    have h1 := Int.emod_lt (x a) hxb
    simp only [Function.update_self]
    omega

lemma euclid {n m k : ℕ} (hk : k < n) :
    ∀ N : ℕ, ∀ (x : Fin n → ℤ) (v : Fin n → ZMod m), (∀ j, v j = (x j : ZMod m)) →
      (∑ j ∈ Finset.univ.filter (fun j : Fin n => k ≤ j.val), (x j).natAbs) ≤ N →
      ∃ (w : Fin n → ZMod m) (i0 : Fin n), Reach n m k v w ∧ k ≤ i0.val ∧
        ∀ j : Fin n, k ≤ j.val → j ≠ i0 → w j = 0 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro x v hv hN
  by_cases hp : ∃ a b : Fin n, k ≤ a.val ∧ k ≤ b.val ∧ a ≠ b ∧ x a ≠ 0 ∧ x b ≠ 0
  · obtain ⟨a, b, ha, hb, hab, hxa, hxb⟩ := hp
    have key : ∃ (x' : Fin n → ℤ) (v' : Fin n → ZMod m), Step n m k v v' ∧
        (∀ j, v' j = (x' j : ZMod m)) ∧
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => k ≤ j.val), (x' j).natAbs
          < ∑ j ∈ Finset.univ.filter (fun j : Fin n => k ≤ j.val), (x j).natAbs := by
      rcases le_total (x b).natAbs (x a).natAbs with h | h
      · exact reduce_pair x a b hab ha hb hxb h v hv
      · exact reduce_pair x b a hab.symm hb ha hxa h v hv
    obtain ⟨x', v', hs, hv', hlt⟩ := key
    obtain ⟨w, i0, hr, h1, h2⟩ := ih _ (lt_of_lt_of_le hlt hN) x' v' hv' le_rfl
    exact ⟨w, i0, Relation.ReflTransGen.head hs hr, h1, h2⟩
  · push_neg at hp
    by_cases hq : ∃ i : Fin n, k ≤ i.val ∧ x i ≠ 0
    · obtain ⟨i0, h1, h2⟩ := hq
      refine ⟨v, i0, Relation.ReflTransGen.refl, h1, fun j hj hji => ?_⟩
      by_contra hne
      have : x j ≠ 0 := fun h => hne (by rw [hv, h]; simp)
      exact h2 (hp j i0 hj h1 hji this)
    · push_neg at hq
      refine ⟨v, ⟨k, hk⟩, Relation.ReflTransGen.refl, le_rfl, fun j hj _ => ?_⟩
      rw [hv, hq j hj]; simp


lemma clear_head {n m k : ℕ} (w : Fin n → ZMod m) (i0 : Fin n) (hi0 : k ≤ i0.val) (u : (ZMod m)ˣ)
    (hu : w i0 = u) :
    ∀ s : Finset (Fin n), (∀ r ∈ s, r.val < k) →
      Reach n m k w (fun l => if l ∈ s then 0 else w l) := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simpa using Relation.ReflTransGen.refl
  | insert r s hr ih =>
    intro hs
    have hrk : r.val < k := hs r (Finset.mem_insert_self _ _)
    have hne : r ≠ i0 := by intro h; subst h; omega
    have ih' := ih (fun q hq => hs q (Finset.mem_insert_of_mem hq))
    refine Relation.ReflTransGen.tail ih' ⟨r, i0, -(w r * ((u⁻¹ : (ZMod m)ˣ) : ZMod m)), hne, hi0, ?_⟩
    funext l
    have hi0s : i0 ∉ s := fun h => by have := hs i0 (Finset.mem_insert_of_mem h); omega
    by_cases hl : l = r
    · subst hl
      simp [hr, hne.symm, hi0s, hu, mul_assoc]
    · simp [hl, hi0s, Pi.single_apply]


lemma colA {n m k : ℕ} (hk : k < n) (v : Fin n → ZMod m) (hU : Tail n m k v = ⊤) :
    ∃ (i0 : Fin n) (u : (ZMod m)ˣ), k ≤ i0.val ∧ Reach n m k v (Pi.single i0 (u : ZMod m)) := by
  choose x hx using fun j => ZMod.intCast_surjective (v j)
  obtain ⟨w, i0, hr, hi0, hw⟩ :=
    euclid hk _ x v (fun j => (hx j).symm) le_rfl
  have hT : Tail n m k w = ⊤ := by rw [reach_tail hr]; exact hU
  have hsp : Ideal.span {w i0} = ⊤ := by
    rw [eq_top_iff, ← hT]
    unfold Tail
    rw [Ideal.span_le]
    rintro y ⟨l, hl, rfl⟩
    by_cases hli : l = i0
    · subst hli; exact Ideal.subset_span rfl
    · rw [hw l hl hli]; exact Ideal.zero_mem _
  have hunit : IsUnit (w i0) := Ideal.span_singleton_eq_top.1 hsp
  obtain ⟨u, hu⟩ := hunit
  have hcl := clear_head w i0 hi0 u hu.symm (Finset.univ.filter (fun l : Fin n => l.val < k))
    (by intro r hr; simpa using hr)
  refine ⟨i0, u, hi0, hr.trans ?_⟩
  convert hcl using 1
  funext l
  by_cases hl : l.val < k
  · have : l ≠ i0 := by intro h; subst h; omega
    simp [hl, Pi.single_apply, this]
  · by_cases hli : l = i0
    · subst hli; simp [hl, hu]
    · simp [hl, hli, hw l (by omega) hli]


lemma reach_add {n m k : ℕ} {v w : Fin n → ZMod m} (h : Reach n m k v w) (i j : Fin n) (a : ZMod m)
    (hij : i ≠ j) (hj : k ≤ j.val) (w' : Fin n → ZMod m)
    (hw' : w' = w + (a * w j) • (Pi.single i 1 : Fin n → ZMod m)) : Reach n m k v w' :=
  Relation.ReflTransGen.tail h ⟨i, j, a, hij, hj, hw'⟩

lemma colB {n m k : ℕ} (hk : k < n) (v : Fin n → ZMod m) (hU : Tail n m k v = ⊤) :
    Reach n m k v (Pi.single ⟨k, hk⟩ 1) ∨
      (k + 1 = n ∧ ∃ u : (ZMod m)ˣ, Reach n m k v (Pi.single ⟨k, hk⟩ (u : ZMod m))) := by
  obtain ⟨i0, u, hi0, hr⟩ := colA hk v hU
  set K : Fin n := ⟨k, hk⟩ with hK
  by_cases hik : i0 = K
  · subst hik
    by_cases hn : k + 1 < n
    · left
      set J : Fin n := ⟨k + 1, hn⟩ with hJ
      have hJK : J ≠ K := by intro h; have := congrArg Fin.val h; simp [hJ, hK] at this
      have r1 := reach_add hr J K ((u⁻¹ : (ZMod m)ˣ) : ZMod m) hJK hi0 _ rfl
      have r2 := reach_add r1 K J (1 - (u : ZMod m)) hJK.symm (by simp [hJ]) _ rfl
      have r3 := reach_add r2 J K (-1) hJK hi0 _ rfl
      convert r3 using 1
      funext l
      by_cases h1 : l = K
      · subst h1; simp [hJK.symm, Pi.single_apply]
      · by_cases h2 : l = J
        · subst h2; simp [hJK, Pi.single_apply]
        · simp [h1, h2, Pi.single_apply]
    · right
      exact ⟨by omega, u, hr⟩
  · left
    have hKi : K ≠ i0 := fun h => hik h.symm
    have r1 := reach_add hr K i0 ((u⁻¹ : (ZMod m)ˣ) : ZMod m) hKi hi0 _ rfl
    have r2 := reach_add r1 i0 K (-(u : ZMod m)) hik (le_rfl) _ rfl
    convert r2 using 1
    funext l
    by_cases h1 : l = i0
    · subst h1; simp [hKi, Pi.single_apply]
    · by_cases h2 : l = K
      · subst h2; simp [hik, Pi.single_apply]
      · simp [h1, h2, Pi.single_apply]


lemma sl_inv_mul {n m : ℕ} (A : SpecialLinearGroup (Fin n) (ZMod m)) :
    ((A⁻¹ : SpecialLinearGroup (Fin n) (ZMod m)) : Matrix (Fin n) (Fin n) (ZMod m)) *
      (A : Matrix (Fin n) (Fin n) (ZMod m)) = 1 := by
  show Matrix.adjugate (A : Matrix (Fin n) (Fin n) (ZMod m)) * (A : Matrix (Fin n) (Fin n) (ZMod m)) = 1
  rw [Matrix.adjugate_mul, A.2, one_smul]

lemma tail_top {n m k : ℕ} (hk : k < n) (A : SpecialLinearGroup (Fin n) (ZMod m))
    (hA : ∀ c : Fin n, c.val < k →
      (A : Matrix (Fin n) (Fin n) (ZMod m)) *ᵥ (Pi.single c 1 : Fin n → ZMod m) = Pi.single c 1) :
    Tail n m k ((A : Matrix (Fin n) (Fin n) (ZMod m)) *ᵥ (Pi.single ⟨k, hk⟩ 1 : Fin n → ZMod m)) = ⊤ := by
  set v := (A : Matrix (Fin n) (Fin n) (ZMod m)) *ᵥ (Pi.single ⟨k, hk⟩ 1 : Fin n → ZMod m) with hv
  have hBA : ((A⁻¹ : SpecialLinearGroup (Fin n) (ZMod m)) : Matrix (Fin n) (Fin n) (ZMod m)) *ᵥ v
      = Pi.single ⟨k, hk⟩ 1 := by
    rw [hv, Matrix.mulVec_mulVec]
    have := sl_inv_mul A
    rw [this, Matrix.one_mulVec]
  have hB0 : ∀ j : Fin n, j.val < k →
      ((A⁻¹ : SpecialLinearGroup (Fin n) (ZMod m)) : Matrix (Fin n) (Fin n) (ZMod m)) ⟨k, hk⟩ j = 0 := by
    intro j hj
    have e1 : ((A⁻¹ : SpecialLinearGroup (Fin n) (ZMod m)) : Matrix (Fin n) (Fin n) (ZMod m)) *ᵥ
        (Pi.single j 1 : Fin n → ZMod m) = Pi.single j 1 := by
      have := congrArg (fun y => ((A⁻¹ : SpecialLinearGroup (Fin n) (ZMod m)) : Matrix (Fin n) (Fin n) (ZMod m)) *ᵥ y) (hA j hj)
      simp only at this
      rw [Matrix.mulVec_mulVec] at this
      have h2 := sl_inv_mul A
      rw [h2, Matrix.one_mulVec] at this
      exact this.symm
    have := congrFun e1 ⟨k, hk⟩
    have hne : (⟨k, hk⟩ : Fin n) ≠ j := by intro h; have := congrArg Fin.val h; simp at this; omega
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply, hne] using this
  have h1 := congrFun hBA ⟨k, hk⟩
  rw [eq_top_iff]
  intro y _
  have hy : (1 : ZMod m) ∈ Tail n m k v := by
    have : (1 : ZMod m) = ∑ j, ((A⁻¹ : SpecialLinearGroup (Fin n) (ZMod m)) : Matrix (Fin n) (Fin n) (ZMod m)) ⟨k, hk⟩ j * v j := by
      simpa [Matrix.mulVec, dotProduct] using h1.symm
    rw [this]
    refine Ideal.sum_mem _ (fun j _ => ?_)
    by_cases hj : j.val < k
    · rw [hB0 j hj]; simp
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, by simp only [Set.mem_ofPred_eq]; omega, rfl⟩)
  have : y = y * 1 := by simp
  rw [this]
  exact Ideal.mul_mem_left _ _ hy


lemma gen_aux {n m : ℕ} : ∀ d k : ℕ, k + d = n → ∀ A : SpecialLinearGroup (Fin n) (ZMod m),
    (∀ c : Fin n, c.val < k →
      (A : Matrix (Fin n) (Fin n) (ZMod m)) *ᵥ (Pi.single c 1 : Fin n → ZMod m) = Pi.single c 1) →
    A ∈ Egen n m := by
  intro d
  induction d with
  | zero =>
    intro k hk A hA
    have : A = 1 := by
      apply Subtype.ext
      ext r c
      have := congrFun (hA c (by omega)) r
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply, eq_comm] using this
    rw [this]; exact one_mem _
  | succ d ih =>
    intro k hk A hA
    have hkn : k < n := by omega
    have hU := tail_top hkn A hA
    rcases colB hkn _ hU with h | ⟨hn1, u, h⟩
    · obtain ⟨g, hg, hf, hgv⟩ := reach_group h
      have hA' : ∀ c : Fin n, c.val < k + 1 →
          ((g * A : SpecialLinearGroup (Fin n) (ZMod m)) : Matrix (Fin n) (Fin n) (ZMod m)) *ᵥ
            (Pi.single c 1 : Fin n → ZMod m) = Pi.single c 1 := by
        intro c hc
        show ((g : Matrix (Fin n) (Fin n) (ZMod m)) * (A : Matrix (Fin n) (Fin n) (ZMod m))) *ᵥ _ = _
        rw [← Matrix.mulVec_mulVec]
        by_cases hc' : c.val < k
        · rw [hA c hc', hf c hc']
        · have : c = ⟨k, hkn⟩ := Fin.ext (by simp; omega)
          subst this; rw [hgv]
      have h1 := ih (k + 1) (by omega) (g * A) hA'
      have h2 : A = g⁻¹ * (g * A) := by group
      rw [h2]; exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hg) h1
    · obtain ⟨g, hg, hf, hgv⟩ := reach_group h
      have hA' : ∀ c : Fin n,
          ((g * A : SpecialLinearGroup (Fin n) (ZMod m)) : Matrix (Fin n) (Fin n) (ZMod m)) *ᵥ
            (Pi.single c 1 : Fin n → ZMod m) =
            (if c.val < k then Pi.single c 1 else Pi.single c (u : ZMod m)) := by
        intro c
        show ((g : Matrix (Fin n) (Fin n) (ZMod m)) * (A : Matrix (Fin n) (Fin n) (ZMod m))) *ᵥ _ = _
        rw [← Matrix.mulVec_mulVec]
        by_cases hc' : c.val < k
        · rw [hA c hc', hf c hc', if_pos hc']
        · have : c = ⟨k, hkn⟩ := Fin.ext (by simp; omega)
          subst this; rw [hgv, if_neg hc']
      have hdiag : ((g * A : SpecialLinearGroup (Fin n) (ZMod m)) : Matrix (Fin n) (Fin n) (ZMod m))
          = Matrix.diagonal (fun r : Fin n => if r.val < k then (1 : ZMod m) else (u : ZMod m)) := by
        ext r c
        have := congrFun (hA' c) r
        by_cases hrc : r = c
        · subst hrc
          by_cases hc' : r.val < k
          · simp only [hc', if_true] at this
            simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.diagonal_apply, hc'] using this
          · simp only [hc', if_false] at this
            simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.diagonal_apply, hc'] using this
        · by_cases hc' : c.val < k
          · simp only [hc', if_true] at this
            simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.diagonal_apply, hrc, eq_comm] using this
          · simp only [hc', if_false] at this
            simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.diagonal_apply, hrc, eq_comm] using this
      have hdet : (g * A : SpecialLinearGroup (Fin n) (ZMod m)).1.det = 1 := (g * A).2
      have hprod : (∏ r : Fin n, (if r.val < k then (1 : ZMod m) else (u : ZMod m))) = u := by
        rw [Finset.prod_eq_single (⟨k, hkn⟩ : Fin n)]
        · simp
        · intro r _ hr
          have : r.val < k := by
            have h1 : r.val ≠ k := fun h => hr (Fin.ext h)
            have := r.2
            omega
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hu1 : (u : ZMod m) = 1 := by
        have h1 : ((g * A : SpecialLinearGroup (Fin n) (ZMod m)) : Matrix (Fin n) (Fin n) (ZMod m)).det = 1 := hdet
        rw [hdiag, Matrix.det_diagonal, hprod] at h1
        exact h1
      have hone : (g * A : SpecialLinearGroup (Fin n) (ZMod m)) = 1 := by
        apply Subtype.ext
        show ((g * A : SpecialLinearGroup (Fin n) (ZMod m)) : Matrix (Fin n) (Fin n) (ZMod m)) = 1
        rw [hdiag, ← Matrix.diagonal_one]
        congr 1
        funext r
        by_cases hr : r.val < k <;> simp [hr, hu1]
      have h2 : A = g⁻¹ * (g * A) := by group
      rw [h2, hone, mul_one]
      exact Subgroup.inv_mem _ hg

lemma egen_top' {n m : ℕ} : Egen n m = ⊤ := by
  rw [eq_top_iff]
  intro A _
  exact gen_aux n 0 (by omega) A (fun c hc => by omega)

lemma tv_coe {n m : ℕ} {i j : Fin n} (h : i ≠ j) (a : ZMod m) :
    ((SpecialLinearGroup.transvection h a : SpecialLinearGroup (Fin n) (ZMod m)) : Mnm n m)
      = elem n m i j a := by
  simp [SpecialLinearGroup.transvection, Matrix.transvection, elem]

lemma tv_nsmul {n m : ℕ} {i j : Fin n} (h : i ≠ j) (k : ℕ) :
    SpecialLinearGroup.transvection h (k : ZMod m) = (SpecialLinearGroup.transvection h (1 : ZMod m)) ^ k := by
  induction k with
  | zero =>
    rw [pow_zero]
    apply Subtype.ext
    simp [SpecialLinearGroup.transvection, Matrix.transvection]
  | succ k ih =>
    rw [pow_succ, ← ih]
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, tv_coe, tv_coe, tv_coe]
    simp only [elem]
    push_cast
    have h0 : (Matrix.single i j (k : ZMod m) : Mnm n m) * Matrix.single i j 1 = 0 := by
      ext x y
      simp [Matrix.mul_apply, Matrix.single_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      split_ifs with h1 h2
      · exact absurd (h1.1.trans h2.2.symm) h
      · rfl
      · rfl
    rw [add_mul, mul_add, mul_add, mul_one, one_mul, h0]
    rw [Matrix.single_add]
    rw [mul_one]; abel

theorem main (n m : ℕ) (hn : 2 ≤ n) (_hm : 2 ≤ m) :
    Subgroup.closure {A : SLnm n m | ∃ i j : Fin n, i ≠ j ∧ (A : Mnm n m) = elem n m i j 1} = ⊤ := by
  have hle : Egen n m ≤ Subgroup.closure {A : SLnm n m | ∃ i j : Fin n, i ≠ j ∧ (A : Mnm n m) = elem n m i j 1} := by
    unfold Egen
    rw [Subgroup.closure_le]
    rintro g ⟨i, j, a, h, rfl⟩
    have : a = ((a.val : ℕ) : ZMod m) := by
      haveI : NeZero m := ⟨by omega⟩
      simp
    rw [this, tv_nsmul]
    refine Subgroup.pow_mem _ (Subgroup.subset_closure (show _ ∈ {A : SLnm n m | ∃ i j : Fin n, i ≠ j ∧ (A : Mnm n m) = elem n m i j 1} from ⟨i, j, h, tv_coe h 1⟩)) _
  rw [eq_top_iff]
  exact (egen_top' (n := n) (m := m)).symm ▸ hle

end Aird2026

theorem solution (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    Subgroup.closure {A : Aird2026.SLnm n m | ∃ i j : Fin n, i ≠ j ∧ (A : Aird2026.Mnm n m) = Aird2026.elem n m i j 1} = ⊤ :=
  Aird2026.main n m hn hm
