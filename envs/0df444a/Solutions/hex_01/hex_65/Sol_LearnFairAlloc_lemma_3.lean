-- Prove2me | solution 1 for LearnFairAlloc.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:42:38.47655+00:00
-- url     : https://prove2.me/submissions/2b559f10-02e2-48ac-b173-5101a1f2df9e

import Mathlib
import Definitions.hex_ae.hex_14.Def_LearnFairAlloc_Membership

open MeasureTheory

namespace LearnFairAlloc
namespace P3

variable {n m : ℕ}

def cnt (b : Fin m → Bool) (S : Finset (Fin m)) : ℕ := (S.filter fun x => b x = true).card

lemma cnt_erase_le (b : Fin m → Bool) (S : Finset (Fin m)) (x : Fin m) :
    cnt b (S.erase x) ≤ cnt b S := by
  unfold cnt
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))

lemma cnt_le_erase_succ (b : Fin m → Bool) (S : Finset (Fin m)) (x : Fin m) :
    cnt b S ≤ cnt b (S.erase x) + 1 := by
  unfold cnt
  rw [Finset.filter_erase]
  have := Finset.pred_card_le_card_erase (s := S.filter fun x => b x = true) (a := x)
  omega

lemma cnt_erase_of_mem (b : Fin m → Bool) (S : Finset (Fin m)) (x : Fin m) (hx : x ∈ S)
    (hb : b x = true) : cnt b (S.erase x) + 1 = cnt b S := by
  unfold cnt
  rw [Finset.filter_erase, Finset.card_erase_of_mem (by simp [hx, hb])]
  have : 0 < (S.filter fun x => b x = true).card := Finset.card_pos.2 ⟨x, by simp [hx, hb]⟩
  omega

lemma cnt_erase_of_not_mem (b : Fin m → Bool) (S : Finset (Fin m)) (x : Fin m) (hx : x ∉ S) :
    cnt b (S.erase x) = cnt b S := by
  rw [Finset.erase_eq_of_notMem hx]

lemma cnt_congr (b b' : Fin m → Bool) (S : Finset (Fin m)) (h : ∀ x ∈ S, b x = b' x) :
    cnt b S = cnt b' S := by
  unfold cnt
  congr 1
  exact Finset.filter_congr (fun x hx => by rw [h x hx])

lemma cnt_le_card (b : Fin m → Bool) (S : Finset (Fin m)) : cnt b S ≤ S.card :=
  Finset.card_le_card (Finset.filter_subset _ _)

lemma envies_iff (A : Fin n → Finset (Fin m)) (b : Fin m → Bool) (i j : Fin n) (hij : i ≠ j)
    (hd : Disjoint (A i) (A j)) :
    EF1Envies (binVal n m b) A i j ↔ cnt b (A i) + 2 ≤ cnt b (A j) := by
  have hv : ∀ S, binVal n m b i S = (cnt b S : ℝ) := fun S => rfl
  simp only [EF1Envies, hv]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : cnt b (A i) < cnt b (A j) := by exact_mod_cast h1
    by_contra hc
    have hpos : 0 < cnt b (A j) := by omega
    obtain ⟨x, hx⟩ := Finset.card_pos.1 hpos
    rw [Finset.mem_filter] at hx
    have hxi : x ∉ A i := Finset.disjoint_right.1 hd hx.1
    have h3 := h2 x (Finset.mem_union_right _ hx.1)
    rw [cnt_erase_of_not_mem b _ x hxi] at h3
    have e := cnt_erase_of_mem b _ x hx.1 hx.2
    have h4 : cnt b (A i) < cnt b ((A j).erase x) := by exact_mod_cast h3
    omega
  · intro h
    refine ⟨by exact_mod_cast (by omega : cnt b (A i) < cnt b (A j)), fun x _ => ?_⟩
    have a1 := cnt_erase_le b (A i) x
    have a2 := cnt_le_erase_succ b (A j) x
    exact_mod_cast (by omega : cnt b ((A i).erase x) < cnt b ((A j).erase x))

lemma ef1_iff (A : Fin n → Finset (Fin m)) (hA : IsAllocation A) (b : Fin m → Bool) :
    IsEF1 (binVal n m b) A ↔ ∀ i j, cnt b (A j) ≤ cnt b (A i) + 1 := by
  constructor
  · intro h i j
    by_cases hij : i = j
    · subst hij; omega
    · have := h i j
      rw [envies_iff A b i j hij (hA.1 i j hij)] at this
      omega
  · intro h i j he
    by_cases hij : i = j
    · subst hij; exact lt_irrefl _ he.1
    · rw [envies_iff A b i j hij (hA.1 i j hij)] at he
      have := h i j
      omega

lemma ef1_of_window (A : Fin n → Finset (Fin m)) (hA : IsAllocation A) (b : Fin m → Bool) (c : ℕ)
    (h : ∀ l, c ≤ cnt b (A l) ∧ cnt b (A l) ≤ c + 1) : IsEF1 (binVal n m b) A := by
  rw [ef1_iff A hA]
  intro i j
  have := h i; have := h j
  omega

lemma gamma_le_of_inj (S S' : Set (Fin m → Bool)) (f : (Fin m → Bool) → (Fin m → Bool))
    (hmaps : ∀ b ∈ S, f b ∈ S') (hinj : ∀ b ∈ S, ∀ b' ∈ S, f b = f b' → b = b') :
    gammaMeasure m S ≤ gammaMeasure m S' := by
  classical
  unfold gammaMeasure
  rw [PMF.toMeasure_uniformOfFintype_apply _ (Set.toFinite S).measurableSet,
    PMF.toMeasure_uniformOfFintype_apply _ (Set.toFinite S').measurableSet]
  gcongr
  exact_mod_cast Fintype.card_le_of_injective (fun x : S => (⟨f x, hmaps x x.2⟩ : S'))
    (by
      intro a c h
      apply Subtype.ext
      exact hinj a a.2 c c.2 (congrArg Subtype.val h))

/-- Move item `y` from bundle `j` to bundle `i`. -/
def mv (A : Fin n → Finset (Fin m)) (i j : Fin n) (y : Fin m) : Fin n → Finset (Fin m) :=
  Function.update (Function.update A j ((A j).erase y)) i (insert y (A i))

lemma mv_i (A : Fin n → Finset (Fin m)) (i j : Fin n) (y : Fin m) :
    mv A i j y i = insert y (A i) := by simp [mv]

lemma mv_j (A : Fin n → Finset (Fin m)) (i j : Fin n) (y : Fin m) (hij : i ≠ j) :
    mv A i j y j = (A j).erase y := by simp [mv, Ne.symm hij]

lemma mv_k (A : Fin n → Finset (Fin m)) (i j : Fin n) (y : Fin m) (k : Fin n) (hki : k ≠ i)
    (hkj : k ≠ j) : mv A i j y k = A k := by simp [mv, hki, hkj]

lemma mem_mv (A : Fin n → Finset (Fin m)) (hA : IsAllocation A) (i j : Fin n) (hij : i ≠ j)
    (y : Fin m) (hy : y ∈ A j) (x : Fin m) (k : Fin n) :
    x ∈ mv A i j y k ↔ (x = y ∧ k = i) ∨ (x ≠ y ∧ x ∈ A k) := by
  by_cases hki : k = i
  · subst hki
    rw [mv_i]
    by_cases hx : x = y <;> simp [hx]
  · by_cases hkj : k = j
    · subst hkj
      rw [mv_j A i k y hij]
      simp [hki]
    · rw [mv_k A i j y k hki hkj]
      constructor
      · intro hx
        right
        refine ⟨?_, hx⟩
        rintro rfl
        exact Finset.disjoint_left.1 (hA.1 k j hkj) hx hy
      · rintro (⟨_, h⟩ | ⟨_, h⟩)
        · exact absurd h hki
        · exact h

lemma mv_alloc (A : Fin n → Finset (Fin m)) (hA : IsAllocation A) (i j : Fin n) (hij : i ≠ j)
    (y : Fin m) (hy : y ∈ A j) : IsAllocation (mv A i j y) := by
  constructor
  · intro k l hkl
    rw [Finset.disjoint_left]
    intro x hk hl
    rw [mem_mv A hA i j hij y hy] at hk hl
    rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hl with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact hkl (h2.trans h4.symm)
    · exact h3 h1
    · exact h1 h3
    · exact Finset.disjoint_left.1 (hA.1 k l hkl) h2 h4
  · intro x
    by_cases hx : x = y
    · exact ⟨i, (mem_mv A hA i j hij y hy x i).2 (Or.inl ⟨hx, rfl⟩)⟩
    · obtain ⟨k, hk⟩ := hA.2 x
      exact ⟨k, (mem_mv A hA i j hij y hy x k).2 (Or.inr ⟨hx, hk⟩)⟩

lemma sum_mv (A : Fin n → Finset (Fin m)) (i j : Fin n) (hij : i ≠ j) (y : Fin m)
    (g : Finset (Fin m) → ℕ) :
    (∑ k, g (mv A i j y k)) + g (A i) + g (A j) =
      (∑ k, g (A k)) + g (mv A i j y i) + g (mv A i j y j) := by
  have hj : j ∈ (Finset.univ : Finset (Fin n)).erase i := by simp [Ne.symm hij]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ hj,
    ← Finset.add_sum_erase _ (fun k => g (A k)) (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun k => g (A k)) hj]
  have : ∑ k ∈ ((Finset.univ : Finset (Fin n)).erase i).erase j, g (mv A i j y k) =
      ∑ k ∈ ((Finset.univ : Finset (Fin n)).erase i).erase j, g (A k) := by
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Finset.mem_erase] at hk
    rw [mv_k A i j y k hk.2.1 hk.1]
  rw [this]
  ring

lemma sum_card (A : Fin n → Finset (Fin m)) (hA : IsAllocation A) : ∑ k, (A k).card = m := by
  classical
  have h1 : (Finset.univ : Finset (Fin n)).biUnion A = Finset.univ := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact hA.2 x
  have h2 := Finset.card_biUnion (s := (Finset.univ : Finset (Fin n))) (t := A)
    (fun k _ l _ hkl => hA.1 k l hkl)
  rw [h1, Finset.card_univ, Fintype.card_fin] at h2
  exact h2.symm

lemma cnt_insert (b : Fin m → Bool) (S : Finset (Fin m)) (y : Fin m) (hy : y ∉ S) :
    cnt b (insert y S) = cnt b S + if b y = true then 1 else 0 := by
  unfold cnt
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp [hy])]
  · simp

lemma cnt_empty (b : Fin m → Bool) : cnt b ∅ = 0 := by simp [cnt]

lemma cnt_singleton (b : Fin m → Bool) (z : Fin m) : cnt b {z} = if b z = true then 1 else 0 := by
  have := cnt_insert b ∅ z (by simp)
  simpa [cnt_empty] using this

lemma cnt_ge (b : Fin m → Bool) (S T : Finset (Fin m)) (hT : T ⊆ S) (hb : ∀ x ∈ T, b x = true) :
    T.card ≤ cnt b S := by
  unfold cnt
  apply Finset.card_le_card
  intro x hx
  simp [hT hx, hb x hx]

lemma cnt_le_of (b : Fin m → Bool) (S T : Finset (Fin m)) (h : ∀ x ∈ S, b x = true → x ∈ T) :
    cnt b S ≤ T.card := by
  unfold cnt
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter] at hx
  exact h x hx.1 hx.2

lemma stepA (A : Fin n → Finset (Fin m)) (hA : IsAllocation A) (i j : Fin n) (hij : i ≠ j)
    (hi : A i = ∅) (y : Fin m) (hy : y ∈ A j) :
    gammaMeasure m {b | IsEF1 (binVal n m b) A} ≤
      gammaMeasure m {b | IsEF1 (binVal n m b) (mv A i j y)} := by
  apply gamma_le_of_inj _ _ id _ (fun b _ b' _ h => h)
  intro b hb
  simp only [Set.mem_ofPred_eq, id] at hb ⊢
  rw [ef1_iff A hA] at hb
  have hle : ∀ l, cnt b (A l) ≤ 1 := by
    intro l; have := hb i l; rw [hi, cnt_empty] at this; omega
  apply ef1_of_window _ (mv_alloc A hA i j hij y hy) b 0
  intro l
  refine ⟨Nat.zero_le _, ?_⟩
  by_cases hli : l = i
  · subst hli; rw [mv_i, hi]
    exact (cnt_le_card _ _).trans (by simp)
  · by_cases hlj : l = j
    · subst hlj; rw [mv_j A i l y hij]
      exact (cnt_erase_le _ _ _).trans (hle l)
    · rw [mv_k A i j y l hli hlj]; exact hle l

open Classical in
noncomputable def psi (A : Fin n → Finset (Fin m)) (i j : Fin n) (z y e1 e2 : Fin m)
    (b : Fin m → Bool) : Fin m → Bool :=
  if (b z = true ∧ b y = true ∧ ∀ x ∈ (A j).erase y, b x = false) then
    (if (∀ k, k ≠ i → k ≠ j → cnt b (A k) ≤ 1) then
      Function.update (Function.update b z false) e1 true
    else Function.update (Function.update b e1 true) e2 true)
  else b

lemma psi_out (A : Fin n → Finset (Fin m)) (i j : Fin n) (z y e1 e2 : Fin m)
    (b : Fin m → Bool) (x : Fin m) (hz : x ≠ z) (h1 : x ≠ e1) (h2 : x ≠ e2) :
    psi A i j z y e1 e2 b x = b x := by
  unfold psi
  split_ifs <;> simp [Function.update_of_ne, hz, h1, h2]

lemma stepB (A : Fin n → Finset (Fin m)) (hA : IsAllocation A) (i j : Fin n) (hij : i ≠ j)
    (z : Fin m) (hi : A i = {z}) (y e1 e2 : Fin m) (hy : y ∈ A j) (he1 : e1 ∈ A j)
    (he2 : e2 ∈ A j) (hy1 : y ≠ e1) (hy2 : y ≠ e2) (h12 : e1 ≠ e2) :
    gammaMeasure m {b | IsEF1 (binVal n m b) A} ≤
      gammaMeasure m {b | IsEF1 (binVal n m b) (mv A i j y)} := by
  classical
  have hzA : z ∉ A j := fun h => Finset.disjoint_left.1 (hA.1 i j hij) (by rw [hi]; simp) h
  have hzy : z ≠ y := fun h => hzA (h ▸ hy)
  have hz1 : z ≠ e1 := fun h => hzA (h ▸ he1)
  have hz2 : z ≠ e2 := fun h => hzA (h ▸ he2)
  have he1R : e1 ∈ (A j).erase y := Finset.mem_erase.2 ⟨Ne.symm hy1, he1⟩
  have he2R : e2 ∈ (A j).erase y := Finset.mem_erase.2 ⟨Ne.symm hy2, he2⟩
  have hA' := mv_alloc A hA i j hij y hy
  -- other bundles avoid z, e1, e2
  have hother : ∀ k, k ≠ i → k ≠ j → ∀ x ∈ A k, x ≠ z ∧ x ≠ e1 ∧ x ≠ e2 := by
    intro k hki hkj x hx
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
    · exact Finset.disjoint_left.1 (hA.1 k i hki) hx (by rw [hi]; simp)
    · exact Finset.disjoint_left.1 (hA.1 k j hkj) hx he1
    · exact Finset.disjoint_left.1 (hA.1 k j hkj) hx he2
  have hcnt_other : ∀ b, ∀ k, k ≠ i → k ≠ j →
      cnt (psi A i j z y e1 e2 b) (A k) = cnt b (A k) := by
    intro b k hki hkj
    apply cnt_congr
    intro x hx
    obtain ⟨a1, a2, a3⟩ := hother k hki hkj x hx
    exact psi_out A i j z y e1 e2 b x a1 a2 a3
  have hmvi : mv A i j y i = insert y {z} := by rw [mv_i, hi]
  have hyz : y ∉ ({z} : Finset (Fin m)) := by simp [Ne.symm hzy]
  -- failing configurations are mapped to non-EF1 configurations for A
  have hfail_bad : ∀ b, (b z = true ∧ b y = true ∧ ∀ x ∈ (A j).erase y, b x = false) →
      ¬ IsEF1 (binVal n m (psi A i j z y e1 e2 b)) A := by
    intro b hF hE
    rw [ef1_iff A hA] at hE
    have h := hE i j
    rw [hi, cnt_singleton] at h
    by_cases hL : ∀ k, k ≠ i → k ≠ j → cnt b (A k) ≤ 1
    · have hpsi : psi A i j z y e1 e2 b =
          Function.update (Function.update b z false) e1 true := by
        unfold psi; rw [if_pos hF, if_pos hL]
      rw [hpsi] at h
      have hz' : (Function.update (Function.update b z false) e1 true) z = false := by
        simp [Function.update_of_ne hz1]
      rw [hz'] at h
      have : ({y, e1} : Finset (Fin m)).card ≤
          cnt (Function.update (Function.update b z false) e1 true) (A j) := by
        apply cnt_ge
        · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
        · intro x hx; simp at hx
          rcases hx with rfl | rfl
          · simp [Function.update_of_ne hy1, Function.update_of_ne (Ne.symm hzy), hF.2.1]
          · simp
      rw [Finset.card_pair hy1] at this
      simp at h
      omega
    · have hpsi : psi A i j z y e1 e2 b =
          Function.update (Function.update b e1 true) e2 true := by
        unfold psi; rw [if_pos hF, if_neg hL]
      rw [hpsi] at h
      have hz' : (Function.update (Function.update b e1 true) e2 true) z = true := by
        simp [Function.update_of_ne hz1, Function.update_of_ne hz2, hF.1]
      rw [hz'] at h
      have : ({y, e1, e2} : Finset (Fin m)).card ≤
          cnt (Function.update (Function.update b e1 true) e2 true) (A j) := by
        apply cnt_ge
        · intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> assumption
        · intro x hx; simp at hx
          rcases hx with rfl | rfl | rfl
          · simp [Function.update_of_ne hy1, Function.update_of_ne hy2, hF.2.1]
          · simp [Function.update_of_ne h12]
          · simp
      rw [Finset.card_insert_of_notMem (by simp [hy1, hy2]), Finset.card_pair h12] at this
      simp at h
      omega
  apply gamma_le_of_inj _ _ (psi A i j z y e1 e2)
  · intro b hb
    simp only [Set.mem_ofPred_eq] at hb ⊢
    have hb' := (ef1_iff A hA b).1 hb
    have hci : cnt b (A i) = if b z = true then 1 else 0 := by rw [hi, cnt_singleton]
    by_cases hF : b z = true ∧ b y = true ∧ ∀ x ∈ (A j).erase y, b x = false
    · by_cases hL : ∀ k, k ≠ i → k ≠ j → cnt b (A k) ≤ 1
      · have hpsi : psi A i j z y e1 e2 b =
            Function.update (Function.update b z false) e1 true := by
          unfold psi; rw [if_pos hF, if_pos hL]
        apply ef1_of_window _ hA' _ 0
        intro l
        refine ⟨Nat.zero_le _, ?_⟩
        by_cases hli : l = i
        · subst hli; rw [hmvi, hpsi]
          apply cnt_le_of _ _ {y}
          intro x hx hxb
          simp at hx; rcases hx with rfl | rfl
          · simp
          · simp [Function.update_of_ne hz1] at hxb
        · by_cases hlj : l = j
          · subst hlj; rw [mv_j A i l y hij, hpsi]
            apply cnt_le_of _ _ {e1}
            intro x hx hxb
            by_contra hne
            simp at hne
            have hxz : x ≠ z := fun h => hzA (h ▸ (Finset.mem_erase.1 hx).2)
            simp [Function.update_of_ne hne, Function.update_of_ne hxz, hF.2.2 x hx] at hxb
          · rw [mv_k A i j y l hli hlj, hcnt_other b l hli hlj]; exact hL l hli hlj
      · have hpsi : psi A i j z y e1 e2 b =
            Function.update (Function.update b e1 true) e2 true := by
          unfold psi; rw [if_pos hF, if_neg hL]
        push Not at hL
        obtain ⟨k0, hk0i, hk0j, hk0⟩ := hL
        have hci1 : cnt b (A i) = 1 := by rw [hci, if_pos hF.1]
        apply ef1_of_window _ hA' _ 1
        intro l
        by_cases hli : l = i
        · subst hli; rw [hmvi, hpsi]
          have u1 := cnt_le_card (Function.update (Function.update b e1 true) e2 true)
            (insert y {z})
          have u2 : ({y, z} : Finset (Fin m)).card ≤
              cnt (Function.update (Function.update b e1 true) e2 true) (insert y {z}) := by
            apply cnt_ge _ _ _ (subset_refl _)
            intro x hx; simp at hx
            rcases hx with rfl | rfl
            · simp [Function.update_of_ne hy1, Function.update_of_ne hy2, hF.2.1]
            · simp [Function.update_of_ne hz1, Function.update_of_ne hz2, hF.1]
          rw [Finset.card_pair (Ne.symm hzy)] at u2
          rw [Finset.card_insert_of_notMem hyz, Finset.card_singleton] at u1
          omega
        · by_cases hlj : l = j
          · subst hlj; rw [mv_j A i l y hij, hpsi]
            have u1 : ({e1} : Finset (Fin m)).card ≤
                cnt (Function.update (Function.update b e1 true) e2 true) ((A l).erase y) := by
              apply cnt_ge
              · simpa using he1R
              · intro x hx; simp at hx; subst hx
                simp [Function.update_of_ne h12]
            have u2 := cnt_le_of (Function.update (Function.update b e1 true) e2 true)
              ((A l).erase y) {e1, e2} (by
                intro x hx hxb
                by_contra hne
                simp at hne
                have hxz : x ≠ z := fun h => hzA (h ▸ (Finset.mem_erase.1 hx).2)
                simp [Function.update_of_ne hne.1, Function.update_of_ne hne.2,
                  hF.2.2 x hx] at hxb)
            rw [Finset.card_pair h12] at u2
            simp at u1
            omega
          · rw [mv_k A i j y l hli hlj, hcnt_other b l hli hlj]
            have v1 := hb' i l
            have v2 := hb' l k0
            omega
    · have hpsi : psi A i j z y e1 e2 b = b := by unfold psi; rw [if_neg hF]
      rw [hpsi]
      have hcj := cnt_le_erase_succ b (A j) y
      have hcj2 := cnt_erase_le b (A j) y
      have hmvi' : cnt b (mv A i j y i) = cnt b {z} + if b y = true then 1 else 0 := by
        rw [hmvi, cnt_insert b _ y hyz]
      rw [cnt_singleton] at hmvi'
      by_cases hby : b y = true
      · have hj1 := cnt_erase_of_mem b (A j) y hy hby
        by_cases hbz : b z = true
        · -- some other item of A j \ {y} is valuable
          have hR : 1 ≤ cnt b ((A j).erase y) := by
            by_contra hc
            apply hF
            refine ⟨hbz, hby, fun x hx => ?_⟩
            by_contra hx'
            have : ({x} : Finset (Fin m)).card ≤ cnt b ((A j).erase y) :=
              cnt_ge _ _ _ (by simpa using hx) (by simpa using hx')
            simp at this; omega
          have hci1 : cnt b (A i) = 1 := by rw [hci, if_pos hbz]
          apply ef1_of_window _ hA' _ 1
          intro l
          by_cases hli : l = i
          · subst hli; rw [hmvi']; simp [hbz, hby]
          · by_cases hlj : l = j
            · subst hlj; rw [mv_j A i l y hij]
              have := hb' i l
              omega
            · rw [mv_k A i j y l hli hlj]
              have v1 := hb' i l
              have v2 := hb' l j
              omega
        · have hci0 : cnt b (A i) = 0 := by rw [hci, if_neg hbz]
          apply ef1_of_window _ hA' _ 0
          intro l
          refine ⟨Nat.zero_le _, ?_⟩
          by_cases hli : l = i
          · subst hli; rw [hmvi']; simp [hbz, hby]
          · by_cases hlj : l = j
            · subst hlj; rw [mv_j A i l y hij]
              have := hb' i l
              omega
            · rw [mv_k A i j y l hli hlj]
              have := hb' i l
              omega
      · -- values unchanged
        have hj0 : cnt b ((A j).erase y) = cnt b (A j) := by
          unfold cnt; rw [Finset.filter_erase]
          rw [Finset.erase_eq_of_notMem (by simp [hby])]
        have hall : ∀ l, cnt b (mv A i j y l) = cnt b (A l) := by
          intro l
          by_cases hli : l = i
          · subst hli; rw [hmvi', hci]; simp [hby]
          · by_cases hlj : l = j
            · subst hlj; rw [mv_j A i l y hij, hj0]
            · rw [mv_k A i j y l hli hlj]
        rw [ef1_iff _ hA']
        intro k l
        rw [hall, hall]
        exact hb' k l
  · intro b hb b' hb' heq
    simp only [Set.mem_ofPred_eq] at hb hb'
    by_cases hF : b z = true ∧ b y = true ∧ ∀ x ∈ (A j).erase y, b x = false
    · by_cases hF' : b' z = true ∧ b' y = true ∧ ∀ x ∈ (A j).erase y, b' x = false
      · funext x
        by_cases hxz : x = z
        · subst hxz; rw [hF.1, hF'.1]
        by_cases hxy : x = y
        · subst hxy; rw [hF.2.1, hF'.2.1]
        by_cases hxR : x ∈ (A j).erase y
        · rw [hF.2.2 x hxR, hF'.2.2 x hxR]
        have hx1 : x ≠ e1 := fun h => hxR (h ▸ he1R)
        have hx2 : x ≠ e2 := fun h => hxR (h ▸ he2R)
        rw [← psi_out A i j z y e1 e2 b x hxz hx1 hx2, heq, psi_out A i j z y e1 e2 b' x hxz hx1 hx2]
      · exfalso
        have hp' : psi A i j z y e1 e2 b' = b' := by unfold psi; rw [if_neg hF']
        apply hfail_bad b hF
        rw [heq, hp']; exact hb'
    · have hp : psi A i j z y e1 e2 b = b := by unfold psi; rw [if_neg hF]
      by_cases hF' : b' z = true ∧ b' y = true ∧ ∀ x ∈ (A j).erase y, b' x = false
      · exfalso
        apply hfail_bad b' hF'
        rw [← heq, hp]; exact hb
      · have hp' : psi A i j z y e1 e2 b' = b' := by unfold psi; rw [if_neg hF']
        rw [hp, hp'] at heq; exact heq

def w (S : Finset (Fin m)) : ℕ := if S = ∅ then 3 else if S.card = 1 then 1 else 0

lemma w_le_one (S : Finset (Fin m)) (h : S.Nonempty) : w S ≤ 1 := by
  unfold w; rw [if_neg h.ne_empty]; split_ifs <;> omega

lemma w_zero (S : Finset (Fin m)) (h : 2 ≤ S.card) : w S = 0 := by
  unfold w
  rw [if_neg (by rintro rfl; simp at h), if_neg (by omega)]

theorem reduce (hnm : n < m) : ∀ (k : ℕ) (A : Fin n → Finset (Fin m)), IsAllocation A →
    (∑ l, w (A l)) = k → ∃ A' : Fin n → Finset (Fin m), IsAllocation A' ∧
      (∀ i, (A' i).Nonempty) ∧ (∀ i j, (A' i).card = 1 → (A' j).card ≤ 2) ∧
      gammaMeasure m {b | IsEF1 (binVal n m b) A} ≤ gammaMeasure m {b | IsEF1 (binVal n m b) A'} := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro A hA hk
  by_cases he : ∃ i, A i = ∅
  · obtain ⟨i, hi⟩ := he
    have hj : ∃ j, 2 ≤ (A j).card := by
      by_contra hc
      push Not at hc
      have h1 : ∑ l, (A l).card ≤ ∑ _l : Fin n, 1 :=
        Finset.sum_le_sum (fun l _ => by have := hc l; omega)
      rw [sum_card A hA] at h1
      simp at h1
      omega
    obtain ⟨j, hj⟩ := hj
    have hij : i ≠ j := by rintro rfl; rw [hi] at hj; simp at hj
    obtain ⟨y, hy⟩ : (A j).Nonempty := Finset.card_pos.1 (by omega)
    have hA' := mv_alloc A hA i j hij y hy
    have hs := sum_mv A i j hij y w
    have e1 : w (A i) = 3 := by simp [w, hi]
    have e2 : w (A j) = 0 := w_zero _ hj
    have e3 : w (mv A i j y i) = 1 := by rw [mv_i, hi]; simp [w]
    have e4 : w (mv A i j y j) ≤ 1 := by
      rw [mv_j A i j y hij]
      apply w_le_one
      rw [← Finset.card_pos, Finset.card_erase_of_mem hy]; omega
    obtain ⟨A'', h1, h2, h3, h4⟩ := ih _ (by omega) (mv A i j y) hA' rfl
    exact ⟨A'', h1, h2, h3, (stepA A hA i j hij hi y hy).trans h4⟩
  · push Not at he
    have hne : ∀ i, (A i).Nonempty := he
    by_cases hb : ∃ i j, (A i).card = 1 ∧ 3 ≤ (A j).card
    · obtain ⟨i, j, hi1, hj3⟩ := hb
      have hij : i ≠ j := by rintro rfl; omega
      obtain ⟨z, hz⟩ := Finset.card_eq_one.1 hi1
      obtain ⟨y, hy⟩ : (A j).Nonempty := hne j
      have hR : 1 < ((A j).erase y).card := by rw [Finset.card_erase_of_mem hy]; omega
      obtain ⟨e1, he1, e2, he2, h12⟩ := Finset.one_lt_card.1 hR
      rw [Finset.mem_erase] at he1 he2
      have hA' := mv_alloc A hA i j hij y hy
      have hs := sum_mv A i j hij y w
      have f1 : w (A i) = 1 := by simp [w, hi1, (he i).ne_empty]
      have f2 : w (A j) = 0 := w_zero _ (by omega)
      have f3 : w (mv A i j y i) = 0 := by
        rw [mv_i, hz]
        apply w_zero
        have : y ≠ z := by
          rintro rfl
          exact Finset.disjoint_left.1 (hA.1 i j hij) (by rw [hz]; simp) hy
        rw [Finset.card_pair this]
      have f4 : w (mv A i j y j) = 0 := by
        rw [mv_j A i j y hij]; apply w_zero; omega
      obtain ⟨A'', g1, g2, g3, g4⟩ := ih _ (by omega) (mv A i j y) hA' rfl
      exact ⟨A'', g1, g2, g3, (stepB A hA i j hij z hz y e1 e2 hy he1.2 he2.2 (Ne.symm he1.1)
        (Ne.symm he2.1) h12).trans g4⟩
    · push Not at hb
      exact ⟨A, hA, hne, fun i j hi => by have := hb i j hi; omega, le_rfl⟩

end P3

end LearnFairAlloc

open LearnFairAlloc LearnFairAlloc.P3 in
theorem solution (n m : ℕ) (hn : 0 < n) (hnm : n < m) (A : Fin n → Finset (Fin m))
    (hA : IsAllocation A) :
    ∃ A' : Fin n → Finset (Fin m), IsAllocation A' ∧ (∀ i, (A' i).Nonempty) ∧
      ((Finset.univ.filter fun i => (A' i).card = 1).card : ℤ) = max 0 (2 * (n : ℤ) - m) ∧
      gammaMeasure m {b | IsEF1 (binVal n m b) A} ≤ gammaMeasure m {b | IsEF1 (binVal n m b) A'} := by
  obtain ⟨A', h1, h2, h3, h4⟩ := reduce hnm _ A hA rfl
  refine ⟨A', h1, h2, ?_, h4⟩
  classical
  set s := (Finset.univ.filter fun i => (A' i).card = 1).card with hs
  have hsum := sum_card A' h1
  have hf : ∑ i, (if (A' i).card = 1 then 1 else 2) = s + 2 * (n - s) := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
    have := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (fun i => (A' i).card = 1)
    rw [Finset.card_univ, Fintype.card_fin] at this
    rw [← hs]
    omega
  have hsn : s ≤ n := by
    have := Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => (A' i).card = 1)
    simpa [← hs] using this
  have hge : ∑ i, (if (A' i).card = 1 then 1 else 2) ≤ ∑ i, (A' i).card := by
    apply Finset.sum_le_sum
    intro i _
    have := (h2 i).card_pos
    split_ifs with h <;> omega
  by_cases hs0 : s = 0
  · rw [hs0] at hf ⊢
    have : 2 * n ≤ m := by omega
    push_cast
    omega
  · obtain ⟨i0, hi0⟩ : ∃ i0, (A' i0).card = 1 := by
      by_contra hc
      push Not at hc
      apply hs0
      rw [hs, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _; exact hc i
    have hle : ∑ i, (A' i).card ≤ ∑ i, (if (A' i).card = 1 then 1 else 2) := by
      apply Finset.sum_le_sum
      intro i _
      have := h3 i0 i hi0
      split_ifs with h <;> omega
    have : m = s + 2 * (n - s) := by omega
    omega
