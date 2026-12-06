-- Prove2me | solution 1 for SponsoredAssort.g3_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T23:21:25.150357+00:00
-- url     : https://prove2.me/submissions/3f1c629f-3d17-4489-abde-30a6da44337a

import Mathlib
import Definitions.hex_07.hex_1a.Def_SponsoredAssort_IsIC
import Definitions.hex_03.hex_cd.Def_SponsoredAssort_firstBest
import Definitions.hex_65.hex_58.Def_SponsoredAssort_pointEps
import Definitions.hex_3d.hex_cd.Def_SponsoredAssort_supp
import Definitions.hex_09.hex_78.Def_SponsoredAssort_others

open scoped NNReal

namespace SponsoredAssort

lemma cor51_cp {n : ℕ} (U : Finset (Fin n)) (u : Attr n) (i : Fin n) (h : i ∈ U) :
    choiceProb U u i = (u i : ℝ) / (u i + others u i U) := by
  simp only [choiceProb, others, h, if_true]
  rw [← Finset.add_sum_erase U _ h]
  ring_nf

lemma cor51_oth {n : ℕ} (v : Attr n) (i : Fin n) (y : ℝ≥0) (U : Finset (Fin n)) :
    others (Function.update v i y) i U = others v i U := by
  unfold others
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

lemma cor51_oth_pos {n : ℕ} (v : Attr n) (i : Fin n) (U : Finset (Fin n)) :
    1 ≤ others v i U := by
  unfold others
  have : (0 : ℝ) ≤ ∑ j ∈ U.erase i, (v j : ℝ) := Finset.sum_nonneg fun j _ => NNReal.coe_nonneg _
  linarith

theorem g3_cor51 {n : ℕ} (r : Fin n → ℝ) (m : Mechanism n) (hIC : IsIC r m) (i : Fin n)
    (hr : 0 < r i) (v : Attr n) (S : Finset (Fin n)) (hS : m.alloc v = S) (hiS : i ∈ S)
    (hvi : 0 < v i)
    (_hsq : ∀ T ∈ supp m i v, i ∈ T → (v i : ℝ) ^ 2 < others v i S * others v i T)
    (htie : ∀ T ∈ supp m i v, i ∈ T → T ≠ S → others v i T ≠ others v i S)
    (y : ℝ≥0) (hy : v i ≤ y)
    (hlo : ∀ T ∈ supp m i v, i ∈ T → others v i T < others v i S →
      others v i S * others v i T / (v i : ℝ) < y)
    (hhi : ∀ T ∈ supp m i v, i ∈ T → others v i S < others v i T →
      (y : ℝ) < others v i S * others v i T / (v i : ℝ)) :
    m.alloc (Function.update v i y) = S := by
  set T := m.alloc (Function.update v i y) with hTdef
  have hTsupp : T ∈ supp m i v := ⟨y, rfl⟩
  by_contra hTS
  have hyx : (v i : ℝ) < y := by
    rcases (show (v i : ℝ) ≤ y from hy).lt_or_eq with h | h
    · exact h
    · exfalso; apply hTS
      have : y = v i := (NNReal.coe_injective h).symm
      rw [hTdef, this, Function.update_eq_self, hS]
  set w := Function.update v i y with hw
  have h1 := hIC i v y
  have h2 := hIC i w (v i)
  simp only [utility] at h1 h2
  have ew : Function.update w i (v i) = v := by
    rw [hw, Function.update_idem, Function.update_eq_self]
  have wi : w i = y := by rw [hw, Function.update_self]
  rw [Function.update_eq_self, hS] at h1
  rw [ew, wi, hS] at h2
  have ew2 : Function.update w i y = w := by rw [hw, Function.update_idem]
  rw [ew2] at h2
  rw [← hTdef] at h1 h2
  have key : choiceProb S w i - choiceProb T w i ≤ choiceProb S v i - choiceProb T v i := by
    have : r i * (choiceProb S w i - choiceProb T w i) ≤
        r i * (choiceProb S v i - choiceProb T v i) := by linarith
    exact le_of_mul_le_mul_left this hr
  set x : ℝ := (v i : ℝ) with hx
  have hx0 : (0 : ℝ) < x := hvi
  have hwy : ((w i : ℝ≥0) : ℝ) = y := by rw [wi]
  set A := others v i S with hA
  have hA1 : 1 ≤ A := cor51_oth_pos v i S
  rw [cor51_cp S v i hiS, cor51_cp S w i hiS, cor51_oth, hwy, ← hx, ← hA] at key
  by_cases hiT : i ∈ T
  · set B := others v i T with hB
    have hB1 : 1 ≤ B := cor51_oth_pos v i T
    rw [cor51_cp T v i hiT, cor51_cp T w i hiT, cor51_oth, hwy, ← hx, ← hB] at key
    have hy0 : (0 : ℝ) < y := hx0.trans hyx
    have hxA : 0 < x + A := by linarith
    have hxB : 0 < x + B := by linarith
    have hyA : 0 < (y : ℝ) + A := by linarith
    have hyB : 0 < (y : ℝ) + B := by linarith
    have hid : x / (x + A) - x / (x + B) - ((y : ℝ) / (y + A) - y / (y + B)) =
        (B - A) * (y - x) * (x * y - A * B) / ((x + A) * (x + B) * (y + A) * (y + B)) := by
      field_simp
      ring
    have hge : 0 ≤ (B - A) * (y - x) * (x * y - A * B) := by
      have h0 : 0 ≤ (B - A) * (y - x) * (x * y - A * B) /
          ((x + A) * (x + B) * (y + A) * (y + B)) := by rw [← hid]; linarith
      have hD : 0 < (x + A) * (x + B) * (y + A) * (y + B) := by positivity
      exact (div_nonneg_iff.mp h0).elim (fun h => h.1) fun h => absurd h.2 (not_le.mpr hD)
    rcases lt_trichotomy B A with hBA | hBA | hBA
    · have := hlo T hTsupp hiT hBA
      rw [div_lt_iff₀ hx0] at this
      have hneg : (B - A) * (y - x) * (x * y - A * B) < 0 := by
        have : 0 < (y - x) * (x * y - A * B) := mul_pos (by linarith) (by linarith)
        have h3 : (B - A) * ((y - x) * (x * y - A * B)) < 0 := mul_neg_of_neg_of_pos (by linarith) this
        linarith [mul_assoc (B - A) (y - x) (x * y - A * B)]
      linarith
    · exact htie T hTsupp hiT hTS hBA
    · have := hhi T hTsupp hiT hBA
      rw [lt_div_iff₀ hx0] at this
      have hneg : (B - A) * (y - x) * (x * y - A * B) < 0 := by
        have h3 : 0 < (B - A) * (y - x) := mul_pos (by linarith) (by linarith)
        exact mul_neg_of_pos_of_neg h3 (by linarith)
      linarith
  · simp only [choiceProb, hiT, if_false, sub_zero] at key
    have hxA : 0 < x + A := by linarith
    have hyA : 0 < (y : ℝ) + A := by linarith
    rw [div_le_div_iff₀ hyA hxA] at key
    nlinarith

def SupInc {n : ℕ} (x : Attr n) : Prop :=
  ∀ k, ∑ l ∈ Finset.univ.filter (fun l => l ≠ k ∧ x l ≤ x k), (x l : ℝ) < x k

lemma g3_sum_lt {n : ℕ} (x : Attr n) (hx : SupInc x) (A B : Finset (Fin n)) (k : Fin n)
    (hkA : k ∈ A) (hkB : k ∉ B) (hmax : ∀ l ∈ B \ A, x l ≤ x k) :
    ∑ l ∈ B, (x l : ℝ) < ∑ l ∈ A, (x l : ℝ) := by
  have h1 : (x k : ℝ) ≤ ∑ l ∈ A \ B, (x l : ℝ) :=
    Finset.single_le_sum (f := fun l => (x l : ℝ)) (fun l _ => NNReal.coe_nonneg _)
      (Finset.mem_sdiff.2 ⟨hkA, hkB⟩)
  have h2 : ∑ l ∈ B \ A, (x l : ℝ) ≤
      ∑ l ∈ Finset.univ.filter (fun l => l ≠ k ∧ x l ≤ x k), (x l : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, hmax l hl⟩
      rintro rfl
      exact hkB (Finset.mem_sdiff.1 hl).1
    · intros; exact NNReal.coe_nonneg _
  have h3 := Finset.sum_sdiff_sub_sum_sdiff (s₁ := B) (s₂ := A) (f := fun l => (x l : ℝ))
  linarith [hx k]

lemma g3_sum_ne {n : ℕ} (x : Attr n) (hx : SupInc x) (A B : Finset (Fin n)) (hAB : A ≠ B) :
    ∑ l ∈ A, (x l : ℝ) ≠ ∑ l ∈ B, (x l : ℝ) := by
  have hne : ((A \ B) ∪ (B \ A)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    apply hAB
    rw [Finset.union_eq_empty, Finset.sdiff_eq_empty_iff_subset,
      Finset.sdiff_eq_empty_iff_subset] at h
    exact Finset.Subset.antisymm h.1 h.2
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image _ (fun l => x l) hne
  rcases Finset.mem_union.1 hk with h | h
  · exact (g3_sum_lt x hx A B k (Finset.mem_sdiff.1 h).1 (Finset.mem_sdiff.1 h).2
      (fun l hl => hmax l (Finset.mem_union_right _ hl))).ne'
  · exact (g3_sum_lt x hx B A k (Finset.mem_sdiff.1 h).1 (Finset.mem_sdiff.1 h).2
      (fun l hl => hmax l (Finset.mem_union_left _ hl))).ne

lemma g3_tie {n : ℕ} (m : Mechanism n) (x : Attr n) (hx : SupInc x) (i : Fin n)
    (S : Finset (Fin n)) (hiS : i ∈ S) :
    ∀ T ∈ supp m i x, i ∈ T → T ≠ S → others x i T ≠ others x i S := by
  intro T _ hiT hTS h
  apply g3_sum_ne x hx (T.erase i) (S.erase i)
  · intro he
    apply hTS
    rw [← Finset.insert_erase hiT, ← Finset.insert_erase hiS, he]
  · unfold others at h
    linarith

lemma g3_supInc_update {n : ℕ} (x : Attr n) (hx : SupInc x) (i : Fin n) (y : ℝ≥0)
    (hy : ∑ l, (x l : ℝ) < y) : SupInc (Function.update x i y) := by
  have hle : ∀ k, (x k : ℝ) ≤ ∑ l, (x l : ℝ) := fun k =>
    Finset.single_le_sum (f := fun l => (x l : ℝ)) (fun l _ => NNReal.coe_nonneg _)
      (Finset.mem_univ k)
  intro k
  by_cases hk : k = i
  · subst hk
    rw [Function.update_self]
    calc _ = ∑ l ∈ Finset.univ.filter
            (fun l => l ≠ k ∧ Function.update x k y l ≤ y), (x l : ℝ) := by
          apply Finset.sum_congr rfl
          intro l hl
          rw [Function.update_of_ne (Finset.mem_filter.1 hl).2.1]
      _ ≤ ∑ l, (x l : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => NNReal.coe_nonneg _)
      _ < y := hy
  · rw [Function.update_of_ne hk]
    have hsub : ∀ l ∈ Finset.univ.filter (fun l => l ≠ k ∧ Function.update x i y l ≤ x k),
        l ≠ i := by
      intro l hl h
      subst h
      have h1 := (Finset.mem_filter.1 hl).2.2
      rw [Function.update_self] at h1
      have h2 : (y : ℝ) ≤ x k := by exact_mod_cast h1
      linarith [hle k]
    calc _ = ∑ l ∈ Finset.univ.filter
            (fun l => l ≠ k ∧ Function.update x i y l ≤ x k), (x l : ℝ) := by
          apply Finset.sum_congr rfl
          intro l hl
          rw [Function.update_of_ne (hsub l hl)]
      _ ≤ ∑ l ∈ Finset.univ.filter (fun l => l ≠ k ∧ x l ≤ x k), (x l : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro l hl
            have h1 := Finset.mem_filter.1 hl
            rw [Function.update_of_ne (hsub l hl)] at h1
            exact Finset.mem_filter.2 h1
          · intros; exact NNReal.coe_nonneg _
      _ < x k := hx k

lemma g3_recip {n : ℕ} (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) (hn : 2 ≤ n)
    (hratio : ∀ i j : Fin n, (j : ℕ) = (i : ℕ) + 1 → (n : ℝ) * r j ≤ r i) :
    ∀ k : Fin n, ∑ l ∈ Finset.univ.filter (fun l : Fin n => l < k), 1 / r l < 1 / r k := by
  suffices h : ∀ a (ha : a < n),
      ∑ l ∈ Finset.univ.filter (fun l : Fin n => (l : ℕ) < a), 1 / r l < 1 / r ⟨a, ha⟩ by
    intro k
    have h1 := h k k.2
    have hset : Finset.univ.filter (fun l : Fin n => l < k) =
        Finset.univ.filter (fun l : Fin n => (l : ℕ) < k) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
    rw [hset]
    exact h1
  intro a
  induction a with
  | zero =>
    intro ha
    have h0 : Finset.univ.filter (fun l : Fin n => (l : ℕ) < 0) = ∅ := by
      ext l
      simp
    rw [h0, Finset.sum_empty]
    exact one_div_pos.2 (hr _)
  | succ a ih =>
    intro ha
    have hset : Finset.univ.filter (fun l : Fin n => (l : ℕ) < a + 1) =
        insert ⟨a, by omega⟩ (Finset.univ.filter (fun l : Fin n => (l : ℕ) < a)) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    rw [hset, Finset.sum_insert (by simp)]
    have h1 := ih (by omega)
    have h2 := hratio ⟨a, by omega⟩ ⟨a + 1, ha⟩ rfl
    have hra := hr ⟨a, by omega⟩
    have hrb := hr ⟨a + 1, ha⟩
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have h3 : 2 / r ⟨a, by omega⟩ ≤ 1 / r ⟨a + 1, ha⟩ := by
      rw [div_le_div_iff₀ hra hrb]
      nlinarith
    have h4 : 1 / r ⟨a, by omega⟩ + 1 / r ⟨a, by omega⟩ = 2 / r ⟨a, by omega⟩ := by ring
    linarith

lemma g3_supInc_eps {n : ℕ} [NeZero n] (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) (hn : 2 ≤ n)
    (hratio : ∀ i j : Fin n, (j : ℕ) = (i : ℕ) + 1 → (n : ℝ) * r j ≤ r i)
    (ε : ℝ≥0) (hε : 0 < ε) : SupInc (pointEps r ε) := by
  have hv : ∀ k, ((pointEps r ε k : ℝ≥0) : ℝ) = r 0 * ε * (1 / r k) := by
    intro k
    simp only [pointEps]
    rw [Real.coe_toNNReal _ (by have := hr 0; have := hr k; positivity)]
    ring
  have hc : 0 < r 0 * (ε : ℝ) := mul_pos (hr 0) (by exact_mod_cast hε)
  have hrec := g3_recip r hr hn hratio
  have hmono : ∀ l k : Fin n, l < k → 1 / r l < 1 / r k := by
    intro l k hlk
    refine lt_of_le_of_lt ?_ (hrec k)
    exact Finset.single_le_sum (f := fun l => 1 / r l)
      (fun l _ => le_of_lt (one_div_pos.2 (hr l))) (by simp [hlk])
  intro k
  calc _ ≤ ∑ l ∈ Finset.univ.filter (fun l : Fin n => l < k), ((pointEps r ε l : ℝ≥0) : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro l hl
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
          rcases lt_trichotomy l k with h | h | h
          · exact h
          · exact absurd h hl.1
          · exfalso
            have h1 : ((pointEps r ε l : ℝ≥0) : ℝ) ≤ pointEps r ε k := by exact_mod_cast hl.2
            rw [hv, hv] at h1
            have := hmono k l h
            have := mul_lt_mul_of_pos_left this hc
            linarith
        · intros; exact NNReal.coe_nonneg _
    _ = r 0 * ε * ∑ l ∈ Finset.univ.filter (fun l : Fin n => l < k), 1 / r l := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => hv l
    _ < r 0 * ε * (1 / r k) := mul_lt_mul_of_pos_left (hrec k) hc
    _ = _ := (hv k).symm

lemma g3_approx {n : ℕ} (r : Fin n → ℝ) (R : ℝ) (hr0 : ∀ k, 0 ≤ r k) (hrR : ∀ k, r k ≤ R)
    (T : Finset (Fin n)) (j : Fin n) (hj : j ∈ T) (w : Attr n) :
    |welfare r T w - r j| * (1 + ∑ k ∈ T, (w k : ℝ)) ≤
      R * (1 + ∑ k ∈ T.erase j, (w k : ℝ)) := by
  have hs0 : 0 ≤ ∑ k ∈ T, (w k : ℝ) := Finset.sum_nonneg fun k _ => NNReal.coe_nonneg _
  have hD : 0 < 1 + ∑ k ∈ T, (w k : ℝ) := by linarith
  have hw : welfare r T w = (∑ k ∈ T, r k * w k) / (1 + ∑ k ∈ T, (w k : ℝ)) := by
    unfold welfare choiceProb
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [if_pos hk]
    ring
  have e1 := Finset.add_sum_erase T (fun k => r k * (w k : ℝ)) hj
  have e2 := Finset.add_sum_erase T (fun k => (w k : ℝ)) hj
  have e3 : ∑ k ∈ T.erase j, (r k - r j) * (w k : ℝ) =
      ∑ k ∈ T.erase j, r k * (w k : ℝ) - r j * ∑ k ∈ T.erase j, (w k : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hP1 : ∑ k ∈ T.erase j, (r k - r j) * (w k : ℝ) ≤ R * ∑ k ∈ T.erase j, (w k : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_right (by linarith [hr0 j, hrR k]) (NNReal.coe_nonneg _)
  have hP2 : -(R * ∑ k ∈ T.erase j, (w k : ℝ)) ≤ ∑ k ∈ T.erase j, (r k - r j) * (w k : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun k _ => by
      have := NNReal.coe_nonneg (w k)
      nlinarith [hr0 k, hrR j]
  have hs1 : 0 ≤ ∑ k ∈ T.erase j, (w k : ℝ) := Finset.sum_nonneg fun k _ => NNReal.coe_nonneg _
  have key : (welfare r T w - r j) * (1 + ∑ k ∈ T, (w k : ℝ)) =
      ∑ k ∈ T.erase j, (r k - r j) * (w k : ℝ) - r j := by
    rw [hw, sub_mul, div_mul_cancel₀ _ hD.ne']
    rw [e3, ← e1, ← e2]
    ring
  rw [← abs_of_pos hD, ← abs_mul, key]
  have hR0 : 0 ≤ R := le_trans (hr0 j) (hrR j)
  rw [abs_le]
  constructor <;> nlinarith [hr0 j, hrR j]

lemma g3_alg (e c a x R : ℝ) (he : 0 ≤ e) (hc : 1 ≤ c) (hca : c ≤ a) (hx : 0 < x) (hR : 0 ≤ R)
    (h : e * (c + a ^ 2 / x) ≤ R * c) : e ≤ R * x := by
  have ht : a ^ 2 / x * x = a ^ 2 := div_mul_cancel₀ _ hx.ne'
  have h1 : e * (a ^ 2 / x) ≤ R * a := by nlinarith
  have h2 : e * a ^ 2 ≤ R * a * x := by
    have := mul_le_mul_of_nonneg_right h1 hx.le
    nlinarith
  have ha : 0 < a := by linarith
  have h3 : e * a ≤ R * x := by
    have : (e * a) * a ≤ (R * x) * a := by nlinarith
    exact le_of_mul_le_mul_right this ha
  nlinarith

lemma g3_step {n : ℕ} (r : Fin n → ℝ) (m : Mechanism n) (hIC : IsIC r m) (i : Fin n)
    (hr : 0 < r i) (v : Attr n) (S : Finset (Fin n)) (hS : m.alloc v = S) (hiS : i ∈ S)
    (hv : SupInc v) (hvi : 0 < (v i : ℝ)) (hvi1 : (v i : ℝ) ≤ 1 / 2) :
    m.alloc (Function.update v i (Real.toNNReal (others v i S ^ 2 / v i))) = S := by
  have ha := cor51_oth_pos v i S
  have hy : ((Real.toNNReal (others v i S ^ 2 / v i) : ℝ≥0) : ℝ) = others v i S ^ 2 / v i :=
    Real.coe_toNNReal _ (by positivity)
  refine g3_cor51 r m hIC i hr v S hS hiS (by exact_mod_cast hvi) ?_ (g3_tie m v hv i S hiS) _
    ?_ ?_ ?_
  · intro T _ _
    have hb := cor51_oth_pos v i T
    have : (1 : ℝ) ≤ others v i S * others v i T := one_le_mul_of_one_le_of_one_le ha hb
    nlinarith
  · rw [← NNReal.coe_le_coe, hy, le_div_iff₀ hvi]
    nlinarith
  · intro T _ _ hlt
    rw [hy]
    apply div_lt_div_of_pos_right _ hvi
    nlinarith
  · intro T _ _ hlt
    rw [hy]
    apply div_lt_div_of_pos_right _ hvi
    nlinarith

theorem g3_two_sellers_pf {n : ℕ} [NeZero n] (r : Fin n → ℝ) (hr : ∀ i, 0 < r i)
    (hratio : ∀ i j : Fin n, (j : ℕ) = (i : ℕ) + 1 → (n : ℝ) * r j ≤ r i)
    (m : Mechanism n) (hIC : IsIC r m) (i j : Fin n) (hij : i < j) :
    ∀ η : ℝ, 0 < η → ∃ ε₀ : ℝ≥0, 0 < ε₀ ∧ ∀ ε : ℝ≥0, 0 < ε → ε < ε₀ →
      ∀ S : Finset (Fin n), i ∈ S → j ∈ S → m.alloc (pointEps r ε) = S →
        ∃ w : Attr n, w ≠ 0 ∧ m.alloc w = S ∧
          |welfare r S w - r j| ≤ η ∧ |welfare r (S.erase j) w - r i| ≤ η ∧
          welfare r S w ≤ (r j / r i + η) * firstBest r w := by
  intro η hη
  have hn : 2 ≤ n := by
    have := j.2
    have : (i : ℕ) < j := hij
    omega
  have hji : j ≠ i := hij.ne'
  set R : ℝ := ∑ k, r k with hRdef
  have hrR : ∀ k, r k ≤ R := fun k =>
    Finset.single_le_sum (f := r) (fun l _ => (hr l).le) (Finset.mem_univ k)
  have hR : 0 < R := lt_of_lt_of_le (hr i) (hrR i)
  set C : ℝ := ∑ k, r 0 / r k with hCdef
  have hC : 0 < C := by
    have h1 : r 0 / r 0 ≤ C := Finset.single_le_sum (f := fun k => r 0 / r k)
      (fun l _ => (div_pos (hr 0) (hr l)).le) (Finset.mem_univ 0)
    have h2 := div_pos (hr 0) (hr 0)
    linarith
  set ρ : ℝ := r j / r i + η with hρ
  have hρ0 : 0 < ρ := by have := div_pos (hr j) (hr i); linarith
  set η' : ℝ := min η (η * r i / (1 + ρ)) with hη'
  have hη'0 : 0 < η' := lt_min hη (div_pos (mul_pos hη (hr i)) (by linarith))
  have hη'η : η' ≤ η := min_le_left _ _
  have hη'2 : η' * (1 + ρ) ≤ η * r i := by
    have := min_le_right η (η * r i / (1 + ρ))
    rwa [le_div_iff₀ (by linarith)] at this
  set δ : ℝ := min (1 / 2) (η' / R) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos hη'0 hR)
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hδR : R * δ ≤ η' := by
    have := min_le_right (1 / 2 : ℝ) (η' / R)
    rw [le_div_iff₀ hR] at this
    linarith
  refine ⟨Real.toNNReal (δ / C), Real.toNNReal_pos.2 (div_pos hδ0 hC), ?_⟩
  intro ε hε hεε₀ S hiS hjS hS
  have hεr : (ε : ℝ) < δ / C := (Real.lt_toNNReal_iff_coe_lt).1 hεε₀
  have hCε : C * ε < δ := by
    rw [lt_div_iff₀ hC] at hεr
    linarith
  set v := pointEps r ε with hvdef
  have hv : ∀ k, (v k : ℝ) = r 0 / r k * ε := fun k =>
    Real.coe_toNNReal _ (by have := hr 0; have := hr k; positivity)
  have hε0 : (0 : ℝ) < ε := by exact_mod_cast hε
  have hvpos : ∀ k, 0 < (v k : ℝ) := fun k => by
    rw [hv]; have := hr 0; have := hr k; positivity
  have hvsum : ∑ k, (v k : ℝ) = C * ε := by
    rw [hCdef, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => hv k
  have hvle : ∀ k, (v k : ℝ) ≤ C * ε := fun k => by
    rw [← hvsum]
    exact Finset.single_le_sum (f := fun l => (v l : ℝ)) (fun l _ => NNReal.coe_nonneg _)
      (Finset.mem_univ k)
  have hvsmall : ∀ k, (v k : ℝ) ≤ 1 / 2 := fun k => by linarith [hvle k]
  have hRv : ∀ k, R * (v k : ℝ) ≤ η' := fun k => by
    have := mul_le_mul_of_nonneg_left (hvle k) hR.le
    nlinarith
  have hsup := g3_supInc_eps r hr hn hratio ε hε
  -- first step: raise seller i
  set a := others v i S with ha
  have ha1 : 1 ≤ a := cor51_oth_pos v i S
  set y1 : ℝ≥0 := Real.toNNReal (a ^ 2 / v i) with hy1def
  have hy1 : (y1 : ℝ) = a ^ 2 / v i := Real.coe_toNNReal _ (by positivity)
  have hy1ge : 2 ≤ (y1 : ℝ) := by
    rw [hy1, le_div_iff₀ (hvpos i)]
    nlinarith [hvsmall i]
  have hS1 : m.alloc (Function.update v i y1) = S :=
    g3_step r m hIC i (hr i) v S hS hiS hsup (hvpos i) (hvsmall i)
  set v' := Function.update v i y1 with hv'def
  have hv'j : v' j = v j := Function.update_of_ne hji _ _
  have hsup' : SupInc v' := g3_supInc_update v hsup i y1 (by rw [hvsum]; linarith)
  -- second step: raise seller j
  set b := others v' j S with hb
  have hb1 : 1 ≤ b := cor51_oth_pos v' j S
  set y2 : ℝ≥0 := Real.toNNReal (b ^ 2 / v' j) with hy2def
  have hy2 : (y2 : ℝ) = b ^ 2 / v j := by
    rw [hy2def, Real.coe_toNNReal _ (by positivity), hv'j]
  have hS2 : m.alloc (Function.update v' j y2) = S :=
    g3_step r m hIC j (hr j) v' S hS1 hjS hsup' (by rw [hv'j]; exact hvpos j)
      (by rw [hv'j]; exact hvsmall j)
  set w := Function.update v' j y2 with hwdef
  have hwj : w j = y2 := Function.update_self _ _ _
  have hwi : w i = y1 := by
    rw [hwdef, Function.update_of_ne hji.symm, hv'def, Function.update_self]
  have hwo : ∀ k, k ≠ i → k ≠ j → w k = v k := fun k hki hkj => by
    rw [hwdef, Function.update_of_ne hkj, hv'def, Function.update_of_ne hki]
  have hr0 : ∀ k, 0 ≤ r k := fun k => (hr k).le
  -- error for S
  have herr1 : |welfare r S w - r j| ≤ η' := by
    have h := g3_approx r R hr0 hrR S j hjS w
    have hs : ∑ k ∈ S.erase j, (w k : ℝ) = b - 1 := by
      rw [hb, others]
      have : ∑ k ∈ S.erase j, (w k : ℝ) = ∑ k ∈ S.erase j, (v' k : ℝ) :=
        Finset.sum_congr rfl fun k hk => by
          rw [hwdef, Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      rw [this]
      ring
    rw [← Finset.add_sum_erase S _ hjS, hs, hwj, hy2] at h
    have h' : |welfare r S w - r j| * (b + b ^ 2 / v j) ≤ R * b := by
      have e1 : 1 + (b ^ 2 / v j + (b - 1)) = b + b ^ 2 / v j := by ring
      have e2 : 1 + (b - 1) = b := by ring
      rw [e1, e2] at h
      exact h
    have := g3_alg _ b b _ R (abs_nonneg _) hb1 le_rfl (hvpos j) hR.le h'
    linarith [hRv j]
  -- error for S \ {j}
  have hiS' : i ∈ S.erase j := Finset.mem_erase.2 ⟨hji.symm, hiS⟩
  have herr2 : |welfare r (S.erase j) w - r i| ≤ η' := by
    have h := g3_approx r R hr0 hrR (S.erase j) i hiS' w
    set c := 1 + ∑ k ∈ (S.erase j).erase i, (w k : ℝ) with hc
    have hc1 : 1 ≤ c := by
      have : 0 ≤ ∑ k ∈ (S.erase j).erase i, (w k : ℝ) :=
        Finset.sum_nonneg fun k _ => NNReal.coe_nonneg _
      linarith
    have hca : c ≤ a := by
      rw [hc, ha, others]
      have : ∑ k ∈ (S.erase j).erase i, (w k : ℝ) = ∑ k ∈ (S.erase j).erase i, (v k : ℝ) :=
        Finset.sum_congr rfl fun k hk => by
          have hk1 := Finset.ne_of_mem_erase hk
          have hk2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
          rw [hwo k hk1 hk2]
      rw [this]
      have hsub : (S.erase j).erase i ⊆ S.erase i := by
        intro k hk
        exact Finset.mem_erase.2 ⟨Finset.ne_of_mem_erase hk,
          Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk)⟩
      have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => (v k : ℝ)) hsub
        (fun _ _ _ => NNReal.coe_nonneg _)
      linarith
    rw [← Finset.add_sum_erase (S.erase j) _ hiS', hwi, hy1] at h
    have h' : |welfare r (S.erase j) w - r i| * (c + a ^ 2 / v i) ≤ R * c := by
      have e1 : 1 + (a ^ 2 / v i + ∑ k ∈ (S.erase j).erase i, (w k : ℝ)) = c + a ^ 2 / v i := by
        rw [hc]; ring
      rw [e1] at h
      exact h
    have := g3_alg _ c a _ R (abs_nonneg _) hc1 hca (hvpos i) hR.le h'
    linarith [hRv i]
  refine ⟨w, ?_, hS2, le_trans herr1 hη'η, le_trans herr2 hη'η, ?_⟩
  · intro h
    have := congrFun h j
    rw [hwj] at this
    have h2 : (y2 : ℝ) = 0 := by rw [this]; rfl
    rw [hy2] at h2
    have : 0 < b ^ 2 / v j := by have := hvpos j; positivity
    linarith
  · have hFB : welfare r (S.erase j) w ≤ firstBest r w :=
      Finset.le_sup' (fun T => welfare r T w) (Finset.mem_univ _)
    have h1 := (abs_le.1 herr1).2
    have h2 := (abs_le.1 herr2).1
    have hρri : ρ * r i = r j + η * r i := by
      have := (hr i).ne'
      rw [hρ, add_mul, div_mul_cancel₀ _ this]
    have e1 : ρ * (r i - η') = ρ * r i - ρ * η' := by ring
    have e2 : η' * (1 + ρ) = η' + ρ * η' := by ring
    have h3 : ρ * (r i - η') ≤ ρ * firstBest r w :=
      mul_le_mul_of_nonneg_left (by linarith) hρ0.le
    linarith

theorem g3_singleton_pf {n : ℕ} [NeZero n] (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) :
    ∀ η : ℝ, 0 < η → ∃ ε₀ : ℝ≥0, 0 < ε₀ ∧ ∀ ε : ℝ≥0, 0 < ε → ε < ε₀ →
      welfare r Finset.univ (pointEps r ε) = firstBest r (pointEps r ε) ∧
      ∀ i : Fin n,
        (1 / (n : ℝ) - η) * firstBest r (pointEps r ε) ≤ welfare r {i} (pointEps r ε) ∧
        welfare r {i} (pointEps r ε) ≤ (1 / (n : ℝ) + η) * firstBest r (pointEps r ε) := by
  intro η hη
  set c := r 0 with hc_def
  have hc : 0 < c := hr 0
  set A : ℝ := ∑ k, c / r k with hA_def
  have hA : 0 ≤ A := Finset.sum_nonneg fun k _ => (div_pos hc (hr k)).le
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  set δ : ℝ := min (1 / (n : ℝ)) ((n : ℝ) * η) with hδ_def
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨Real.toNNReal (δ / (A + 1)), by simp; positivity, ?_⟩
  intro ε hε hεlt
  have hε' : (0 : ℝ) < ε := hε
  have hεlt' : (ε : ℝ) < δ / (A + 1) := by
    have := (Real.lt_toNNReal_iff_coe_lt).1 hεlt
    exact this
  have hAε : A * ε ≤ δ := by
    have h1 : (ε : ℝ) * (A + 1) < δ := (lt_div_iff₀ (by linarith)).1 hεlt'
    nlinarith
  have hAε1 : A * ε ≤ 1 / n := hAε.trans (min_le_left _ _)
  have hAε2 : A * ε ≤ n * η := hAε.trans (min_le_right _ _)
  have hv : ∀ k, ((pointEps r ε k : ℝ≥0) : ℝ) = c / r k * ε := by
    intro k
    simp only [pointEps]
    rw [Real.coe_toNNReal _ (by have := (div_pos hc (hr k)); positivity)]
  have hW : ∀ S : Finset (Fin n), welfare r S (pointEps r ε) =
      S.card * (c * ε) / (1 + (∑ k ∈ S, c / r k) * ε) := by
    intro S
    unfold welfare choiceProb
    rw [Finset.sum_congr rfl (g := fun _ => c * ε / (1 + (∑ k ∈ S, c / r k) * ε))]
    · rw [Finset.sum_const, nsmul_eq_mul]; ring
    · intro i hi
      rw [if_pos hi]
      simp_rw [hv]
      rw [← Finset.sum_mul]
      have := hr i
      field_simp
  have haS : ∀ S : Finset (Fin n), 0 ≤ ∑ k ∈ S, c / r k :=
    fun S => Finset.sum_nonneg fun k _ => (div_pos hc (hr k)).le
  have hcε : 0 < c * ε := mul_pos hc hε'
  have hFB : firstBest r (pointEps r ε) = welfare r Finset.univ (pointEps r ε) := by
    apply le_antisymm
    · apply Finset.sup'_le
      intro S _
      rw [hW, hW, Finset.card_univ, Fintype.card_fin, ← hA_def]
      by_cases hS : S = Finset.univ
      · subst hS; rw [Finset.card_univ, Fintype.card_fin]
      have hs : S.card + 1 ≤ n := by
        have := Finset.card_lt_card (Finset.ssubset_univ_iff.2 hS)
        simp at this; omega
      have hs' : (S.card : ℝ) + 1 ≤ n := by exact_mod_cast hs
      have hs0 : (0 : ℝ) ≤ S.card := by positivity
      have hx : (n : ℝ) * (A * ε) ≤ 1 := by
        rw [le_div_iff₀ hn] at hAε1; linarith
      have hAε0 : 0 ≤ A * ε := by positivity
      have haSε : 0 ≤ (∑ k ∈ S, c / r k) * ε := by have := haS S; positivity
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have key : (S.card : ℝ) * (1 + A * ε) ≤ n * (1 + (∑ k ∈ S, c / r k) * ε) := by
        nlinarith
      nlinarith
    · exact Finset.le_sup' (fun S => welfare r S (pointEps r ε)) (Finset.mem_univ _)
  refine ⟨hFB.symm, fun i => ?_⟩
  rw [hFB, hW, hW, Finset.card_univ, Fintype.card_fin, Finset.card_singleton,
    Finset.sum_singleton, ← hA_def]
  have hai : c / r i ≤ A := by
    rw [hA_def]
    exact Finset.single_le_sum (f := fun k => c / r k)
      (fun k _ => (div_pos hc (hr k)).le) (Finset.mem_univ i)
  have hai0 : 0 ≤ c / r i := (div_pos hc (hr i)).le
  have hAε0 : 0 ≤ A * ε := by positivity
  have hD1 : 0 < 1 + c / r i * ε := by positivity
  have hD2 : 0 < 1 + A * ε := by positivity
  push_cast
  constructor
  · have h1 : (1 / (n : ℝ) - η) * (n * (c * ε) / (1 + A * ε)) ≤ c * ε / (1 + A * ε) := by
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hD2.le
      have : (1 / (n : ℝ) - η) * n = 1 - n * η := by field_simp
      nlinarith
    refine h1.trans ?_
    rw [one_mul]
    apply div_le_div_of_nonneg_left hcε.le hD1
    nlinarith
  · have : (1 / (n : ℝ) + η) * (n * (c * ε) / (1 + A * ε)) =
        (1 + n * η) * (c * ε) / (1 + A * ε) := by field_simp
    rw [this, one_mul, le_div_iff₀ hD2]
    rw [div_mul_eq_mul_div, div_le_iff₀ hD1]
    have h3 : 1 + A * ε ≤ (1 + n * η) * (1 + c / r i * ε) := by
      nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ n * η) (mul_nonneg hai0 hε'.le)]
    nlinarith [mul_le_mul_of_nonneg_left h3 hcε.le]


lemma g3ub_chain {n : ℕ} (r : Fin n → ℝ) (hr : ∀ i, 0 < r i)
    (hratio : ∀ i j : Fin n, (j : ℕ) = (i : ℕ) + 1 → (n : ℝ) * r j ≤ r i) (hn : (1 : ℝ) ≤ n) :
    ∀ d : ℕ, ∀ i j : Fin n, (j : ℕ) = (i : ℕ) + 1 + d → (n : ℝ) * r j ≤ r i := by
  intro d
  induction d with
  | zero => intro i j h; exact hratio i j h
  | succ d ih =>
    intro i j h
    have hk : (i : ℕ) + 1 + d < n := by omega
    set k : Fin n := ⟨(i : ℕ) + 1 + d, hk⟩
    have h1 : (n : ℝ) * r j ≤ r k := hratio k j (by simp [k]; omega)
    have h2 : (n : ℝ) * r k ≤ r i := ih i k rfl
    have h3 : r k ≤ (n : ℝ) * r k := by nlinarith [hr k]
    linarith

lemma firstBest_nonneg' {n : ℕ} (r : Fin n → ℝ) (v : Attr n) : 0 ≤ firstBest r v := by
  have h : welfare r ∅ v ≤ firstBest r v :=
    Finset.le_sup' (fun S => welfare r S v) (Finset.mem_univ (∅ : Finset (Fin n)))
  have h0 : welfare r ∅ v = 0 := by simp [welfare]
  linarith

end SponsoredAssort

open SponsoredAssort in
theorem solution {n : ℕ} [NeZero n] (r : Fin n → ℝ) (hr : ∀ i, 0 < r i)
    (hratio : ∀ i j : Fin n, (j : ℕ) = (i : ℕ) + 1 → (n : ℝ) * r j ≤ r i)
    (m : Mechanism n) (hIC : IsIC r m) :
    ∀ η : ℝ, 0 < η → ∃ v : Attr n, v ≠ 0 ∧
      welfare r (m.alloc v) v ≤ (1 / (n : ℝ) + η) * firstBest r v := by
  classical
  intro η hη
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  have hnpos : (0 : ℝ) < n := by linarith
  obtain ⟨e1, he1, H1⟩ := g3_singleton_pf r hr η hη
  have H2 := fun (i j : Fin n) (hij : i < j) => g3_two_sellers_pf r hr hratio m hIC i j hij η hη
  let e : Fin n × Fin n → ℝ≥0 := fun p => if h : p.1 < p.2 then (H2 p.1 p.2 h).choose else 1
  have he : ∀ p, 0 < e p := by
    intro p
    simp only [e]
    split_ifs with h
    · exact (H2 p.1 p.2 h).choose_spec.1
    · exact one_pos
  have hne : (Finset.univ : Finset (Fin n × Fin n)).Nonempty := Finset.univ_nonempty
  set E := Finset.univ.inf' hne e with hE
  have hEpos : 0 < E := (Finset.lt_inf'_iff hne).2 fun p _ => he p
  set ε : ℝ≥0 := min e1 E / 2 with hεdef
  have hmin : 0 < min e1 E := lt_min he1 hEpos
  have hε : 0 < ε := by simp only [hεdef]; positivity
  have hεlt : ε < min e1 E := by simp only [hεdef]; exact NNReal.half_lt_self hmin.ne'
  have hε1 : ε < e1 := lt_of_lt_of_le hεlt (min_le_left _ _)
  have hεE : ε < E := lt_of_lt_of_le hεlt (min_le_right _ _)
  set v := pointEps r ε with hvdef
  have hFB0 := firstBest_nonneg' r v
  have hcoef : 0 ≤ 1 / (n : ℝ) + η := by positivity
  set S := m.alloc v with hSdef
  by_cases hS2 : 1 < S.card
  · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hS2
    obtain ⟨i, j, hi, hj, hij⟩ : ∃ i j, i ∈ S ∧ j ∈ S ∧ i < j := by
      rcases lt_or_gt_of_ne hab with h | h
      · exact ⟨a, b, ha, hb, h⟩
      · exact ⟨b, a, hb, ha, h⟩
    have hspec := (H2 i j hij).choose_spec
    have hεij : ε < (H2 i j hij).choose := by
      have : E ≤ e (i, j) := Finset.inf'_le _ (Finset.mem_univ _)
      have he' : e (i, j) = (H2 i j hij).choose := by simp [e, hij]
      rw [← he']; exact lt_of_lt_of_le hεE this
    obtain ⟨w, hw0, hwS, -, -, hwle⟩ := hspec.2 ε hε hεij S hi hj hSdef.symm
    refine ⟨w, hw0, ?_⟩
    rw [hwS]
    have hdj : (i : ℕ) < j := hij
    have hch : (n : ℝ) * r j ≤ r i :=
      g3ub_chain r hr hratio hn ((j : ℕ) - (i : ℕ) - 1) i j (by omega)
    have hq : r j / r i ≤ 1 / n := by
      rw [div_le_div_iff₀ (hr i) hnpos]; linarith
    have hFBw := firstBest_nonneg' r w
    calc welfare r S w ≤ (r j / r i + η) * firstBest r w := hwle
      _ ≤ (1 / n + η) * firstBest r w := by gcongr
  · have hv0 : v ≠ 0 := by
      intro h
      have h0 := congrFun h 0
      have : ((pointEps r ε 0 : ℝ≥0) : ℝ) = r 0 / r 0 * ε := by
        simp only [pointEps]
        rw [Real.coe_toNNReal _ (by have := div_pos (hr 0) (hr 0); positivity)]
      rw [← hvdef, h0] at this
      rw [div_self (hr 0).ne'] at this
      simp at this
      exact hε.ne' (by exact_mod_cast this.symm)
    refine ⟨v, hv0, ?_⟩
    rw [← hSdef]
    rcases Nat.lt_or_ge S.card 1 with h0 | h1
    · have : S = ∅ := Finset.card_eq_zero.1 (Nat.lt_one_iff.1 h0)
      rw [this]
      simp only [welfare, Finset.sum_empty]
      positivity
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.1 (le_antisymm (Nat.not_lt.1 hS2) h1)
      rw [hi]
      exact ((H1 ε hε hε1).2 i).2
