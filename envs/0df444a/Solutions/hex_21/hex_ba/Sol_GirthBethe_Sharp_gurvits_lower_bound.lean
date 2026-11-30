-- Prove2me | solution 1 for GirthBethe.Sharp.gurvits_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:33:45.043899+00:00
-- url     : https://prove2.me/submissions/021a6aef-b27e-415e-ae9d-2a5f74e1f542

import Mathlib
import Definitions.hex_1e.hex_39.Def_GirthBethe_Sharp_BethePermanent

open Finset

namespace GBx_GUR

variable {n : ℕ}

noncomputable def Zl (w : Fin n → Fin n → ℝ) (lam mu : Fin n → ℝ) :
    List (Fin n) → Finset (Fin n) → ℝ
  | [], T => ∏ j ∈ T, mu j
  | i :: l, T => lam i * Zl w lam mu l T + ∑ k ∈ T, w i k * Zl w lam mu l (T.erase k)

lemma offdiag_comm (T : Finset (Fin n)) (f : Fin n → Fin n → ℝ) :
    ∑ k ∈ T, ∑ k' ∈ T.erase k, f k k' = ∑ k' ∈ T, ∑ k ∈ T.erase k', f k k' := by
  have h1 : ∀ k ∈ T, ∑ k' ∈ T.erase k, f k k' = ∑ k' ∈ T, f k k' - f k k := fun k hk =>
    Finset.sum_erase_eq_sub hk
  have h2 : ∀ k' ∈ T, ∑ k ∈ T.erase k', f k k' = ∑ k ∈ T, f k k' - f k' k' := fun k hk =>
    Finset.sum_erase_eq_sub hk
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, Finset.sum_comm]

lemma Zl_swap (w : Fin n → Fin n → ℝ) (lam mu : Fin n → ℝ) (a b : Fin n) (l : List (Fin n))
    (T : Finset (Fin n)) : Zl w lam mu (a :: b :: l) T = Zl w lam mu (b :: a :: l) T := by
  simp only [Zl, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  have h := offdiag_comm T (fun k k' => w a k * (w b k' * Zl w lam mu l ((T.erase k).erase k')))
  have h' : ∑ k' ∈ T, ∑ k ∈ T.erase k', w a k * (w b k' * Zl w lam mu l ((T.erase k).erase k'))
      = ∑ k' ∈ T, ∑ k ∈ T.erase k', w b k' * (w a k * Zl w lam mu l ((T.erase k').erase k)) := by
    refine Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.erase_right_comm]; ring
  rw [h, h']
  have e1 : ∑ x ∈ T, lam a * (w b x * Zl w lam mu l (T.erase x))
      = ∑ x ∈ T, w b x * (lam a * Zl w lam mu l (T.erase x)) :=
    Finset.sum_congr rfl fun _ _ => by ring
  have e2 : ∑ x ∈ T, w a x * (lam b * Zl w lam mu l (T.erase x))
      = ∑ x ∈ T, lam b * (w a x * Zl w lam mu l (T.erase x)) :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [e1, e2]; ring

lemma Zl_perm (w : Fin n → Fin n → ℝ) (lam mu : Fin n → ℝ) {l l' : List (Fin n)}
    (h : l.Perm l') : ∀ T, Zl w lam mu l T = Zl w lam mu l' T := by
  induction h with
  | nil => intro T; rfl
  | cons x _ ih => intro T; simp only [Zl, ih]
  | swap x y l => intro T; exact Zl_swap w lam mu y x l T
  | trans _ _ ih1 ih2 => intro T; rw [ih1, ih2]

noncomputable def Z (w : Fin n → Fin n → ℝ) (lam mu : Fin n → ℝ) (S T : Finset (Fin n)) : ℝ :=
  Zl w lam mu S.toList T

lemma Z_empty (w : Fin n → Fin n → ℝ) (lam mu : Fin n → ℝ) (T : Finset (Fin n)) :
    Z w lam mu ∅ T = ∏ j ∈ T, mu j := by
  simp [Z, Zl]

lemma Z_row (w : Fin n → Fin n → ℝ) (lam mu : Fin n → ℝ) {S : Finset (Fin n)} {u : Fin n}
    (hu : u ∈ S) (T : Finset (Fin n)) :
    Z w lam mu S T = lam u * Z w lam mu (S.erase u) T
      + ∑ k ∈ T, w u k * Z w lam mu (S.erase u) (T.erase k) := by
  have hp : S.toList.Perm (u :: (S.erase u).toList) := by
    have := Finset.toList_insert (Finset.notMem_erase u S)
    rwa [Finset.insert_erase hu] at this
  unfold Z; rw [Zl_perm w lam mu hp]; rfl

lemma Z_col (w : Fin n → Fin n → ℝ) (lam mu : Fin n → ℝ) (S : Finset (Fin n)) :
    ∀ {T : Finset (Fin n)} {v : Fin n}, v ∈ T →
    Z w lam mu S T = mu v * Z w lam mu S (T.erase v)
      + ∑ l ∈ S, w l v * Z w lam mu (S.erase l) (T.erase v) := by
  induction S using Finset.induction_on with
  | empty =>
    intro T v hv
    simp [Z_empty, Finset.mul_prod_erase T mu hv]
  | insert a S ha ih =>
    intro T v hv
    have hra : ∀ T', Z w lam mu (insert a S) T' = lam a * Z w lam mu S T'
        + ∑ k ∈ T', w a k * Z w lam mu S (T'.erase k) := by
      intro T'
      rw [Z_row w lam mu (Finset.mem_insert_self a S), Finset.erase_insert ha]
    have hrl : ∀ l ∈ S, ∀ T', Z w lam mu ((insert a S).erase l) T' =
        lam a * Z w lam mu (S.erase l) T' + ∑ k ∈ T', w a k * Z w lam mu (S.erase l) (T'.erase k) := by
      intro l hl T'
      have hal : a ≠ l := fun h => ha (h ▸ hl)
      rw [Finset.erase_insert_of_ne hal,
        Z_row w lam mu (Finset.mem_insert_self a _), Finset.erase_insert (fun h => ha (Finset.mem_of_mem_erase h))]
    rw [hra T, hra (T.erase v), Finset.sum_insert ha, Finset.erase_insert ha]
    have hS : ∑ l ∈ S, w l v * Z w lam mu ((insert a S).erase l) (T.erase v) =
        ∑ l ∈ S, w l v * (lam a * Z w lam mu (S.erase l) (T.erase v) +
          ∑ k ∈ T.erase v, w a k * Z w lam mu (S.erase l) ((T.erase v).erase k)) :=
      Finset.sum_congr rfl (fun l hl => by rw [hrl l hl (T.erase v)])
    rw [hS]
    rw [ih hv, ← Finset.add_sum_erase T _ hv]
    have hk : ∀ k ∈ T.erase v, w a k * Z w lam mu S (T.erase k) =
        w a k * (mu v * Z w lam mu S ((T.erase v).erase k)
          + ∑ l ∈ S, w l v * Z w lam mu (S.erase l) ((T.erase v).erase k)) := by
      intro k hk
      have hvk : v ∈ T.erase k := Finset.mem_erase.2 ⟨fun h => (Finset.mem_erase.1 hk).1 h.symm, hv⟩
      rw [ih hvk, Finset.erase_right_comm]
    rw [Finset.sum_congr rfl hk]
    simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := T.erase v) (t := S)]
    have e1 : ∀ (x y : Fin n), w a x * (w y v * Z w lam mu (S.erase y) ((T.erase v).erase x)) =
        w y v * (w a x * Z w lam mu (S.erase y) ((T.erase v).erase x)) := fun _ _ => by ring
    simp only [e1]
    have e2 : ∀ x, lam a * (w x v * Z w lam mu (S.erase x) (T.erase v)) =
        w x v * (lam a * Z w lam mu (S.erase x) (T.erase v)) := fun _ => by ring
    have e3 : ∀ x, w a x * (mu v * Z w lam mu S ((T.erase v).erase x)) =
        mu v * (w a x * Z w lam mu S ((T.erase v).erase x)) := fun _ => by ring
    simp only [e2, e3]
    ring


lemma Zl_nonneg (w : Fin n → Fin n → ℝ) (lam mu : Fin n → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (hl : ∀ i, 0 ≤ lam i) (hm : ∀ j, 0 ≤ mu j) (l : List (Fin n)) :
    ∀ T, 0 ≤ Zl w lam mu l T := by
  induction l with
  | nil => intro T; exact Finset.prod_nonneg fun j _ => hm j
  | cons i l ih =>
    intro T
    simp only [Zl]
    exact add_nonneg (mul_nonneg (hl i) (ih T))
      (Finset.sum_nonneg fun k _ => mul_nonneg (hw i k) (ih _))

lemma Z_nonneg (w : Fin n → Fin n → ℝ) (lam mu : Fin n → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (hl : ∀ i, 0 ≤ lam i) (hm : ∀ j, 0 ≤ mu j) (S T : Finset (Fin n)) :
    0 ≤ Z w lam mu S T := Zl_nonneg w lam mu hw hl hm _ T

lemma Zl_congr (w w' : Fin n → Fin n → ℝ) (lam lam' mu mu' : Fin n → ℝ) (l : List (Fin n)) :
    ∀ T : Finset (Fin n), (∀ i ∈ l, lam i = lam' i) → (∀ j ∈ T, mu j = mu' j) →
    (∀ i ∈ l, ∀ j ∈ T, w i j = w' i j) → Zl w lam mu l T = Zl w' lam' mu' l T := by
  induction l with
  | nil => intro T _ hm _; exact Finset.prod_congr rfl hm
  | cons i l ih =>
    intro T hl hm hw
    simp only [Zl]
    have hl' : ∀ i' ∈ l, lam i' = lam' i' := fun i' h => hl i' (List.mem_cons_of_mem _ h)
    have hw' : ∀ i' ∈ l, ∀ j ∈ T, w i' j = w' i' j := fun i' h => hw i' (List.mem_cons_of_mem _ h)
    rw [hl i List.mem_cons_self, ih T hl' hm hw']
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hw i List.mem_cons_self k hk, ih (T.erase k) hl' (fun j hj => hm j (Finset.mem_of_mem_erase hj))
      (fun i' h j hj => hw' i' h j (Finset.mem_of_mem_erase hj))]

lemma Z_congr {w w' : Fin n → Fin n → ℝ} {lam lam' mu mu' : Fin n → ℝ} {S T : Finset (Fin n)}
    (hl : ∀ i ∈ S, lam i = lam' i) (hm : ∀ j ∈ T, mu j = mu' j)
    (hw : ∀ i ∈ S, ∀ j ∈ T, w i j = w' i j) : Z w lam mu S T = Z w' lam' mu' S T :=
  Zl_congr w w' lam lam' mu mu' _ T (fun i h => hl i (Finset.mem_toList.1 h)) hm
    (fun i h => hw i (Finset.mem_toList.1 h))

/-- Two-vertex expansion of the monomer-dimer partition function. -/
lemma Z_two (w : Fin n → Fin n → ℝ) (lam mu : Fin n → ℝ) {S T : Finset (Fin n)} {u v : Fin n}
    (hu : u ∈ S) (hv : v ∈ T) :
    Z w lam mu S T = lam u * mu v * Z w lam mu (S.erase u) (T.erase v)
      + lam u * (∑ l ∈ S.erase u, w l v * Z w lam mu ((S.erase u).erase l) (T.erase v))
      + w u v * Z w lam mu (S.erase u) (T.erase v)
      + mu v * (∑ k ∈ T.erase v, w u k * Z w lam mu (S.erase u) ((T.erase v).erase k))
      + ∑ k ∈ T.erase v, ∑ l ∈ S.erase u,
          w u k * w l v * Z w lam mu ((S.erase u).erase l) ((T.erase v).erase k) := by
  rw [Z_row w lam mu hu T, Z_col w lam mu (S.erase u) hv, ← Finset.add_sum_erase T _ hv]
  have hk : ∀ k ∈ T.erase v, w u k * Z w lam mu (S.erase u) (T.erase k) =
      w u k * (mu v * Z w lam mu (S.erase u) ((T.erase v).erase k)
        + ∑ l ∈ S.erase u, w l v * Z w lam mu ((S.erase u).erase l) ((T.erase v).erase k)) := by
    intro k hk
    have hvk : v ∈ T.erase k := Finset.mem_erase.2 ⟨fun h => (Finset.mem_erase.1 hk).1 h.symm, hv⟩
    rw [Z_col w lam mu (S.erase u) hvk, Finset.erase_right_comm]
  rw [Finset.sum_congr rfl hk]
  simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  have e1 : ∀ x, w u x * (mu v * Z w lam mu (S.erase u) ((T.erase v).erase x)) =
      mu v * (w u x * Z w lam mu (S.erase u) ((T.erase v).erase x)) := fun _ => by ring
  have e2 : ∀ x y, w u x * (w y v * Z w lam mu ((S.erase u).erase y) ((T.erase v).erase x)) =
      w u x * w y v * Z w lam mu ((S.erase u).erase y) ((T.erase v).erase x) := fun _ _ => by ring
  simp only [e1, e2]
  ring

/-- The key bracket inequality, assuming the correlation inequality on `(S', T')`. -/
lemma key_of_corr (w : Fin n → Fin n → ℝ) (lam mu : Fin n → ℝ) (S' T' : Finset (Fin n))
    (a b : Fin n → ℝ) (ha : ∀ k, 0 ≤ a k) (hb : ∀ l, 0 ≤ b l)
    (hc : ∀ l ∈ S', ∀ k ∈ T', Z w lam mu (S'.erase l) T' * Z w lam mu S' (T'.erase k) ≤
      Z w lam mu S' T' * Z w lam mu (S'.erase l) (T'.erase k)) :
    (∑ k ∈ T', a k * Z w lam mu S' (T'.erase k)) * (∑ l ∈ S', b l * Z w lam mu (S'.erase l) T')
      ≤ Z w lam mu S' T' * ∑ k ∈ T', ∑ l ∈ S', a k * b l * Z w lam mu (S'.erase l) (T'.erase k) := by
  rw [Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l hl => ?_
  have := mul_le_mul_of_nonneg_left (hc l hl k hk) (mul_nonneg (ha k) (hb l))
  nlinarith [this]

theorem corr (w : Fin n → Fin n → ℝ) (lam mu : Fin n → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (hl : ∀ i, 0 ≤ lam i) (hm : ∀ j, 0 ≤ mu j) :
    ∀ m (S T : Finset (Fin n)) (u v : Fin n), S.card = m → u ∈ S → v ∈ T →
    Z w lam mu (S.erase u) T * Z w lam mu S (T.erase v) ≤
      Z w lam mu S T * Z w lam mu (S.erase u) (T.erase v) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro S T u v hS hu hv
  have hkey := key_of_corr w lam mu (S.erase u) (T.erase v) (fun k => w u k) (fun l => w l v)
    (fun k => hw u k) (fun l => hw l v) (fun l hl k hk => ih (S.erase u).card
      (by rw [← hS]; exact Finset.card_erase_lt_of_mem hu) (S.erase u) (T.erase v) l k rfl hl hk)
  rw [Z_two w lam mu hu hv, Z_col w lam mu (S.erase u) hv, Z_row w lam mu hu (T.erase v)]
  have hX := Z_nonneg w lam mu hw hl hm (S.erase u) (T.erase v)
  nlinarith [mul_nonneg (hw u v) (mul_nonneg hX hX)]

end GBx_GUR
namespace GBx_GUR

open Finset

variable {n : ℕ}

lemma Zl_w0 (lam mu : Fin n → ℝ) (l : List (Fin n)) : ∀ T,
    Zl (fun _ _ => 0) lam mu l T = (l.map lam).prod * ∏ j ∈ T, mu j := by
  induction l with
  | nil => intro T; simp [Zl]
  | cons i l ih => intro T; simp [Zl, ih]; ring

lemma Z_w0 (lam mu : Fin n → ℝ) (S T : Finset (Fin n)) :
    Z (fun _ _ => 0) lam mu S T = (∏ i ∈ S, lam i) * ∏ j ∈ T, mu j := by
  unfold Z; rw [Zl_w0, Finset.prod_map_toList]

open scoped Classical in
noncomputable def G (S T : Finset (Fin n)) : Finset (Fin n → Fin n) :=
  univ.filter (fun f => (∀ i, i ∉ S → f i = i) ∧ (∀ i ∈ S, f i ∈ T) ∧
    (∀ i ∈ S, ∀ j ∈ S, f i = f j → i = j))

lemma mem_G {S T : Finset (Fin n)} {f : Fin n → Fin n} : f ∈ G S T ↔
    (∀ i, i ∉ S → f i = i) ∧ (∀ i ∈ S, f i ∈ T) ∧ (∀ i ∈ S, ∀ j ∈ S, f i = f j → i = j) := by
  unfold G; simp

lemma Z0_eq (w : Fin n → Fin n → ℝ) : ∀ m (S T : Finset (Fin n)), S.card = m → S.card = T.card →
    Z w 0 0 S T = ∑ f ∈ G S T, ∏ i ∈ S, w i (f i) := by
  intro m
  induction m with
  | zero =>
    intro S T hS hST
    have hS0 : S = ∅ := Finset.card_eq_zero.1 hS
    have hT0 : T = ∅ := Finset.card_eq_zero.1 (hST ▸ hS)
    subst hS0; subst hT0
    have : G (∅ : Finset (Fin n)) ∅ = {fun i => i} := by
      ext f; simp only [mem_G, Finset.notMem_empty, not_false_eq_true, forall_const,
        IsEmpty.forall_iff, implies_true, and_true, Finset.mem_singleton]
      constructor
      · intro h; funext i; exact h i
      · rintro rfl; intro i; rfl
    rw [this, Z_empty]; simp
  | succ m ih =>
    intro S T hS hST
    obtain ⟨u, hu⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
    rw [Z_row w 0 0 hu T]
    simp only [Pi.zero_apply, zero_mul, zero_add]
    have hsum : ∀ k ∈ T, w u k * Z w 0 0 (S.erase u) (T.erase k) =
        ∑ g ∈ G (S.erase u) (T.erase k), w u k * ∏ i ∈ S.erase u, w i (g i) := by
      intro k hk
      rw [ih (S.erase u) (T.erase k) (by rw [Finset.card_erase_of_mem hu]; omega)
        (by rw [Finset.card_erase_of_mem hu, Finset.card_erase_of_mem hk]; omega), Finset.mul_sum]
    rw [Finset.sum_congr rfl hsum, Finset.sum_sigma']
    symm
    refine Finset.sum_nbij' (fun f => ⟨f u, Function.update f u u⟩)
      (fun x => Function.update x.2 u x.1) ?_ ?_ ?_ ?_ ?_
    · intro f hf
      obtain ⟨h1, h2, h3⟩ := mem_G.1 hf
      simp only [Finset.mem_sigma, mem_G]
      refine ⟨h2 u hu, ?_, ?_, ?_⟩
      · intro i hi
        by_cases hiu : i = u
        · subst hiu; simp
        · rw [Function.update_of_ne hiu]
          exact h1 i fun hiS => hi (Finset.mem_erase.2 ⟨hiu, hiS⟩)
      · intro i hi
        obtain ⟨hiu, hiS⟩ := Finset.mem_erase.1 hi
        rw [Function.update_of_ne hiu]
        exact Finset.mem_erase.2 ⟨fun h => hiu (h3 i hiS u hu h), h2 i hiS⟩
      · intro i hi j hj h
        obtain ⟨hiu, hiS⟩ := Finset.mem_erase.1 hi
        obtain ⟨hju, hjS⟩ := Finset.mem_erase.1 hj
        rw [Function.update_of_ne hiu, Function.update_of_ne hju] at h
        exact h3 i hiS j hjS h
    · rintro ⟨k, g⟩ hx
      simp only [Finset.mem_sigma] at hx
      obtain ⟨hk, hg⟩ := hx
      obtain ⟨g1, g2, g3⟩ := mem_G.1 hg
      rw [mem_G]
      refine ⟨?_, ?_, ?_⟩
      · intro i hi
        have hiu : i ≠ u := fun h => hi (h ▸ hu)
        rw [Function.update_of_ne hiu]
        exact g1 i fun h => hi (Finset.mem_of_mem_erase h)
      · intro i hi
        by_cases hiu : i = u
        · subst hiu; simpa using hk
        · rw [Function.update_of_ne hiu]
          exact Finset.mem_of_mem_erase (g2 i (Finset.mem_erase.2 ⟨hiu, hi⟩))
      · intro i hi j hj h
        dsimp only at h
        by_cases hiu : i = u <;> by_cases hju : j = u
        · rw [hiu, hju]
        · exfalso
          subst hiu
          rw [Function.update_self, Function.update_of_ne hju] at h
          have := g2 j (Finset.mem_erase.2 ⟨hju, hj⟩)
          rw [← h] at this
          exact Finset.notMem_erase _ _ this
        · exfalso
          subst hju
          rw [Function.update_self, Function.update_of_ne hiu] at h
          have := g2 i (Finset.mem_erase.2 ⟨hiu, hi⟩)
          rw [h] at this
          exact Finset.notMem_erase _ _ this
        · rw [Function.update_of_ne hiu, Function.update_of_ne hju] at h
          exact g3 i (Finset.mem_erase.2 ⟨hiu, hi⟩) j (Finset.mem_erase.2 ⟨hju, hj⟩) h
    · intro f _
      simp
    · rintro ⟨k, g⟩ hx
      simp only [Finset.mem_sigma] at hx
      have hgu : g u = u := (mem_G.1 hx.2).1 u (Finset.notMem_erase u S)
      simp only [Function.update_self, Function.update_idem]
      rw [Function.update_eq_self_iff.2 hgu.symm]
    · intro f _
      simp only
      rw [← Finset.mul_prod_erase S _ hu]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

lemma per_eq_G (A : Matrix (Fin n) (Fin n) ℝ) :
    A.permanent = ∑ f ∈ G univ univ, ∏ i, A i (f i) := by
  rw [← Matrix.permanent_transpose, Matrix.permanent]
  simp only [Matrix.transpose_apply]
  refine Finset.sum_nbij' (fun σ => ⇑σ) (fun f => if h : Function.Injective f then
      Equiv.ofBijective f (Finite.injective_iff_bijective.mp h) else 1) ?_ ?_ ?_ ?_ ?_
  · intro σ _
    rw [mem_G]
    exact ⟨fun i hi => absurd (Finset.mem_univ i) hi, fun i _ => Finset.mem_univ _,
      fun i _ j _ h => σ.injective h⟩
  · intro _ _; exact Finset.mem_univ _
  · intro σ _
    simp only [dif_pos σ.injective]
    ext i; simp
  · intro f hf
    have hinj : Function.Injective f := fun i j h =>
      (mem_G.1 hf).2.2 i (Finset.mem_univ _) j (Finset.mem_univ _) h
    simp only [dif_pos hinj]
    funext i; simp
  · intro σ _; rfl

/-! The polynomials `Q_D`. -/

noncomputable def wD (A : Matrix (Fin n) (Fin n) ℝ) (D : Finset (Fin n × Fin n)) :
    Fin n → Fin n → ℝ :=
  fun i j => if (i, j) ∈ D then A i j else 0

noncomputable def lD (A : Matrix (Fin n) (Fin n) ℝ) (D : Finset (Fin n × Fin n))
    (y : Fin n × Fin n → ℝ) : Fin n → ℝ :=
  fun i => ∑ j, if (i, j) ∈ D then 0 else A i j * y (i, j)

noncomputable def mD (D : Finset (Fin n × Fin n)) (z : Fin n × Fin n → ℝ) : Fin n → ℝ :=
  fun j => ∑ i, if (i, j) ∈ D then 0 else z (i, j)

noncomputable def Q (A : Matrix (Fin n) (Fin n) ℝ) (D : Finset (Fin n × Fin n))
    (y z : Fin n × Fin n → ℝ) : ℝ :=
  Z (wD A D) (lD A D y) (mD D z) univ univ

end GBx_GUR

namespace GBx_GUR

lemma biv_core (a b c d K α : ℝ) (ha : 0 < a) (hd : 0 < d) (hb : 0 < b) (hc : 0 < c)
    (hbc : b * c = a * d) (hα0 : 0 < α) (hα1 : α < 1)
    (h : ∀ t s : ℝ, 0 < t → 0 < s → K * (t * s / α) ^ α ≤ a * t * s + b * t + c * s + d) :
    (1 - α) ^ (1 - α) * K ≤ a + d := by
  have h1α : 0 < 1 - α := by linarith
  have hd' : d = b * c / a := by field_simp; linarith
  have ht : 0 < c / a * (α / (1 - α)) := by positivity
  have hs : 0 < b / a * (α / (1 - α)) := by positivity
  have key := h _ _ ht hs
  set M := d * α / (a * (1 - α) ^ 2) with hMdef
  have hMpos : 0 < M := by positivity
  have hM : c / a * (α / (1 - α)) * (b / a * (α / (1 - α))) / α = M := by
    rw [hMdef, hd']; field_simp
  have hR : a * (c / a * (α / (1 - α))) * (b / a * (α / (1 - α))) + b * (c / a * (α / (1 - α)))
      + c * (b / a * (α / (1 - α))) + d = d / (1 - α) ^ 2 := by
    rw [hd']; field_simp; ring
  rw [hM, hR] at key
  have hMα : 0 < M ^ α := Real.rpow_pos_of_pos hMpos α
  have iden : (1 - α) ^ (1 - α) * (d / (1 - α) ^ 2) =
      (a / α) ^ α * (d / (1 - α)) ^ (1 - α) * M ^ α := by
    have p1 : 0 < (1 - α) ^ (1 - α) * (d / (1 - α) ^ 2) := by positivity
    have p2 : 0 < (a / α) ^ α * (d / (1 - α)) ^ (1 - α) * M ^ α := by positivity
    apply Real.log_injOn_pos (Set.mem_Ioi.2 p1) (Set.mem_Ioi.2 p2)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_rpow h1α, Real.log_rpow (by positivity),
      Real.log_rpow (by positivity), Real.log_rpow hMpos, hMdef,
      Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
    push_cast; ring
  have step : (1 - α) ^ (1 - α) * K ≤ (a / α) ^ α * (d / (1 - α)) ^ (1 - α) := by
    have h1 : (1 - α) ^ (1 - α) * K * M ^ α ≤ (a / α) ^ α * (d / (1 - α)) ^ (1 - α) * M ^ α := by
      rw [← iden, mul_assoc]
      exact mul_le_mul_of_nonneg_left key (by positivity)
    exact le_of_mul_le_mul_right h1 hMα
  have amgm := Real.geom_mean_le_arith_mean2_weighted hα0.le h1α.le (div_pos ha hα0).le
    (div_pos hd h1α).le (by ring : α + (1 - α) = 1)
  have e : α * (a / α) + (1 - α) * (d / (1 - α)) = a + d := by field_simp
  linarith

lemma biv_pos (a b c d K α : ℝ) (ha : 0 < a) (hd : 0 < d) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hbc : b * c ≤ a * d) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (h : ∀ t s : ℝ, 0 < t → 0 < s → K * (t * s / α) ^ α ≤ a * t * s + b * t + c * s + d) :
    (1 - α) ^ (1 - α) * K ≤ a + d := by
  rcases hα0.eq_or_lt with h0 | h0
  · subst h0
    simp only [Real.rpow_zero, mul_one, sub_zero, Real.rpow_one, one_mul] at h ⊢
    set r := min 1 (a / (a + b + c)) with hr
    have hr0 : 0 < r := lt_min one_pos (by positivity)
    have hr1 : r ≤ 1 := min_le_left _ _
    have hr2 : r * (a + b + c) ≤ a := by
      have : r ≤ a / (a + b + c) := min_le_right _ _
      rwa [le_div_iff₀ (by positivity)] at this
    have := h r r hr0 hr0
    nlinarith [mul_le_mul_of_nonneg_left hr1 (mul_nonneg ha.le hr0.le)]
  rcases hα1.eq_or_lt with h1 | h1
  · subst h1
    simp only [Real.rpow_one, div_one, sub_self, Real.rpow_zero, one_mul] at h ⊢
    set r := max 1 ((b + c + d) / d) with hr
    have hr1 : 1 ≤ r := le_max_left _ _
    have hr0 : 0 < r := lt_of_lt_of_le one_pos hr1
    have hr2 : b + c + d ≤ d * r := by
      have : (b + c + d) / d ≤ r := le_max_right _ _
      rw [div_le_iff₀ hd] at this; linarith
    have := h r r hr0 hr0
    by_contra hK
    push Not at hK
    have hrr : 0 < r * r := mul_pos hr0 hr0
    nlinarith [mul_lt_mul_of_pos_right hK hrr, mul_le_mul_of_nonneg_left hr1 hd.le,
      mul_le_mul_of_nonneg_right hr2 hr0.le]
  set b' := max b (a * d / (c + 1)) with hb'
  have hb'pos : 0 < b' := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  set c' := a * d / b' with hc'
  have hc'pos : 0 < c' := by positivity
  have hcc : c ≤ c' := by
    rw [hc', le_div_iff₀ hb'pos]
    rcases le_total b (a * d / (c + 1)) with hm | hm
    · rw [hb', max_eq_right hm]
      have : a * d / (c + 1) * (c + 1) = a * d := by field_simp
      nlinarith [mul_nonneg hc (div_pos (mul_pos ha hd) (by linarith : (0:ℝ) < c + 1)).le]
    · rw [hb', max_eq_left hm]; linarith
  have hbb : b ≤ b' := le_max_left _ _
  apply biv_core a b' c' d K α ha hd hb'pos hc'pos (by rw [hc']; field_simp) h0 h1
  intro t s ht hs
  have := h t s ht hs
  nlinarith [mul_le_mul_of_nonneg_right hbb ht.le, mul_le_mul_of_nonneg_right hcc hs.le]

lemma biv (a b c d K α : ℝ) (ha : 0 ≤ a) (hd : 0 ≤ d) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hbc : b * c ≤ a * d) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (h : ∀ t s : ℝ, 0 < t → 0 < s → K * (t * s / α) ^ α ≤ a * t * s + b * t + c * s + d) :
    (1 - α) ^ (1 - α) * K ≤ a + d := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have := biv_pos (a + ε / 2) b c (d + ε / 2) K α (by linarith) (by linarith) hb hc
    (by nlinarith) hα0 hα1 (fun t s ht hs => by
      have := h t s ht hs
      nlinarith [mul_pos ht hs])
  linarith

end GBx_GUR
namespace GBx_GUR

open Finset

variable {n : ℕ}

lemma wD_nonneg (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 ≤ A i j) (D : Finset (Fin n × Fin n)) :
    ∀ i j, 0 ≤ wD A D i j := by
  intro i j; unfold wD; split_ifs <;> simp [hA]

lemma lD_nonneg (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 ≤ A i j) (D : Finset (Fin n × Fin n))
    (y : Fin n × Fin n → ℝ) (hy : ∀ e, 0 ≤ y e) : ∀ i, 0 ≤ lD A D y i := by
  intro i; unfold lD
  exact Finset.sum_nonneg fun j _ => by split_ifs <;> simp [mul_nonneg (hA i j) (hy _)]

lemma mD_nonneg (D : Finset (Fin n × Fin n)) (z : Fin n × Fin n → ℝ) (hz : ∀ e, 0 ≤ z e) :
    ∀ j, 0 ≤ mD D z j := by
  intro j; unfold mD
  exact Finset.sum_nonneg fun i _ => by split_ifs <;> simp [hz]

lemma Q_decomp (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (D : Finset (Fin n × Fin n)) (e : Fin n × Fin n) (he : e ∉ D)
    (y z : Fin n × Fin n → ℝ) (hy : ∀ e, 0 ≤ y e) (hz : ∀ e, 0 ≤ z e) :
    ∃ a b c d : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ b * c ≤ a * d ∧
      Q A (insert e D) y z = a + d ∧
      ∀ t s, Q A D (Function.update y e t) (Function.update z e s) = a * t * s + b * t + c * s + d := by
  obtain ⟨u, v⟩ := e
  set D' := insert (u, v) D with hD'
  set w2 := wD A D'
  set l2 := lD A D' y
  set m2 := mD D' z
  have hw2 := wD_nonneg A hA D'
  have hl2 := lD_nonneg A hA D' y hy
  have hm2 := mD_nonneg D' z hz
  set S' := (univ : Finset (Fin n)).erase u with hS'
  set T' := (univ : Finset (Fin n)).erase v with hT'
  set X := Z w2 l2 m2 S' T' with hX
  set Zz := ∑ l ∈ S', w2 l v * Z w2 l2 m2 (S'.erase l) T' with hZz
  set Y := ∑ k ∈ T', w2 u k * Z w2 l2 m2 S' (T'.erase k) with hY
  set W := ∑ k ∈ T', ∑ l ∈ S', w2 u k * w2 l v * Z w2 l2 m2 (S'.erase l) (T'.erase k) with hW
  have hX0 : 0 ≤ X := Z_nonneg _ _ _ hw2 hl2 hm2 _ _
  have hZz0 : 0 ≤ Zz := Finset.sum_nonneg fun l _ => mul_nonneg (hw2 _ _) (Z_nonneg _ _ _ hw2 hl2 hm2 _ _)
  have hY0 : 0 ≤ Y := Finset.sum_nonneg fun k _ => mul_nonneg (hw2 _ _) (Z_nonneg _ _ _ hw2 hl2 hm2 _ _)
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ =>
    mul_nonneg (mul_nonneg (hw2 _ _) (hw2 _ _)) (Z_nonneg _ _ _ hw2 hl2 hm2 _ _)
  have hkey : Y * Zz ≤ X * W :=
    key_of_corr w2 l2 m2 S' T' (fun k => w2 u k) (fun l => w2 l v) (fun k => hw2 u k)
      (fun l => hw2 l v) (fun l hl k hk => corr w2 l2 m2 hw2 hl2 hm2 _ S' T' l k rfl hl hk)
  have hAuv := hA u v
  refine ⟨A u v * X, A u v * (m2 v * X + Zz), l2 u * X + Y,
    l2 u * m2 v * X + l2 u * Zz + m2 v * Y + W, mul_nonneg hAuv hX0,
    mul_nonneg hAuv (add_nonneg (mul_nonneg (hm2 v) hX0) hZz0),
    add_nonneg (mul_nonneg (hl2 u) hX0) hY0,
    add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (hl2 u) (hm2 v)) hX0)
      (mul_nonneg (hl2 u) hZz0)) (mul_nonneg (hm2 v) hY0)) hW0, ?_, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hkey hAuv]
  · show Z w2 l2 m2 univ univ = _
    rw [Z_two w2 l2 m2 (Finset.mem_univ u) (Finset.mem_univ v)]
    have : w2 u v = A u v := by simp [w2, wD, D']
    rw [this]; ring
  · intro t s
    set w1 := wD A D
    set l1 := lD A D (Function.update y (u, v) t)
    set m1 := mD D (Function.update z (u, v) s)
    have hwag : ∀ i j, (i, j) ≠ (u, v) → w1 i j = w2 i j := by
      intro i j hij
      simp [w1, w2, wD, D', Finset.mem_insert, hij]
    have hlag : ∀ i, i ≠ u → l1 i = l2 i := by
      intro i hi
      simp only [l1, l2, lD]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hij : (i, j) ≠ (u, v) := fun h => hi (Prod.mk.inj h).1
      rw [Function.update_of_ne hij]
      simp [D', Finset.mem_insert, hij]
    have hmag : ∀ j, j ≠ v → m1 j = m2 j := by
      intro j hj
      simp only [m1, m2, mD]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hij : (i, j) ≠ (u, v) := fun h => hj (Prod.mk.inj h).2
      rw [Function.update_of_ne hij]
      simp [D', Finset.mem_insert, hij]
    have hZag : ∀ S T, S ⊆ S' → T ⊆ T' → Z w1 l1 m1 S T = Z w2 l2 m2 S T := by
      intro S T hS hT
      apply Z_congr
      · intro i hi; exact hlag i (Finset.ne_of_mem_erase (hS hi))
      · intro j hj; exact hmag j (Finset.ne_of_mem_erase (hT hj))
      · intro i hi j _
        exact hwag i j fun h => Finset.ne_of_mem_erase (hS hi) (Prod.mk.inj h).1
    have hl1u : l1 u = l2 u + A u v * t := by
      simp only [l1, l2, lD]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), ← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
      have : ∑ j ∈ univ.erase v, (if (u, j) ∈ D then 0 else A u j * Function.update y (u, v) t (u, j))
          = ∑ j ∈ univ.erase v, (if (u, j) ∈ D' then 0 else A u j * y (u, j)) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hij : (u, j) ≠ (u, v) := fun h => Finset.ne_of_mem_erase hj (Prod.mk.inj h).2
        rw [Function.update_of_ne hij]
        simp [D', Finset.mem_insert, hij]
      rw [this]
      simp [D', he]; ring
    have hm1v : m1 v = m2 v + s := by
      simp only [m1, m2, mD]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
      have : ∑ i ∈ univ.erase u, (if (i, v) ∈ D then 0 else Function.update z (u, v) s (i, v))
          = ∑ i ∈ univ.erase u, (if (i, v) ∈ D' then 0 else z (i, v)) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hij : (i, v) ≠ (u, v) := fun h => Finset.ne_of_mem_erase hi (Prod.mk.inj h).1
        rw [Function.update_of_ne hij]
        simp [D', Finset.mem_insert, hij]
      rw [this]
      simp [D', he]; ring
    have hw1uv : w1 u v = 0 := by simp [w1, wD, he]
    show Z w1 l1 m1 univ univ = _
    rw [Z_two w1 l1 m1 (Finset.mem_univ u) (Finset.mem_univ v)]
    have eX : Z w1 l1 m1 S' T' = X := hZag S' T' subset_rfl subset_rfl
    have eZz : ∑ l ∈ S', w1 l v * Z w1 l1 m1 (S'.erase l) T' = Zz := by
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [hwag l v fun h => Finset.ne_of_mem_erase hl (Prod.mk.inj h).1,
        hZag _ _ (Finset.erase_subset _ _) subset_rfl]
    have eY : ∑ k ∈ T', w1 u k * Z w1 l1 m1 S' (T'.erase k) = Y := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hwag u k fun h => Finset.ne_of_mem_erase hk (Prod.mk.inj h).2,
        hZag _ _ subset_rfl (Finset.erase_subset _ _)]
    have eW : ∑ k ∈ T', ∑ l ∈ S', w1 u k * w1 l v * Z w1 l1 m1 (S'.erase l) (T'.erase k) = W := by
      refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun l hl => ?_
      rw [hwag u k fun h => Finset.ne_of_mem_erase hk (Prod.mk.inj h).2,
        hwag l v fun h => Finset.ne_of_mem_erase hl (Prod.mk.inj h).1,
        hZag _ _ (Finset.erase_subset _ _) (Finset.erase_subset _ _)]
    rw [eX, eZz, eY, eW, hw1uv, hl1u, hm1v]
    ring

/-- The inductive invariant of the Anari–Oveis Gharan argument. -/
def Inv (A : Matrix (Fin n) (Fin n) ℝ) (al : Fin n × Fin n → ℝ) (D : Finset (Fin n × Fin n))
    (K : ℝ) : Prop :=
  ∀ y z : Fin n × Fin n → ℝ, (∀ e, 0 < y e) → (∀ e, 0 < z e) →
    K * ∏ e ∈ univ \ D, (y e * z e / al e) ^ (al e) ≤ Q A D y z

lemma Inv_step (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 ≤ A i j) (al : Fin n × Fin n → ℝ)
    (hal0 : ∀ e, 0 ≤ al e) (hal1 : ∀ e, al e ≤ 1) (D : Finset (Fin n × Fin n))
    (e : Fin n × Fin n) (he : e ∉ D) (K : ℝ) (hK : Inv A al D K) :
    Inv A al (insert e D) ((1 - al e) ^ (1 - al e) * K) := by
  intro y z hy hz
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hbc, hQ, hupd⟩ :=
    Q_decomp A hA D e he y z (fun e => (hy e).le) (fun e => (hz e).le)
  set R := ∏ e' ∈ univ \ insert e D, (y e' * z e' / al e') ^ (al e') with hR
  rw [hQ, mul_assoc]
  apply biv a b c d (K * R) (al e) ha hd hb hc hbc (hal0 e) (hal1 e)
  intro t s ht hs
  have hy' : ∀ e', 0 < Function.update y e t e' := by
    intro e'
    by_cases h : e' = e
    · subst h; simp [ht]
    · rw [Function.update_of_ne h]; exact hy e'
  have hz' : ∀ e', 0 < Function.update z e s e' := by
    intro e'
    by_cases h : e' = e
    · subst h; simp [hs]
    · rw [Function.update_of_ne h]; exact hz e'
  have := hK _ _ hy' hz'
  rw [hupd t s] at this
  have hsplit : univ \ D = insert e (univ \ insert e D) := by
    ext x
    by_cases hx : x = e
    · subst hx; simp [he]
    · simp [hx]
  have hnot : e ∉ univ \ insert e D := by simp
  have hprod : ∏ e' ∈ univ \ D, (Function.update y e t e' * Function.update z e s e' / al e') ^ al e'
      = (t * s / al e) ^ al e * R := by
    rw [hsplit, Finset.prod_insert hnot]
    simp only [Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun e' he' => ?_
    have : e' ≠ e := by
      intro h; subst h; simp at he'
    rw [Function.update_of_ne this, Function.update_of_ne this]
  rw [hprod] at this
  calc K * R * (t * s / al e) ^ al e = K * ((t * s / al e) ^ al e * R) := by ring
    _ ≤ _ := this

lemma Inv_init (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 ≤ A i j) (al : Fin n × Fin n → ℝ)
    (hal0 : ∀ e, 0 ≤ al e) (hrow : ∀ i, ∑ j, al (i, j) = 1) (hcol : ∀ j, ∑ i, al (i, j) = 1) :
    Inv A al ∅ (∏ e, (A e.1 e.2 / al e) ^ al e) := by
  intro y z hy hz
  have hQ : Q A ∅ y z = (∏ i, lD A ∅ y i) * ∏ j, mD ∅ z j := by
    unfold Q
    have : wD A ∅ = fun _ _ => 0 := by funext i j; simp [wD]
    rw [this, Z_w0]
  rw [hQ, Finset.sdiff_empty]
  have hrowle : ∀ i, ∏ j, (A i j * y (i, j) / al (i, j)) ^ al (i, j) ≤ lD A ∅ y i := by
    intro i
    have h := Real.geom_mean_le_arith_mean_weighted univ (fun j => al (i, j))
      (fun j => A i j * y (i, j) / al (i, j)) (fun j _ => hal0 _) (hrow i)
      (fun j _ => div_nonneg (mul_nonneg (hA i j) (hy _).le) (hal0 _))
    refine h.trans ?_
    simp only [lD, Finset.notMem_empty, if_false]
    refine Finset.sum_le_sum fun j _ => ?_
    rcases (hal0 (i, j)).eq_or_lt with h0 | h0
    · rw [← h0]; simp only [zero_mul]; exact mul_nonneg (hA i j) (hy _).le
    · rw [mul_div_cancel₀ _ h0.ne']
  have hcolle : ∀ j, ∏ i, (z (i, j) / al (i, j)) ^ al (i, j) ≤ mD ∅ z j := by
    intro j
    have h := Real.geom_mean_le_arith_mean_weighted univ (fun i => al (i, j))
      (fun i => z (i, j) / al (i, j)) (fun i _ => hal0 _) (hcol j)
      (fun i _ => div_nonneg (hz _).le (hal0 _))
    refine h.trans ?_
    simp only [mD, Finset.notMem_empty, if_false]
    refine Finset.sum_le_sum fun i _ => ?_
    rcases (hal0 (i, j)).eq_or_lt with h0 | h0
    · rw [← h0]; simp only [zero_mul]; exact (hz _).le
    · rw [mul_div_cancel₀ _ h0.ne']
  have hfac : ∀ e : Fin n × Fin n, (A e.1 e.2 / al e) ^ al e * (y e * z e / al e) ^ al e =
      (A e.1 e.2 * y e / al e) ^ al e * (z e / al e) ^ al e := by
    intro e
    have h1 : 0 ≤ A e.1 e.2 / al e := div_nonneg (hA _ _) (hal0 _)
    have h2 : 0 ≤ y e * z e / al e := div_nonneg (mul_nonneg (hy e).le (hz e).le) (hal0 _)
    have h3 : 0 ≤ A e.1 e.2 * y e / al e := div_nonneg (mul_nonneg (hA _ _) (hy e).le) (hal0 _)
    have h4 : 0 ≤ z e / al e := div_nonneg (hz e).le (hal0 _)
    rw [← Real.mul_rpow h1 h2, ← Real.mul_rpow h3 h4]
    congr 1; ring
  have heq : (∏ e, (A e.1 e.2 / al e) ^ al e) * ∏ e, (y e * z e / al e) ^ al e
      = (∏ i, ∏ j, (A i j * y (i, j) / al (i, j)) ^ al (i, j)) *
        ∏ j, ∏ i, (z (i, j) / al (i, j)) ^ al (i, j) := by
    rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl (fun e _ => hfac e),
      Finset.prod_mul_distrib, Fintype.prod_prod_type, Fintype.prod_prod_type]
    congr 1
    exact Finset.prod_comm
  rw [heq]
  apply mul_le_mul (Finset.prod_le_prod (fun i _ => Finset.prod_nonneg fun j _ =>
      Real.rpow_nonneg (div_nonneg (mul_nonneg (hA i j) (hy _).le) (hal0 _)) _) (fun i _ => hrowle i))
    (Finset.prod_le_prod (fun j _ => Finset.prod_nonneg fun i _ =>
      Real.rpow_nonneg (div_nonneg (hz _).le (hal0 _)) _) (fun j _ => hcolle j))
    (Finset.prod_nonneg fun j _ => Finset.prod_nonneg fun i _ =>
      Real.rpow_nonneg (div_nonneg (hz _).le (hal0 _)) _)
    (Finset.prod_nonneg fun i _ => lD_nonneg A hA ∅ y (fun e => (hy e).le) i)

lemma Inv_all (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 ≤ A i j) (al : Fin n × Fin n → ℝ)
    (hal0 : ∀ e, 0 ≤ al e) (hal1 : ∀ e, al e ≤ 1) (hrow : ∀ i, ∑ j, al (i, j) = 1)
    (hcol : ∀ j, ∑ i, al (i, j) = 1) (D : Finset (Fin n × Fin n)) :
    Inv A al D ((∏ e ∈ D, (1 - al e) ^ (1 - al e)) * ∏ e, (A e.1 e.2 / al e) ^ al e) := by
  induction D using Finset.induction_on with
  | empty => rw [Finset.prod_empty, one_mul]; exact Inv_init A hA al hal0 hrow hcol
  | insert e D he ih =>
    rw [Finset.prod_insert he, mul_assoc]
    exact Inv_step A hA al hal0 hal1 D e he _ ih

lemma Q_univ (A : Matrix (Fin n) (Fin n) ℝ) : Q A univ (fun _ => 1) (fun _ => 1) = A.permanent := by
  unfold Q
  have h1 : wD A univ = A := by funext i j; simp [wD]
  have h2 : lD A univ (fun _ => 1) = 0 := by funext i; simp [lD]
  have h3 : mD (univ : Finset (Fin n × Fin n)) (fun _ => (1 : ℝ)) = 0 := by funext j; simp [mD]
  rw [h1, h2, h3, Z0_eq A _ univ univ rfl rfl, per_eq_G]

theorem per_ge (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 ≤ A i j) (al : Fin n × Fin n → ℝ)
    (hal0 : ∀ e, 0 ≤ al e) (hrow : ∀ i, ∑ j, al (i, j) = 1) (hcol : ∀ j, ∑ i, al (i, j) = 1) :
    (∏ e, (1 - al e) ^ (1 - al e)) * ∏ e, (A e.1 e.2 / al e) ^ al e ≤ A.permanent := by
  have hal1 : ∀ e, al e ≤ 1 := by
    intro e
    rw [← hrow e.1]
    exact Finset.single_le_sum (f := fun j => al (e.1, j)) (fun j _ => hal0 _) (Finset.mem_univ e.2)
  have := Inv_all A hA al hal0 hal1 hrow hcol univ (fun _ => 1) (fun _ => 1)
    (fun _ => one_pos) (fun _ => one_pos)
  rw [Finset.sdiff_self, Finset.prod_empty, mul_one, Q_univ] at this
  exact this

end GBx_GUR
namespace GBx_GUR

open Finset GirthBethe.Sharp

variable {n : ℕ}

lemma sum_edge {E : Finset (Fin n × Fin n)} [Fintype (Edge E)] (g : Fin n × Fin n → ℝ) (hg : ∀ e, e ∉ E → g e = 0) :
    ∑ e : Edge E, g e.1 = ∑ e, g e := by
  rw [← Finset.sum_subtype E (fun x => Iff.rfl) g]
  exact Finset.sum_subset (Finset.subset_univ _) (fun e _ he => hg e he)

lemma prod_edge {E : Finset (Fin n × Fin n)} [Fintype (Edge E)] (g : Fin n × Fin n → ℝ) (hg : ∀ e, e ∉ E → g e = 1) :
    ∏ e : Edge E, g e.1 = ∏ e, g e := by
  rw [← Finset.prod_subtype E (fun x => Iff.rfl) g]
  exact Finset.prod_subset (Finset.subset_univ _) (fun e _ he => hg e he)

theorem bethe_obj_le (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (p : Edge (supportEdges A) → ℝ) (hp : p ∈ fracPM (supportEdges A)) :
    betheObjective A p ≤ A.permanent := by
  classical
  set al : Fin n × Fin n → ℝ := fun e => if h : e ∈ supportEdges A then p ⟨e, h⟩ else 0 with hal
  have hal_off : ∀ e, e ∉ supportEdges A → al e = 0 := fun e he => by simp [hal, he]
  have hal_on : ∀ e : Edge (supportEdges A), al e.1 = p e := fun e => by simp [hal, e.2]
  have hal0 : ∀ e, 0 ≤ al e := by
    intro e
    by_cases he : e ∈ supportEdges A
    · rw [hal_on ⟨e, he⟩]; exact hp.1 _
    · rw [hal_off e he]
  have hrow : ∀ i, ∑ j, al (i, j) = 1 := by
    intro i
    have h := hp.2 (Sum.inl i)
    rw [← Finset.sum_subtype ((univ : Finset (Edge (supportEdges A))).filter (fun e => e.1.1 = i))
      (p := fun e : Edge (supportEdges A) => Inc (Sum.inl i) e.1) (fun x => by simp [Inc])
      (fun e => p e), Finset.sum_filter] at h
    rw [← h]
    have : ∑ e : Edge (supportEdges A), (if e.1.1 = i then p e else 0) =
        ∑ e : Edge (supportEdges A), (fun x : Fin n × Fin n => if x.1 = i then al x else 0) e.1 :=
      Finset.sum_congr rfl fun e _ => by dsimp only; rw [hal_on]
    rw [this]
    refine Eq.trans ?_ (sum_edge (E := supportEdges A) (fun x : Fin n × Fin n => if x.1 = i then al x else 0)
      (fun e he => by simp [hal_off e he])).symm
    rw [Fintype.sum_prod_type]
    have hh : ∀ x : Fin n, ∑ x1 : Fin n, (if x = i then al (x, x1) else 0) =
        if x = i then ∑ x1, al (x, x1) else 0 := fun x => by split_ifs <;> simp
    simp only [hh, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hcol : ∀ j, ∑ i, al (i, j) = 1 := by
    intro j
    have h := hp.2 (Sum.inr j)
    rw [← Finset.sum_subtype ((univ : Finset (Edge (supportEdges A))).filter (fun e => e.1.2 = j))
      (p := fun e : Edge (supportEdges A) => Inc (Sum.inr j) e.1) (fun x => by simp [Inc])
      (fun e => p e), Finset.sum_filter] at h
    rw [← h]
    have : ∑ e : Edge (supportEdges A), (if e.1.2 = j then p e else 0) =
        ∑ e : Edge (supportEdges A), (fun x : Fin n × Fin n => if x.2 = j then al x else 0) e.1 :=
      Finset.sum_congr rfl fun e _ => by dsimp only; rw [hal_on]
    rw [this]
    refine Eq.trans ?_ (sum_edge (E := supportEdges A) (fun x : Fin n × Fin n => if x.2 = j then al x else 0)
      (fun e he => by simp [hal_off e he])).symm
    rw [Fintype.sum_prod_type_right]
    have hh : ∀ x : Fin n, ∑ x1 : Fin n, (if x = j then al (x1, x) else 0) =
        if x = j then ∑ x1, al (x1, x) else 0 := fun x => by split_ifs <;> simp
    simp only [hh, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hobj : betheObjective A p = (∏ e, (1 - al e) ^ (1 - al e)) * ∏ e, (A e.1 e.2 / al e) ^ al e := by
    unfold betheObjective
    have : ∏ e : Edge (supportEdges A), (A e.1.1 e.1.2 / p e) ^ (p e) * (1 - p e) ^ (1 - p e) =
        ∏ e : Edge (supportEdges A), (fun x : Fin n × Fin n => (A x.1 x.2 / al x) ^ (al x) * (1 - al x) ^ (1 - al x)) e.1 :=
      Finset.prod_congr rfl fun e _ => by dsimp only; rw [hal_on]
    rw [this]
    refine (prod_edge (E := supportEdges A)
      (fun x : Fin n × Fin n => (A x.1 x.2 / al x) ^ (al x) * (1 - al x) ^ (1 - al x))
      (fun e he => by simp [hal_off e he])).trans ?_
    rw [Finset.prod_mul_distrib, mul_comm]
  rw [hobj]
  exact per_ge A hA al hal0 hrow hcol

end GBx_GUR

open GirthBethe.Sharp in
theorem solution (n : ℕ) (_hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 ≤ A i j) :
    bethe A ≤ A.permanent := by
  classical
  unfold bethe
  split_ifs with hne
  · apply csSup_le (hne.image _)
    rintro x ⟨p, hp, rfl⟩
    exact GBx_GUR.bethe_obj_le A hA p hp
  · unfold Matrix.permanent
    exact Finset.sum_nonneg fun σ _ => Finset.prod_nonneg fun i _ => hA _ _
