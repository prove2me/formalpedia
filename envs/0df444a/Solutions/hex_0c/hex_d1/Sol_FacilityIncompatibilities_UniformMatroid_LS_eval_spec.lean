-- Prove2me | solution 1 for FacilityIncompatibilities.UniformMatroid.LS.eval_spec
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T00:00:37.114747+00:00
-- url     : https://prove2.me/submissions/a0ffde59-5666-4827-8f84-f7d1c57e6ebe

import Definitions.hex_14.hex_3e.Def_FacilityIncompatibilities_UniformMatroid_LSAlgo
import Theorems.hex_3b.hex_ed.Thm_FacilityIncompatibilities_UniformMatroid_LS_matroid_exchange_seq
import Theorems.hex_b3.hex_c8.Thm_FacilityIncompatibilities_UniformMatroid_LS_matroid_local_max
import Theorems.hex_36.hex_4e.Thm_FacilityIncompatibilities_UniformMatroid_LS_bf_spec
set_option autoImplicit false
namespace FacilityIncompatibilities.UniformMatroid.LS
namespace EvalPf
open Classical
theorem getD_map_range {β : Type*} (L : ℕ) (g : ℕ → β) (d : β) (t : ℕ) (ht : t < L) :
    ((List.range L).map g).getD t d = g t := by
  simp [ht]
theorem flatMap_range_eq {β : Type*} (n k : ℕ) (f : ℕ → ℕ → β) :
    ((List.range n).flatMap fun a => (List.range k).map (f a)) =
      (List.range (n * k)).map (fun t => f (t / k) (t % k)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih, Nat.succ_mul, List.range_add, List.map_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map]
    congr 1
    apply List.map_congr_left
    intro t ht
    rw [List.mem_range] at ht
    have hk : 0 < k := by omega
    simp only [Function.comp]
    rw [Nat.add_comm (n * k) t, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt ht, zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]
theorem flatMap_range_getD {β : Type*} (n k : ℕ) (f : ℕ → ℕ → β) (d : β) (a b : ℕ)
    (ha : a < n) (hb : b < k) :
    ((List.range n).flatMap fun a => (List.range k).map (f a)).getD (a * k + b) d = f a b := by
  rw [flatMap_range_eq]
  have hk : 0 < k := by omega
  have hlt : a * k + b < n * k := by nlinarith
  rw [getD_map_range _ _ _ _ hlt]
  rw [Nat.add_comm (a * k) b, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hb, zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
theorem flatMap_range_length {β : Type*} (n k : ℕ) (f : ℕ → ℕ → β) :
    ((List.range n).flatMap fun a => (List.range k).map (f a)).length = n * k := by
  rw [flatMap_range_eq]; simp
theorem augQueries_length (n m u : ℕ) (X : List Bool) (sig : List ℕ) :
    (augQueries n m u X sig).length = n * n + n * m + 1 := by
  unfold augQueries
  simp only [List.length_append, flatMap_range_length, List.length_singleton]
theorem augQueries_ex (n m u : ℕ) (X : List Bool) (sig : List ℕ) (a b : ℕ) (ha : a < n) (hb : b < n) :
    (augQueries n m u X sig).getD (a * n + b) [] =
      if b < u ∧ sat m sig b < m then fvec n m u sig (sat m sig b) b a else [] := by
  unfold augQueries
  have hlt : a * n + b < n * n := by nlinarith
  rw [List.append_assoc, List.getD_append _ _ _ _ (by rw [flatMap_range_length]; exact hlt)]
  exact flatMap_range_getD n n _ [] a b ha hb
theorem augQueries_fr (n m u : ℕ) (X : List Bool) (sig : List ℕ) (a i : ℕ) (ha : a < n) (hi : i < m) :
    (augQueries n m u X sig).getD (n * n + a * m + i) [] =
      if X.getD i false = true then fvec n m u sig i n a else [] := by
  unfold augQueries
  have hlt : a * m + i < n * m := by nlinarith
  rw [List.append_assoc, List.getD_append_right _ _ _ _ (by rw [flatMap_range_length]; omega)]
  rw [flatMap_range_length]
  rw [show n * n + a * m + i - n * n = a * m + i by omega]
  rw [List.getD_append _ _ _ _ (by rw [flatMap_range_length]; exact hlt)]
  exact flatMap_range_getD n m _ [] a i ha hi
theorem fvec_length (n m u : ℕ) (sig : List ℕ) (i b a : ℕ) : (fvec n m u sig i b a).length = n := by
  simp [fvec]
theorem fvec_getD (n m u : ℕ) (sig : List ℕ) (i b a j : ℕ) (hj : j < n) :
    (fvec n m u sig i b a).getD j false =
      ((decide (j < u) && decide (sat m sig j = i) && decide (j ≠ b)) || decide (j = a)) := by
  unfold fvec; rw [getD_map_range _ _ _ _ hj]
theorem getD_map_of_lt {α β : Type*} (l : List α) (f : α → β) (t : ℕ) (d : β) (d' : α)
    (ht : t < l.length) : (l.map f).getD t d = f (l.getD t d') := by
  simp [List.getD_eq_getElem?_getD, ht]
def fib (pr : Par) (sig : List ℕ) (u i : ℕ) : Finset (Fin pr.n) :=
  Finset.univ.filter (fun j => j.val < u ∧ sat pr.m sig j = i)
theorem mem_fib (pr : Par) (sig : List ℕ) (u i : ℕ) (j : Fin pr.n) :
    j ∈ fib pr sig u i ↔ j.val < u ∧ sat pr.m sig j = i := by
  simp [fib]
noncomputable def Mf (pr : Par) (M : Matroid (Fin pr.n)) (i : ℕ) : Matroid (Fin pr.n) :=
  if i < pr.m then M else Matroid.freeOn Set.univ
theorem Mf_E (pr : Par) (M : Matroid (Fin pr.n)) (hM : M.E = Set.univ) (i : ℕ) :
    (Mf pr M i).E = Set.univ := by
  unfold Mf; split_ifs <;> simp [hM]
theorem Mf_free (pr : Par) (M : Matroid (Fin pr.n)) (i : ℕ) (hi : ¬ i < pr.m)
    (T : Set (Fin pr.n)) : (Mf pr M i).Indep T := by
  unfold Mf; rw [if_neg hi]; simp
def Vd (pr : Par) (X : List Bool) (i : ℕ) : Prop := (i < pr.m ∧ X.getD i false = true) ∨ i = pr.m
noncomputable def ansU (pr : Par) (M : Matroid (Fin pr.n)) (X : List Bool) (u : ℕ) (sig : List ℕ) :
    List Bool :=
  (augQueries pr.n pr.m u X sig).map (indepOracle M)
theorem indepOracle_fvec (pr : Par) (M : Matroid (Fin pr.n)) (u : ℕ) (sig : List ℕ) (i b a : ℕ) :
    indepOracle M (fvec pr.n pr.m u sig i b a) =
      decide (M.Indep {j : Fin pr.n | (j.val < u ∧ sat pr.m sig j = i ∧ j.val ≠ b) ∨ j.val = a}) := by
  unfold indepOracle
  simp only [fvec_length, true_and]
  have hs : {j : Fin pr.n | (fvec pr.n pr.m u sig i b a).getD j.val false = true} =
      {j : Fin pr.n | (j.val < u ∧ sat pr.m sig j = i ∧ j.val ≠ b) ∨ j.val = a} := by
    ext j
    simp only [Set.mem_setOf_eq]
    rw [fvec_getD _ _ _ _ _ _ _ _ j.isLt]
    simp [and_assoc]
  rw [hs]
theorem ansU_ex (pr : Par) (M : Matroid (Fin pr.n)) (X : List Bool) (u : ℕ) (sig : List ℕ)
    (a b : Fin pr.n) (hbu : b.val < u) (hsb : sat pr.m sig b < pr.m) :
    (ansU pr M X u sig).getD (a.val * pr.n + b.val) false =
      decide (M.Indep (↑(insert a ((fib pr sig u (sat pr.m sig b)).erase b)) : Set (Fin pr.n))) := by
  classical
  unfold ansU
  have hlt : a.val * pr.n + b.val < (augQueries pr.n pr.m u X sig).length := by
    rw [augQueries_length]; have := a.isLt; have := b.isLt; nlinarith
  rw [getD_map_of_lt _ _ _ _ [] hlt, augQueries_ex _ _ _ _ _ _ _ a.isLt b.isLt, if_pos ⟨hbu, hsb⟩,
    indepOracle_fvec]
  have hs : {j : Fin pr.n | (j.val < u ∧ sat pr.m sig j = sat pr.m sig b ∧ j.val ≠ b) ∨ j.val = a} =
      (↑(insert a ((fib pr sig u (sat pr.m sig b)).erase b)) : Set (Fin pr.n)) := by
    ext j
    simp only [Set.mem_setOf_eq, Finset.coe_insert, Finset.coe_erase, Set.mem_insert_iff,
      Set.mem_diff, Finset.mem_coe, mem_fib, Set.mem_singleton_iff, Fin.ext_iff]
    tauto
  rw [hs]
theorem ansU_fr (pr : Par) (M : Matroid (Fin pr.n)) (X : List Bool) (u : ℕ) (sig : List ℕ)
    (a : Fin pr.n) (i : ℕ) (hi : i < pr.m) :
    (ansU pr M X u sig).getD (pr.n * pr.n + a.val * pr.m + i) false =
      (X.getD i false && decide (M.Indep (↑(insert a (fib pr sig u i)) : Set (Fin pr.n)))) := by
  classical
  unfold ansU
  have hlt : pr.n * pr.n + a.val * pr.m + i < (augQueries pr.n pr.m u X sig).length := by
    rw [augQueries_length]; have := a.isLt; nlinarith
  rw [getD_map_of_lt _ _ _ _ [] hlt, augQueries_fr _ _ _ _ _ _ _ a.isLt hi]
  by_cases hX : X.getD i false = true
  · rw [if_pos hX, indepOracle_fvec, hX, Bool.true_and]
    have hs : {j : Fin pr.n | (j.val < u ∧ sat pr.m sig j = i ∧ j.val ≠ pr.n) ∨ j.val = a} =
        (↑(insert a (fib pr sig u i)) : Set (Fin pr.n)) := by
      ext j
      simp only [Set.mem_setOf_eq, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, mem_fib,
        Fin.ext_iff]
      have := j.isLt
      constructor
      · rintro (⟨h1, h2, _⟩ | h)
        · exact Or.inr ⟨h1, h2⟩
        · exact Or.inl h
      · rintro (h | ⟨h1, h2⟩)
        · exact Or.inr h
        · exact Or.inl ⟨h1, h2, by omega⟩
    rw [hs]
  · simp only [Bool.not_eq_true] at hX
    rw [if_neg (by rw [hX]; exact Bool.false_ne_true), hX, Bool.false_and]
    unfold indepOracle
    have hn : 0 < pr.n := lt_of_le_of_lt (Nat.zero_le _) a.isLt
    simp only [List.length_nil]
    rw [List.getD_eq_getElem?_getD] at hX
    simp [hX]; omega
theorem exch_iff (pr : Par) (M : Matroid (Fin pr.n)) (X : List Bool) (u : ℕ) (sig : List ℕ)
    (a b : Fin pr.n) (hvb : b.val < u → Vd pr X (sat pr.m sig b)) :
    exch pr u sig (ansU pr M X u sig) a b = true ↔
      a.val ≤ u ∧ b.val < u ∧ sat pr.m sig a ≠ sat pr.m sig b ∧
        (Mf pr M (sat pr.m sig b)).Indep
          (↑(insert a ((fib pr sig u (sat pr.m sig b)).erase b)) : Set (Fin pr.n)) := by
  classical
  unfold exch
  by_cases hbu : b.val < u
  · by_cases hsb : sat pr.m sig b < pr.m
    · rw [if_pos hsb, ansU_ex pr M X u sig a b hbu hsb]
      unfold Mf; rw [if_pos hsb]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨⟨⟨h1, h2⟩, _⟩, h4⟩, h5⟩; exact ⟨h1, h2, h4, h5⟩
      · rintro ⟨h1, h2, h4, h5⟩
        exact ⟨⟨⟨⟨h1, h2⟩, fun h => h4 (by rw [h])⟩, h4⟩, h5⟩
    · have hm : sat pr.m sig b = pr.m := by
        rcases hvb hbu with h | h
        · exact absurd h.1 hsb
        · exact h
      rw [if_neg hsb]
      simp only [Bool.and_eq_true, decide_eq_true_eq, hm]
      constructor
      · rintro ⟨⟨⟨⟨h1, h2⟩, _⟩, h4⟩, _⟩; exact ⟨h1, h2, h4, Mf_free pr M _ (by omega) _⟩
      · rintro ⟨h1, h2, h4, _⟩
        exact ⟨⟨⟨⟨h1, h2⟩, fun h => h4 (by rw [h]; exact hm)⟩, h4⟩, trivial⟩
  · simp [hbu]
theorem free_iff (pr : Par) (M : Matroid (Fin pr.n)) (X : List Bool) (u : ℕ) (sig : List ℕ)
    (a : Fin pr.n) (i : ℕ) (hi : i ≤ pr.m) :
    free pr u X sig (ansU pr M X u sig) a i = true ↔
      a.val ≤ u ∧ sat pr.m sig a ≠ i ∧ Vd pr X i ∧
        (Mf pr M i).Indep (↑(insert a (fib pr sig u i)) : Set (Fin pr.n)) := by
  classical
  unfold free Vd
  by_cases him : i < pr.m
  · rw [if_pos him, ansU_fr pr M X u sig a i him]
    unfold Mf; rw [if_pos him]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, _, h4⟩; exact ⟨h1, h2, Or.inl ⟨him, h3⟩, h4⟩
    · rintro ⟨h1, h2, h3 | h3, h4⟩
      · exact ⟨⟨h1, h2⟩, h3.2, h3.2, h4⟩
      · omega
  · have : i = pr.m := by omega
    rw [if_neg him]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, Or.inr h3, Mf_free pr M _ him _⟩
    · rintro ⟨h1, h2, _, _⟩; exact ⟨⟨h1, h2⟩, this⟩
def wt (pr : Par) (p : List ℕ) (i j : ℕ) : ℤ := (p.getD j 0 : ℤ) - (dget pr j i : ℤ)
structure Inv (pr : Par) (M : Matroid (Fin pr.n)) (X : List Bool) (u : ℕ) (sig p : List ℕ) :
    Prop where
  hu : u ≤ pr.n
  lsig : sig.length = pr.n
  lp : p.length = pr.n
  unas : ∀ j, j < pr.n → u ≤ j → sat pr.m sig j = pr.m + 1 ∧ p.getD j 0 = 0
  asg : ∀ j, j < u → Vd pr X (sat pr.m sig j)
  ind : ∀ i, Vd pr X i → (Mf pr M i).Indep (↑(fib pr sig u i) : Set (Fin pr.n))
  max : ∀ i, Vd pr X i → ∀ T : Finset (Fin pr.n), (∀ j ∈ T, j.val < u) →
    (Mf pr M i).Indep (↑T : Set (Fin pr.n)) →
      ∑ j ∈ T, wt pr p i j ≤ ∑ j ∈ fib pr sig u i, wt pr p i j
section Inv
variable {pr : Par} {M : Matroid (Fin pr.n)} {X : List Bool} {u : ℕ} {sig p : List ℕ}
theorem Vd_le {i : ℕ} (h : Vd pr X i) : i ≤ pr.m := by
  rcases h with h | h <;> omega
theorem Inv.fib_nonneg (H : Inv pr M X u sig p) {i : ℕ} (hi : Vd pr X i) (b : Fin pr.n)
    (hb : b ∈ fib pr sig u i) : 0 ≤ wt pr p i b := by
  have hT := H.max i hi ((fib pr sig u i).erase b)
    (fun j hj => ((mem_fib _ _ _ _ _).1 (Finset.mem_of_mem_erase hj)).1)
    ((H.ind i hi).subset (by simp))
  rw [← Finset.add_sum_erase _ _ hb] at hT
  linarith
theorem Inv.wt_u (H : Inv pr M X u sig p) (hu : u < pr.n) (i : ℕ) : wt pr p i u ≤ 0 := by
  unfold wt; rw [(H.unas u hu le_rfl).2]; simp
theorem Inv.sat_u (H : Inv pr M X u sig p) (hu : u < pr.n) : sat pr.m sig u = pr.m + 1 :=
  (H.unas u hu le_rfl).1
theorem rcEx_cast (pr : Par) (sig p : List ℕ) (a b : ℕ)
    (h : wt pr p (sat pr.m sig b) a ≤ wt pr p (sat pr.m sig b) b) :
    (rcEx pr sig p a b : ℤ) = wt pr p (sat pr.m sig b) b - wt pr p (sat pr.m sig b) a := by
  unfold rcEx; unfold wt at h ⊢
  rw [Nat.cast_sub (by omega)]; push_cast; ring
theorem rcFr_cast (pr : Par) (p : List ℕ) (a i : ℕ) (h : wt pr p i a ≤ 0) :
    (rcFr pr p a i : ℤ) = - wt pr p i a := by
  unfold rcFr; unfold wt at h ⊢
  rw [Nat.cast_sub (by omega)]; ring
theorem Inv.exch_wt (H : Inv pr M X u sig p) (hu : u < pr.n) (a b : Fin pr.n)
    (hab : exch pr u sig (ansU pr M X u sig) a b = true) :
    wt pr p (sat pr.m sig b) a ≤ wt pr p (sat pr.m sig b) b := by
  rw [exch_iff pr M X u sig a b (fun h => H.asg b h)] at hab
  obtain ⟨hau, hbu, hne, hind⟩ := hab
  have hvb := H.asg b hbu
  have hbF : b ∈ fib pr sig u (sat pr.m sig b) := (mem_fib _ _ _ _ _).2 ⟨hbu, rfl⟩
  rcases Nat.lt_or_ge a.val u with hau' | hau'
  · have haF : a ∉ (fib pr sig u (sat pr.m sig b)).erase b := by
      intro h; exact hne ((mem_fib _ _ _ _ _).1 (Finset.mem_of_mem_erase h)).2
    have hT := H.max _ hvb (insert a ((fib pr sig u (sat pr.m sig b)).erase b))
      (by
        intro j hj
        rcases Finset.mem_insert.1 hj with h | h
        · rw [h]; exact hau'
        · exact ((mem_fib _ _ _ _ _).1 (Finset.mem_of_mem_erase h)).1) hind
    rw [Finset.sum_insert haF, ← Finset.add_sum_erase _ _ hbF] at hT
    linarith
  · have : a.val = u := by omega
    have h1 := H.wt_u hu (sat pr.m sig b)
    have h2 := H.fib_nonneg hvb b hbF
    rw [this]; linarith
theorem Inv.free_wt (H : Inv pr M X u sig p) (hu : u < pr.n) (a : Fin pr.n) (i : ℕ) (hi : i ≤ pr.m)
    (hai : free pr u X sig (ansU pr M X u sig) a i = true) : wt pr p i a ≤ 0 := by
  rw [free_iff pr M X u sig a i hi] at hai
  obtain ⟨hau, hne, hvi, hind⟩ := hai
  rcases Nat.lt_or_ge a.val u with hau' | hau'
  · have haF : a ∉ fib pr sig u i := by
      intro h; exact hne ((mem_fib _ _ _ _ _).1 h).2
    have hT := H.max _ hvi (insert a (fib pr sig u i))
      (by
        intro j hj
        rcases Finset.mem_insert.1 hj with h | h
        · rw [h]; exact hau'
        · exact ((mem_fib _ _ _ _ _).1 h).1) hind
    rw [Finset.sum_insert haF] at hT
    linarith
  · have : a.val = u := by omega
    rw [this]; exact H.wt_u hu i
end Inv
theorem mod_succ_le (K x y : ℕ) (hK : 0 < K) : (x + K * y + 1) % K ≤ x % K + 1 := by
  rw [show x + K * y + 1 = (x + 1) + K * y by ring, Nat.add_mul_mod_self_left]
  rw [Nat.add_mod]
  have h1 : 1 % K ≤ 1 := Nat.mod_le _ _
  calc (x % K + 1 % K) % K ≤ x % K + 1 % K := Nat.mod_le _ _
    _ ≤ x % K + 1 := by omega
theorem div_le_of_le (K A B c : ℕ) (hA : A ≤ B + K * c + 1) (hB : B % K + 1 < K) :
    A / K ≤ B / K + c := by
  have hK : 0 < K := by omega
  have hBd := Nat.div_add_mod B K
  apply Nat.lt_succ_iff.1
  rw [Nat.div_lt_iff_lt_mul hK]
  nlinarith
theorem tight_div (K A B c : ℕ) (hA : A = B + K * c + 1) (hB : B % K + 1 < K) :
    A / K = B / K + c ∧ A % K = B % K + 1 := by
  have hK : 0 < K := by omega
  have hBd := Nat.div_add_mod B K
  have e : A = (B % K + 1) + K * (B / K + c) := by rw [hA]; nlinarith
  constructor
  · rw [e, Nat.add_mul_div_left _ _ hK, Nat.div_eq_of_lt hB, zero_add]
  · rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hB]
noncomputable def rr (pr : Par) (M : Matroid (Fin pr.n)) (X : List Bool) (u : ℕ) (sig p : List ℕ) :
    List ℕ × ℕ := bf pr u X sig p (ansU pr M X u sig)
noncomputable def np (pr : Par) (M : Matroid (Fin pr.n)) (X : List Bool) (u : ℕ) (sig p : List ℕ) :
    List ℕ := newPrices pr u X sig p (ansU pr M X u sig)
section BF
variable {pr : Par} {M : Matroid (Fin pr.n)} {X : List Bool} {u : ℕ} {sig p : List ℕ}
theorem bfF (H : Inv pr M X u sig p) (hu : u < pr.n) :
    (rr pr M X u sig p).1.length = pr.n ∧
    (∀ b < pr.n, (rr pr M X u sig p).1.getD b 0 ≤ infD pr p) ∧ (rr pr M X u sig p).2 < infD pr p ∧
    (rr pr M X u sig p).1.getD u 0 = 0 ∧
    (∀ a < pr.n, ∀ b < pr.n, exch pr u sig (ansU pr M X u sig) a b = true →
      (rr pr M X u sig p).1.getD b 0 ≤ (rr pr M X u sig p).1.getD a 0 + wEx pr sig p a b) ∧
    (∀ a < pr.n, ∀ i ≤ pr.m, free pr u X sig (ansU pr M X u sig) a i = true →
      (rr pr M X u sig p).2 ≤ (rr pr M X u sig p).1.getD a 0 + wFr pr p a i) ∧
    (∀ b < pr.n, (rr pr M X u sig p).1.getD b 0 < infD pr p → b ≠ u →
      ∃ a < pr.n, exch pr u sig (ansU pr M X u sig) a b = true ∧
        (rr pr M X u sig p).1.getD a 0 + wEx pr sig p a b = (rr pr M X u sig p).1.getD b 0) ∧
    (∃ a < pr.n, ∃ i ≤ pr.m, free pr u X sig (ansU pr M X u sig) a i = true ∧
      (rr pr M X u sig p).1.getD a 0 + wFr pr p a i = (rr pr M X u sig p).2) :=
  bf_spec pr u X sig p (ansU pr M X u sig) hu (H.sat_u hu)
theorem K2_pos (pr : Par) : 0 < K2 pr := by unfold K2; omega
theorem e_count (H : Inv pr M X u sig p) (hu : u < pr.n) : ∀ v : ℕ, ∀ j < pr.n,
    (rr pr M X u sig p).1.getD j 0 = v → v < infD pr p →
      v % K2 pr ≤ ((Finset.univ : Finset (Fin pr.n)).filter
        (fun b : Fin pr.n => (rr pr M X u sig p).1.getD b.val 0 < v)).card := by
  obtain ⟨_, _, _, h0, _, _, hreal, _⟩ := bfF H hu
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro j hj hjv hvi
    by_cases hju : j = u
    · subst hju; rw [h0] at hjv; subst hjv; simp
    obtain ⟨a, ha, _, htight⟩ := hreal j hj (by rw [hjv]; exact hvi) hju
    unfold wEx at htight
    have hlt : (rr pr M X u sig p).1.getD a 0 < v := by omega
    have iha := ih _ hlt a ha rfl (by omega)
    have hm := mod_succ_le (K2 pr) ((rr pr M X u sig p).1.getD a 0) (rcEx pr sig p a j) (K2_pos pr)
    have ht2 : (rr pr M X u sig p).1.getD a 0 + K2 pr * rcEx pr sig p a j + 1 = v := by omega
    rw [ht2] at hm
    have hsub : ((Finset.univ : Finset (Fin pr.n)).filter
        (fun b : Fin pr.n => (rr pr M X u sig p).1.getD b.val 0 < (rr pr M X u sig p).1.getD a 0)) ⊂
        ((Finset.univ : Finset (Fin pr.n)).filter (fun b : Fin pr.n => (rr pr M X u sig p).1.getD b.val 0 < v)) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨⟨a, ha⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hlt
        · simp
      · intro b hb; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢; omega
    have := Finset.card_lt_card hsub
    omega
theorem e_lt (H : Inv pr M X u sig p) (hu : u < pr.n) (j : ℕ) (hj : j < pr.n)
    (hr : (rr pr M X u sig p).1.getD j 0 < infD pr p) :
    (rr pr M X u sig p).1.getD j 0 % K2 pr < pr.n := by
  have h := e_count H hu _ j hj rfl hr
  have hc : ((Finset.univ : Finset (Fin pr.n)).filter
      (fun b : Fin pr.n => (rr pr M X u sig p).1.getD b.val 0 < (rr pr M X u sig p).1.getD j 0)).card < pr.n := by
    have : ((Finset.univ : Finset (Fin pr.n)).filter
      (fun b : Fin pr.n => (rr pr M X u sig p).1.getD b.val 0 < (rr pr M X u sig p).1.getD j 0)) ⊆
        (Finset.univ : Finset (Fin pr.n)).erase ⟨j, hj⟩ := by
      intro b hb; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      intro h; rw [h] at hb; exact lt_irrefl _ hb
    have := Finset.card_le_card this
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
    omega
  omega
theorem e_bound (H : Inv pr M X u sig p) (hu : u < pr.n) (j : ℕ) (hj : j < pr.n)
    (hr : (rr pr M X u sig p).1.getD j 0 < infD pr p) :
    (rr pr M X u sig p).1.getD j 0 % K2 pr + 1 < K2 pr := by
  have h := e_count H hu _ j hj rfl hr
  have hc : ((Finset.univ : Finset (Fin pr.n)).filter
      (fun b : Fin pr.n => (rr pr M X u sig p).1.getD b.val 0 < (rr pr M X u sig p).1.getD j 0)).card < pr.n := by
    have : ((Finset.univ : Finset (Fin pr.n)).filter
      (fun b : Fin pr.n => (rr pr M X u sig p).1.getD b.val 0 < (rr pr M X u sig p).1.getD j 0)) ⊆
        (Finset.univ : Finset (Fin pr.n)).erase ⟨j, hj⟩ := by
      intro b hb; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      intro h; rw [h] at hb; exact lt_irrefl _ hb
    have := Finset.card_le_card this
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
    omega
  unfold K2; unfold K2 at h; omega
theorem free_u_m (H : Inv pr M X u sig p) (hu : u < pr.n) :
    free pr u X sig (ansU pr M X u sig) u pr.m = true := by
  unfold free; simp [H.sat_u hu]
theorem D_le_big (H : Inv pr M X u sig p) (hu : u < pr.n) :
    (rr pr M X u sig p).2 / K2 pr ≤ big pr := by
  obtain ⟨_, _, _, h0, _, hfixF, _, _⟩ := bfF H hu
  have h := hfixF u hu pr.m le_rfl (free_u_m H hu)
  rw [h0] at h
  have hr : rcFr pr p u pr.m = big pr := by
    unfold rcFr dget; rw [(H.unas u hu le_rfl).2, if_neg (lt_irrefl _)]; simp
  unfold wFr at h; rw [hr] at h
  have := div_le_of_le (K2 pr) _ 0 (big pr) (by simpa using h) (by unfold K2; simp)
  simpa using this
theorem unreached_D (H : Inv pr M X u sig p) (hu : u < pr.n) (j : ℕ) (hj : j < pr.n)
    (hr : ¬ (rr pr M X u sig p).1.getD j 0 < infD pr p) :
    (rr pr M X u sig p).2 / K2 pr ≤ (rr pr M X u sig p).1.getD j 0 / K2 pr := by
  obtain ⟨_, hle, hΔ, _⟩ := bfF H hu
  have : (rr pr M X u sig p).1.getD j 0 = infD pr p := le_antisymm (hle j hj) (by omega)
  rw [this]; exact Nat.div_le_div_right hΔ.le
theorem reached_le (H : Inv pr M X u sig p) (hu : u < pr.n) (j : ℕ) (hj : j < pr.n)
    (hr : (rr pr M X u sig p).1.getD j 0 < infD pr p) : j ≤ u := by
  obtain ⟨_, _, _, _, _, _, hreal, _⟩ := bfF H hu
  by_cases hju : j = u
  · omega
  obtain ⟨a, _, hex, _⟩ := hreal j hj hr hju
  unfold exch at hex; simp only [Bool.and_eq_true, decide_eq_true_eq] at hex
  omega
noncomputable def pinc (pr : Par) (M : Matroid (Fin pr.n)) (X : List Bool) (u : ℕ) (sig p : List ℕ)
    (j : ℕ) : ℕ :=
  (rr pr M X u sig p).2 / K2 pr - (rr pr M X u sig p).1.getD j 0 / K2 pr
theorem np_getD (H : Inv pr M X u sig p) (hu : u < pr.n) (j : ℕ) (hj : j < pr.n) :
    (np pr M X u sig p).getD j 0 = p.getD j 0 + pinc pr M X u sig p j := by
  unfold np newPrices pinc
  rw [getD_map_range _ _ _ _ hj]
  congr 1
  have hrr : bf pr u X sig p (ansU pr M X u sig) = rr pr M X u sig p := rfl
  rw [hrr]
  split_ifs with hr
  · have := D_le_big H hu
    rw [min_eq_left (le_trans (Nat.sub_le _ _) this)]
  · have := unreached_D H hu j hj hr
    omega
theorem np_length : (np pr M X u sig p).length = pr.n := by
  unfold np newPrices; simp
theorem wt_np (H : Inv pr M X u sig p) (hu : u < pr.n) (i j : ℕ) (hj : j < pr.n) :
    wt pr (np pr M X u sig p) i j = wt pr p i j + (pinc pr M X u sig p j : ℤ) := by
  unfold wt; rw [np_getD H hu j hj]; push_cast; ring
theorem exch_wt' (H : Inv pr M X u sig p) (hu : u < pr.n) (a b : Fin pr.n)
    (hab : exch pr u sig (ansU pr M X u sig) a b = true) :
    wt pr (np pr M X u sig p) (sat pr.m sig b) a ≤ wt pr (np pr M X u sig p) (sat pr.m sig b) b := by
  have hw := H.exch_wt hu a b hab
  rw [wt_np H hu _ _ a.isLt, wt_np H hu _ _ b.isLt]
  unfold pinc
  by_cases hr : (rr pr M X u sig p).1.getD a 0 < infD pr p
  · obtain ⟨_, _, _, _, hfixE, _, _, _⟩ := bfF H hu
    have hfix := hfixE a a.isLt b b.isLt hab
    unfold wEx at hfix
    have hdiv := div_le_of_le (K2 pr) _ _ _ hfix (e_bound H hu a a.isLt hr)
    have hc := rcEx_cast pr sig p a b hw
    have : ((rr pr M X u sig p).2 / K2 pr - (rr pr M X u sig p).1.getD a 0 / K2 pr : ℕ) ≤
        ((rr pr M X u sig p).2 / K2 pr - (rr pr M X u sig p).1.getD b 0 / K2 pr : ℕ) +
          rcEx pr sig p a b := by omega
    have := (Nat.cast_le (α := ℤ)).2 this
    push_cast at this
    linarith
  · have := unreached_D H hu a a.isLt hr
    rw [show (rr pr M X u sig p).2 / K2 pr - (rr pr M X u sig p).1.getD a 0 / K2 pr = 0 by omega]
    push_cast
    have : (0 : ℤ) ≤ ((rr pr M X u sig p).2 / K2 pr - (rr pr M X u sig p).1.getD b 0 / K2 pr : ℕ) :=
      Nat.cast_nonneg _
    linarith
theorem free_wt' (H : Inv pr M X u sig p) (hu : u < pr.n) (a : Fin pr.n) (i : ℕ) (hi : i ≤ pr.m)
    (hai : free pr u X sig (ansU pr M X u sig) a i = true) :
    wt pr (np pr M X u sig p) i a ≤ 0 := by
  have hw := H.free_wt hu a i hi hai
  rw [wt_np H hu _ _ a.isLt]
  unfold pinc
  by_cases hr : (rr pr M X u sig p).1.getD a 0 < infD pr p
  · obtain ⟨_, _, _, _, _, hfixF, _, _⟩ := bfF H hu
    have hfix := hfixF a a.isLt i hi hai
    unfold wFr at hfix
    have hdiv := div_le_of_le (K2 pr) _ _ _ hfix (e_bound H hu a a.isLt hr)
    have hc := rcFr_cast pr p a i hw
    have : ((rr pr M X u sig p).2 / K2 pr - (rr pr M X u sig p).1.getD a 0 / K2 pr : ℕ) ≤
        rcFr pr p a i := by omega
    have := (Nat.cast_le (α := ℤ)).2 this
    linarith
  · have := unreached_D H hu a a.isLt hr
    rw [show (rr pr M X u sig p).2 / K2 pr - (rr pr M X u sig p).1.getD a 0 / K2 pr = 0 by omega]
    simpa using hw
end BF
noncomputable def pe (pr : Par) (M : Matroid (Fin pr.n)) (X : List Bool) (u : ℕ) (sig p : List ℕ) :
    ℕ × ℕ := pathEnd pr u X sig p (ansU pr M X u sig)
noncomputable def stp (pr : Par) (M : Matroid (Fin pr.n)) (X : List Bool) (u : ℕ) (sig p : List ℕ)
    (s : ℕ) : ℕ × List (ℕ × ℕ) × Bool :=
  (backStep pr u sig p (ansU pr M X u sig) (rr pr M X u sig p).1)^[s]
    ((pe pr M X u sig p).1, [pe pr M X u sig p], decide ((pe pr M X u sig p).1 = u))
noncomputable def cur (pr : Par) (M : Matroid (Fin pr.n)) (X : List Bool) (u : ℕ) (sig p : List ℕ)
    (s : ℕ) : ℕ := (stp pr M X u sig p s).1
noncomputable def kk (pr : Par) (M : Matroid (Fin pr.n)) (X : List Bool) (u : ℕ) (sig p : List ℕ) :
    ℕ := (rr pr M X u sig p).1.getD (pe pr M X u sig p).1 0 % K2 pr
section Path
variable {pr : Par} {M : Matroid (Fin pr.n)} {X : List Bool} {u : ℕ} {sig p : List ℕ}
theorem pe_spec (H : Inv pr M X u sig p) (hu : u < pr.n) :
    (pe pr M X u sig p).1 < pr.n ∧ (pe pr M X u sig p).2 ≤ pr.m ∧
    free pr u X sig (ansU pr M X u sig) (pe pr M X u sig p).1 (pe pr M X u sig p).2 = true ∧
    (rr pr M X u sig p).1.getD (pe pr M X u sig p).1 0 +
      wFr pr p (pe pr M X u sig p).1 (pe pr M X u sig p).2 = (rr pr M X u sig p).2 := by
  obtain ⟨_, _, _, _, _, _, _, a, ha, i, hi, hfr, ht⟩ := bfF H hu
  unfold pe pathEnd
  dsimp only
  set L := ((List.range pr.n).flatMap fun a => (List.range (pr.m + 1)).map fun i => (a, i))
  set P := fun ai : ℕ × ℕ => free pr u X sig (ansU pr M X u sig) ai.1 ai.2 &&
    decide ((bf pr u X sig p (ansU pr M X u sig)).1.getD ai.1 0 + wFr pr p ai.1 ai.2 =
      (bf pr u X sig p (ansU pr M X u sig)).2)
  have hmem : (a, i) ∈ L := by
    simp only [L, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨a, ha, i, by omega, rfl⟩
  have hsome : (L.find? P).isSome := by
    rw [List.find?_isSome]
    exact ⟨(a, i), hmem, by simp only [P, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hfr, ht⟩⟩
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hsome
  have hP := List.find?_some hx
  have hxm := List.mem_of_find?_eq_some hx
  rw [hx]
  simp only [Option.getD_some]
  simp only [P, Bool.and_eq_true, decide_eq_true_eq] at hP
  simp only [L, List.mem_flatMap, List.mem_range, List.mem_map] at hxm
  obtain ⟨a', ha', i', hi', rfl⟩ := hxm
  exact ⟨ha', by omega, hP.1, hP.2⟩
theorem pe_reached (H : Inv pr M X u sig p) (hu : u < pr.n) :
    (rr pr M X u sig p).1.getD (pe pr M X u sig p).1 0 < infD pr p := by
  obtain ⟨_, _, _, h⟩ := pe_spec H hu
  obtain ⟨_, _, hΔ, _⟩ := bfF H hu
  unfold wFr at h; omega
theorem kk_lt (H : Inv pr M X u sig p) (hu : u < pr.n) : kk pr M X u sig p < pr.n :=
  e_lt H hu _ (pe_spec H hu).1 (pe_reached H hu)
theorem stp_succ (s : ℕ) : stp pr M X u sig p (s + 1) =
    backStep pr u sig p (ansU pr M X u sig) (rr pr M X u sig p).1 (stp pr M X u sig p s) := by
  unfold stp; rw [Function.iterate_succ_apply']
def Claim (pr : Par) (M : Matroid (Fin pr.n)) (X : List Bool) (u : ℕ) (sig p : List ℕ) (s : ℕ) :
    Prop :=
  cur pr M X u sig p s < pr.n ∧
  (rr pr M X u sig p).1.getD (cur pr M X u sig p s) 0 < infD pr p ∧
  (rr pr M X u sig p).1.getD (cur pr M X u sig p s) 0 % K2 pr = kk pr M X u sig p - s ∧
  (rr pr M X u sig p).1.getD (cur pr M X u sig p s) 0 ≤ (rr pr M X u sig p).1.getD (pe pr M X u sig p).1 0 ∧
  (stp pr M X u sig p s).2.2 = decide (cur pr M X u sig p s = u) ∧
  (stp pr M X u sig p s).2.1 = [pe pr M X u sig p] ++ (List.range s).map
    (fun r => (cur pr M X u sig p (r + 1), sat pr.m sig (cur pr M X u sig p r)))
def ArcF (pr : Par) (M : Matroid (Fin pr.n)) (X : List Bool) (u : ℕ) (sig p : List ℕ) (r : ℕ) :
    Prop :=
  exch pr u sig (ansU pr M X u sig) (cur pr M X u sig p (r + 1)) (cur pr M X u sig p r) = true ∧
  (rr pr M X u sig p).1.getD (cur pr M X u sig p (r + 1)) 0 +
    wEx pr sig p (cur pr M X u sig p (r + 1)) (cur pr M X u sig p r) =
      (rr pr M X u sig p).1.getD (cur pr M X u sig p r) 0
theorem cur_zero : cur pr M X u sig p 0 = (pe pr M X u sig p).1 := rfl
theorem claim_all (H : Inv pr M X u sig p) (hu : u < pr.n) :
    ∀ s ≤ kk pr M X u sig p, Claim pr M X u sig p s ∧ ∀ r < s, ArcF pr M X u sig p r := by
  obtain ⟨_, _, _, h0, _, _, hreal, _⟩ := bfF H hu
  intro s
  induction s with
  | zero =>
    intro _
    refine ⟨⟨(pe_spec H hu).1, pe_reached H hu, by simp [kk, cur_zero], le_refl _, rfl, by simp [stp, cur]⟩,
      fun r hr => absurd hr (Nat.not_lt_zero _)⟩
  | succ s ih =>
    intro hs
    obtain ⟨⟨hc, hreach, hmod, hle, hfin, hlist⟩, harc⟩ := ih (by omega)
    have hne : cur pr M X u sig p s ≠ u := by
      intro h; rw [h, h0] at hmod; simp at hmod; omega
    have hfin' : (stp pr M X u sig p s).2.2 = false := by rw [hfin]; simp [hne]
    obtain ⟨a, ha, hex, htight⟩ := hreal _ hc hreach hne
    set Q := fun a => exch pr u sig (ansU pr M X u sig) a (stp pr M X u sig p s).1 &&
      decide ((rr pr M X u sig p).1.getD a 0 + wEx pr sig p a (stp pr M X u sig p s).1 =
        (rr pr M X u sig p).1.getD (stp pr M X u sig p s).1 0) with hQ
    have hsome : ((List.range pr.n).find? Q).isSome := by
      rw [List.find?_isSome]
      exact ⟨a, List.mem_range.2 ha, by simp only [Q, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hex, htight⟩⟩
    obtain ⟨a', ha'⟩ := Option.isSome_iff_exists.1 hsome
    have hP := List.find?_some ha'
    have ha'n := List.mem_range.1 (List.mem_of_find?_eq_some ha')
    simp only [Q, Bool.and_eq_true, decide_eq_true_eq] at hP
    have hst : stp pr M X u sig p (s + 1) =
        (a', (stp pr M X u sig p s).2.1 ++ [(a', sat pr.m sig (stp pr M X u sig p s).1)], decide (a' = u)) := by
      rw [stp_succ]; unfold backStep; rw [if_neg (by rw [hfin']; simp)]
      rw [ha']; rfl
    have hcur : cur pr M X u sig p (s + 1) = a' := by unfold cur; rw [hst]
    have hP1 : exch pr u sig (ansU pr M X u sig) a' (cur pr M X u sig p s) = true := hP.1
    have hP2 : (rr pr M X u sig p).1.getD a' 0 + wEx pr sig p a' (cur pr M X u sig p s) =
        (rr pr M X u sig p).1.getD (cur pr M X u sig p s) 0 := hP.2
    have hreach' : (rr pr M X u sig p).1.getD a' 0 < infD pr p := by unfold wEx at hP2; omega
    have htd := tight_div (K2 pr) ((rr pr M X u sig p).1.getD (cur pr M X u sig p s) 0)
      ((rr pr M X u sig p).1.getD a' 0) (rcEx pr sig p a' (cur pr M X u sig p s))
      (by unfold wEx at hP2; omega) (e_bound H hu a' ha'n hreach')
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [hcur]; exact ha'n
    · rw [hcur]; exact hreach'
    · rw [hcur]; omega
    · rw [hcur]; unfold wEx at hP2; omega
    · rw [hst, hcur]
    · rw [hst]
      show (stp pr M X u sig p s).2.1 ++ [(a', sat pr.m sig (cur pr M X u sig p s))] = _
      rw [hlist, List.range_succ, List.map_append, List.append_assoc]
      simp only [List.map_cons, List.map_nil, hcur]
    · intro r hr
      rcases Nat.lt_or_ge r s with h | h
      · exact harc r h
      · have : r = s := by omega
        subst this
        exact ⟨by rw [hcur]; exact hP1, by rw [hcur]; exact hP2⟩
theorem cur_kk (H : Inv pr M X u sig p) (hu : u < pr.n) :
    cur pr M X u sig p (kk pr M X u sig p) = u := by
  obtain ⟨_, _, _, _, _, _, hreal, _⟩ := bfF H hu
  obtain ⟨⟨hc, hreach, hmod, _⟩, _⟩ := claim_all H hu _ le_rfl
  by_contra hne
  obtain ⟨a, ha, _, htight⟩ := hreal _ hc hreach hne
  have hreach' : (rr pr M X u sig p).1.getD a 0 < infD pr p := by unfold wEx at htight; omega
  have htd := tight_div (K2 pr) ((rr pr M X u sig p).1.getD (cur pr M X u sig p (kk pr M X u sig p)) 0)
      ((rr pr M X u sig p).1.getD a 0) (rcEx pr sig p a (cur pr M X u sig p (kk pr M X u sig p)))
      (by unfold wEx at htight; omega) (e_bound H hu a ha hreach')
  omega
theorem stp_kk_fixed (H : Inv pr M X u sig p) (hu : u < pr.n) (t : ℕ) :
    stp pr M X u sig p (kk pr M X u sig p + t) = stp pr M X u sig p (kk pr M X u sig p) := by
  obtain ⟨⟨_, _, _, _, hfin, _⟩, _⟩ := claim_all H hu _ le_rfl
  have hf : (stp pr M X u sig p (kk pr M X u sig p)).2.2 = true := by
    rw [hfin, cur_kk H hu]; simp
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [← Nat.add_assoc, stp_succ, ih]
    unfold backStep; rw [if_pos hf]
theorem pathUpdates_eq (H : Inv pr M X u sig p) (hu : u < pr.n) :
    pathUpdates pr u X sig p (ansU pr M X u sig) = (stp pr M X u sig p (kk pr M X u sig p)).2.1 := by
  have hk := kk_lt H hu
  have : pathUpdates pr u X sig p (ansU pr M X u sig) = (stp pr M X u sig p pr.n).2.1 := rfl
  rw [this, show pr.n = kk pr M X u sig p + (pr.n - kk pr M X u sig p) by omega, stp_kk_fixed H hu]
end Path
theorem find_key_unique (l : List (ℕ × ℕ)) (x : ℕ × ℕ) (hx : x ∈ l)
    (huq : ∀ y ∈ l, y.1 = x.1 → y = x) : l.find? (fun e => decide (e.1 = x.1)) = some x := by
  have hsome : (l.find? (fun e => decide (e.1 = x.1))).isSome := by
    rw [List.find?_isSome]; exact ⟨x, hx, by simp⟩
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hsome
  have hP := List.find?_some hy
  have hym := List.mem_of_find?_eq_some hy
  simp only [decide_eq_true_eq] at hP
  rw [hy, huq y hym hP]
theorem find_key_none (l : List (ℕ × ℕ)) (j : ℕ) (h : ∀ y ∈ l, y.1 ≠ j) :
    l.find? (fun e => decide (e.1 = j)) = none := by
  rw [List.find?_eq_none]; intro y hy; simpa using h y hy
section PathC
variable {pr : Par} {M : Matroid (Fin pr.n)} {X : List Bool} {u : ℕ} {sig p : List ℕ}
theorem claimr (H : Inv pr M X u sig p) (hu : u < pr.n) (r : ℕ) (hr : r ≤ kk pr M X u sig p) :
    Claim pr M X u sig p r := (claim_all H hu r hr).1
theorem arcr (H : Inv pr M X u sig p) (hu : u < pr.n) (r : ℕ) (hr : r < kk pr M X u sig p) :
    ArcF pr M X u sig p r := (claim_all H hu _ le_rfl).2 r hr
theorem cur_lt_n (H : Inv pr M X u sig p) (hu : u < pr.n) (r : ℕ) (hr : r ≤ kk pr M X u sig p) :
    cur pr M X u sig p r < pr.n := (claimr H hu r hr).1
theorem cur_inj (H : Inv pr M X u sig p) (hu : u < pr.n) (r r' : ℕ) (hr : r ≤ kk pr M X u sig p)
    (hr' : r' ≤ kk pr M X u sig p) (h : cur pr M X u sig p r = cur pr M X u sig p r') : r = r' := by
  have h1 := (claimr H hu r hr).2.2.1
  have h2 := (claimr H hu r' hr').2.2.1
  rw [h] at h1; omega
theorem cur_le_u (H : Inv pr M X u sig p) (hu : u < pr.n) (r : ℕ) (hr : r ≤ kk pr M X u sig p) :
    cur pr M X u sig p r ≤ u :=
  reached_le H hu _ (cur_lt_n H hu r hr) (claimr H hu r hr).2.1
theorem cur_lt_u (H : Inv pr M X u sig p) (hu : u < pr.n) (r : ℕ) (hr : r < kk pr M X u sig p) :
    cur pr M X u sig p r < u := by
  have h := cur_le_u H hu r hr.le
  rcases Nat.lt_or_ge (cur pr M X u sig p r) u with h' | h'
  · exact h'
  · have := cur_inj H hu r _ hr.le le_rfl (by rw [cur_kk H hu]; omega)
    omega
theorem ups_eq (H : Inv pr M X u sig p) (hu : u < pr.n) :
    pathUpdates pr u X sig p (ansU pr M X u sig) = [pe pr M X u sig p] ++
      (List.range (kk pr M X u sig p)).map
        (fun r => (cur pr M X u sig p (r + 1), sat pr.m sig (cur pr M X u sig p r))) := by
  rw [pathUpdates_eq H hu]; exact (claimr H hu _ le_rfl).2.2.2.2.2
theorem mem_ups (H : Inv pr M X u sig p) (hu : u < pr.n) (y : ℕ × ℕ) :
    y ∈ pathUpdates pr u X sig p (ansU pr M X u sig) ↔ y = pe pr M X u sig p ∨
      ∃ r < kk pr M X u sig p, y = (cur pr M X u sig p (r + 1), sat pr.m sig (cur pr M X u sig p r)) := by
  rw [ups_eq H hu]
  simp only [List.singleton_append, List.mem_cons, List.mem_map, List.mem_range]
  constructor
  · rintro (h | ⟨r, hr, rfl⟩); · exact Or.inl h
    · exact Or.inr ⟨r, hr, rfl⟩
  · rintro (h | ⟨r, hr, rfl⟩); · exact Or.inl h
    · exact Or.inr ⟨r, hr, rfl⟩
noncomputable def sig' (pr : Par) (M : Matroid (Fin pr.n)) (X : List Bool) (u : ℕ) (sig p : List ℕ) :
    List ℕ := augSig pr u X sig p (ansU pr M X u sig)
theorem sig'_length : (sig' pr M X u sig p).length = pr.n := by
  unfold sig' augSig; simp
theorem sat_sig'_gen (j : ℕ) (hj : j < pr.n) : sat pr.m (sig' pr M X u sig p) j =
    (((pathUpdates pr u X sig p (ansU pr M X u sig)).find? fun e => decide (e.1 = j)).map Prod.snd).getD
      (sat pr.m sig j) := by
  unfold sat sig' augSig; dsimp only; rw [getD_map_range _ _ _ _ hj]; rfl
theorem sat_sig'_0 (H : Inv pr M X u sig p) (hu : u < pr.n) :
    sat pr.m (sig' pr M X u sig p) (cur pr M X u sig p 0) = (pe pr M X u sig p).2 := by
  rw [sat_sig'_gen _ (cur_lt_n H hu 0 (Nat.zero_le _))]
  rw [show cur pr M X u sig p 0 = (pe pr M X u sig p).1 from rfl]
  rw [find_key_unique _ (pe pr M X u sig p) ((mem_ups H hu _).2 (Or.inl rfl))]
  · rfl
  · intro y hy hy1
    rcases (mem_ups H hu y).1 hy with h | ⟨r, hr, rfl⟩
    · exact h
    · exfalso
      have := cur_inj H hu (r + 1) 0 (by omega) (Nat.zero_le _) hy1
      omega
theorem sat_sig'_succ (H : Inv pr M X u sig p) (hu : u < pr.n) (r : ℕ) (hr : r < kk pr M X u sig p) :
    sat pr.m (sig' pr M X u sig p) (cur pr M X u sig p (r + 1)) = sat pr.m sig (cur pr M X u sig p r) := by
  rw [sat_sig'_gen _ (cur_lt_n H hu (r + 1) hr)]
  have hx : (cur pr M X u sig p (r + 1), sat pr.m sig (cur pr M X u sig p r)) ∈
      pathUpdates pr u X sig p (ansU pr M X u sig) := (mem_ups H hu _).2 (Or.inr ⟨r, hr, rfl⟩)
  rw [find_key_unique _ _ hx]
  · rfl
  · intro y hy hy1
    rcases (mem_ups H hu y).1 hy with h | ⟨r', hr', rfl⟩
    · exfalso
      rw [h] at hy1
      have := cur_inj H hu 0 (r + 1) (Nat.zero_le _) hr hy1
      omega
    · have := cur_inj H hu (r' + 1) (r + 1) hr' hr hy1
      have : r' = r := by omega
      subst this; rfl
theorem sat_sig'_other (H : Inv pr M X u sig p) (hu : u < pr.n) (j : ℕ) (hj : j < pr.n)
    (hnot : ∀ r ≤ kk pr M X u sig p, cur pr M X u sig p r ≠ j) :
    sat pr.m (sig' pr M X u sig p) j = sat pr.m sig j := by
  rw [sat_sig'_gen _ hj, find_key_none]
  · rfl
  · intro y hy
    rcases (mem_ups H hu y).1 hy with h | ⟨r, hr, rfl⟩
    · rw [h]; exact hnot 0 (Nat.zero_le _)
    · exact hnot (r + 1) hr
theorem cur_d_le (H : Inv pr M X u sig p) (hu : u < pr.n) (r : ℕ) (hr : r ≤ kk pr M X u sig p) :
    (rr pr M X u sig p).1.getD (cur pr M X u sig p r) 0 / K2 pr ≤ (rr pr M X u sig p).2 / K2 pr := by
  have h1 := (claimr H hu r hr).2.2.2.1
  have h2 := (pe_spec H hu).2.2.2
  apply Nat.div_le_div_right
  unfold wFr at h2; omega
theorem tight_path (H : Inv pr M X u sig p) (hu : u < pr.n) (r : ℕ) (hr : r < kk pr M X u sig p) :
    wt pr (np pr M X u sig p) (sat pr.m sig (cur pr M X u sig p r)) (cur pr M X u sig p (r + 1)) =
      wt pr (np pr M X u sig p) (sat pr.m sig (cur pr M X u sig p r)) (cur pr M X u sig p r) := by
  obtain ⟨hex, htight⟩ := arcr H hu r hr
  have hn1 := cur_lt_n H hu (r + 1) hr
  have hn0 := cur_lt_n H hu r hr.le
  have hreach := (claimr H hu (r + 1) hr).2.1
  have htd := tight_div (K2 pr) ((rr pr M X u sig p).1.getD (cur pr M X u sig p r) 0)
      ((rr pr M X u sig p).1.getD (cur pr M X u sig p (r + 1)) 0)
      (rcEx pr sig p (cur pr M X u sig p (r + 1)) (cur pr M X u sig p r))
      (by unfold wEx at htight; omega) (e_bound H hu _ hn1 hreach)
  have hw := H.exch_wt hu ⟨_, hn1⟩ ⟨_, hn0⟩ hex
  have hc := rcEx_cast pr sig p _ _ hw
  have hd0 := cur_d_le H hu r hr.le
  have hd1 := cur_d_le H hu (r + 1) hr
  rw [wt_np H hu _ _ hn1, wt_np H hu _ _ hn0]
  unfold pinc
  simp only at hc
  rw [htd.1] at hd0 ⊢
  generalize (rr pr M X u sig p).2 / K2 pr = DD at *
  generalize (rr pr M X u sig p).1.getD (cur pr M X u sig p (r + 1)) 0 / K2 pr = dB at *
  rw [Nat.cast_sub hd0, Nat.cast_sub hd1]
  push_cast
  linarith
theorem tight_end (H : Inv pr M X u sig p) (hu : u < pr.n) :
    wt pr (np pr M X u sig p) (pe pr M X u sig p).2 (cur pr M X u sig p 0) = 0 := by
  obtain ⟨hn, hi, hfr, ht⟩ := pe_spec H hu
  have hreach := pe_reached H hu
  have htd := tight_div (K2 pr) ((rr pr M X u sig p).2) ((rr pr M X u sig p).1.getD (pe pr M X u sig p).1 0)
      (rcFr pr p (pe pr M X u sig p).1 (pe pr M X u sig p).2)
      (by unfold wFr at ht; omega) (e_bound H hu _ hn hreach)
  have hw := H.free_wt hu ⟨_, hn⟩ _ hi hfr
  have hc := rcFr_cast pr p _ _ hw
  rw [show cur pr M X u sig p 0 = (pe pr M X u sig p).1 from rfl, wt_np H hu _ _ hn]
  unfold pinc
  simp only at hc
  rw [htd.1, Nat.add_sub_cancel_left]
  linarith
end PathC
theorem exch_set {α : Type*} [DecidableEq α] (M : Matroid α) (hE : M.E = Set.univ)
    (I : Finset α) (hI : M.Indep (↑I : Set α)) (R : Finset ℕ) (y z : ℕ → α) (key : ℕ → ℤ)
    (hkey : Set.InjOn key (↑R : Set ℕ))
    (hy : ∀ r ∈ R, y r ∈ I) (hz : ∀ r ∈ R, z r ∉ I)
    (hyinj : Set.InjOn y (↑R : Set ℕ)) (hzinj : Set.InjOn z (↑R : Set ℕ))
    (h1 : ∀ r ∈ R, M.Indep (↑(insert (z r) (I.erase (y r))) : Set α))
    (h2 : ∀ r ∈ R, ∀ r' ∈ R, key r < key r' → ¬ M.Indep (↑(insert (z r') (I.erase (y r))) : Set α)) :
    M.Indep (↑((I \ R.image y) ∪ R.image z) : Set α) ∧
    ((∀ r ∈ R, ¬ M.Indep (↑(insert (z r) I) : Set α)) →
      M.closure (↑((I \ R.image y) ∪ R.image z) : Set α) = M.closure (↑I : Set α)) := by
  classical
  set T := R.image key with hT
  set f := T.orderEmbOfFin rfl with hf
  have hex : ∀ s : Fin T.card, ∃ r ∈ R, key r = f s := fun s =>
    Finset.mem_image.1 (Finset.orderEmbOfFin_mem T rfl s)
  let idx : ℕ → ℕ := fun s => if h : s < T.card then Classical.choose (hex ⟨s, h⟩) else 0
  have hidx : ∀ s (h : s < T.card), idx s ∈ R ∧ key (idx s) = f ⟨s, h⟩ := by
    intro s h
    simp only [idx, dif_pos h]
    exact Classical.choose_spec (hex ⟨s, h⟩)
  have hidxinj : ∀ s < T.card, ∀ t < T.card, idx s = idx t → s = t := by
    intro s hs t ht he
    have h1 := (hidx s hs).2; have h2 := (hidx t ht).2
    rw [he, h2] at h1
    have := f.injective h1
    simpa using congrArg Fin.val this.symm
  have himg : (Finset.range T.card).image idx = R := by
    ext r
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨s, hs, rfl⟩; exact (hidx s hs).1
    · intro hr
      have hk : key r ∈ (↑T : Set ℤ) := Finset.mem_coe.2 (Finset.mem_image_of_mem _ hr)
      rw [← Finset.range_orderEmbOfFin T rfl] at hk
      obtain ⟨s, hs⟩ := hk
      refine ⟨s.val, s.isLt, ?_⟩
      have := (hidx s.val s.isLt).2
      simp only [Fin.eta] at this
      exact hkey (hidx s.val s.isLt).1 hr (by rw [this]; exact hs)
  have H := matroid_exchange_seq M hE I hI T.card (fun s => y (idx s)) (fun s => z (idx s))
    (fun s hs => hy _ (hidx s hs).1) (fun s hs => hz _ (hidx s hs).1)
    (fun s hs t ht he => hidxinj s hs t ht (hyinj (hidx s hs).1 (hidx t ht).1 he))
    (fun s hs t ht he => hidxinj s hs t ht (hzinj (hidx s hs).1 (hidx t ht).1 he))
    (fun s hs => h1 _ (hidx s hs).1)
    (fun s t hst ht => h2 _ (hidx s (by omega)).1 _ (hidx t ht).1 (by
      rw [(hidx s (by omega)).2, (hidx t ht).2]
      exact f.strictMono (show (⟨s, by omega⟩ : Fin T.card) < ⟨t, ht⟩ from hst)))
  have hY : (Finset.range T.card).image (fun s => y (idx s)) = R.image y := by
    rw [← himg, Finset.image_image]; rfl
  have hZ : (Finset.range T.card).image (fun s => z (idx s)) = R.image z := by
    rw [← himg, Finset.image_image]; rfl
  rw [hY, hZ] at H
  refine ⟨H.1, fun hdep => H.2 (fun s hs => hdep _ (hidx s hs).1)⟩
theorem key_lt_iff (a b : ℤ) (r r' K : ℕ) (hr : r < K) (hr' : r' < K) :
    a * K + r < b * K + r' ↔ a < b ∨ (a = b ∧ r < r') := by
  constructor
  · intro h
    rcases lt_trichotomy a b with hab | hab | hab
    · exact Or.inl hab
    · subst hab; right; refine ⟨rfl, by exact_mod_cast (by linarith : (r : ℤ) < r')⟩
    · exfalso
      have : b * (K : ℤ) + K ≤ a * K := by nlinarith
      have : (r' : ℤ) < K := by exact_mod_cast hr'
      have : (0 : ℤ) ≤ r := by positivity
      linarith
  · rintro (hab | ⟨rfl, hrr⟩)
    · have : a * (K : ℤ) + K ≤ b * K := by nlinarith
      have : (r : ℤ) < K := by exact_mod_cast hr
      have : (0 : ℤ) ≤ r' := by positivity
      linarith
    · have : (r : ℤ) < r' := by exact_mod_cast hrr
      linarith
theorem key_inj (a b : ℤ) (r r' K : ℕ) (hr : r < K) (hr' : r' < K) (h : a * K + r = b * K + r') :
    r = r' := by
  by_contra hne
  rcases lt_trichotomy a b with hab | hab | hab
  · have := (key_lt_iff a b r r' K hr hr').2 (Or.inl hab); linarith
  · subst hab
    have : (r : ℤ) = r' := by linarith
    exact hne (by exact_mod_cast this)
  · have := (key_lt_iff b a r' r K hr' hr).2 (Or.inl hab); linarith
theorem exch_props (pr : Par) (u : ℕ) (sig : List ℕ) (ans : List Bool) (a b : ℕ)
    (h : exch pr u sig ans a b = true) : a ≤ u ∧ b < u ∧ sat pr.m sig a ≠ sat pr.m sig b := by
  unfold exch at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨by tauto, by tauto, by tauto⟩
noncomputable def curF (pr : Par) (M : Matroid (Fin pr.n)) (X : List Bool) (u : ℕ) (sig p : List ℕ)
    (hn : 0 < pr.n) (r : ℕ) : Fin pr.n := ⟨cur pr M X u sig p r % pr.n, Nat.mod_lt _ hn⟩
noncomputable def Rset (pr : Par) (M : Matroid (Fin pr.n)) (X : List Bool) (u : ℕ) (sig p : List ℕ)
    (i : ℕ) : Finset ℕ :=
  (Finset.range (kk pr M X u sig p)).filter (fun r => sat pr.m sig (cur pr M X u sig p r) = i)
noncomputable def Bset (pr : Par) (M : Matroid (Fin pr.n)) (X : List Bool) (u : ℕ) (sig p : List ℕ)
    (hn : 0 < pr.n) (i : ℕ) : Finset (Fin pr.n) :=
  (fib pr sig u i \ (Rset pr M X u sig p i).image (curF pr M X u sig p hn)) ∪
    (Rset pr M X u sig p i).image (fun r => curF pr M X u sig p hn (r + 1))
section Fib
variable {pr : Par} {M : Matroid (Fin pr.n)} {X : List Bool} {u : ℕ} {sig p : List ℕ}
theorem curF_val (H : Inv pr M X u sig p) (hu : u < pr.n) (hn : 0 < pr.n) (r : ℕ)
    (hr : r ≤ kk pr M X u sig p) : (curF pr M X u sig p hn r).val = cur pr M X u sig p r := by
  unfold curF; exact Nat.mod_eq_of_lt (cur_lt_n H hu r hr)
theorem mem_Rset (i r : ℕ) : r ∈ Rset pr M X u sig p i ↔
    r < kk pr M X u sig p ∧ sat pr.m sig (cur pr M X u sig p r) = i := by
  simp [Rset]
theorem fib_new_eq (H : Inv pr M X u sig p) (hu : u < pr.n) (hn : 0 < pr.n) (i : ℕ) :
    fib pr (sig' pr M X u sig p) (u + 1) i =
      if (pe pr M X u sig p).2 = i then insert (curF pr M X u sig p hn 0) (Bset pr M X u sig p hn i)
      else Bset pr M X u sig p hn i := by
  have hval := curF_val H hu hn
  have hkk := cur_kk H hu
  have hinj := cur_inj H hu
  ext j
  have hjF : j ∈ fib pr sig u i ↔ j.val < u ∧ sat pr.m sig j = i := mem_fib _ _ _ _ _
  have hjF' : j ∈ fib pr (sig' pr M X u sig p) (u + 1) i ↔
      j.val < u + 1 ∧ sat pr.m (sig' pr M X u sig p) j = i := mem_fib _ _ _ _ _
  have hmemB : j ∈ Bset pr M X u sig p hn i ↔
      (j ∈ fib pr sig u i ∧ ¬ ∃ r ∈ Rset pr M X u sig p i, curF pr M X u sig p hn r = j) ∨
        ∃ r ∈ Rset pr M X u sig p i, curF pr M X u sig p hn (r + 1) = j := by
    simp [Bset, Finset.mem_union, Finset.mem_sdiff, Finset.mem_image]
  by_cases hpath : ∃ r ≤ kk pr M X u sig p, cur pr M X u sig p r = j.val
  · obtain ⟨r, hr, hrj⟩ := hpath
    cases r with
    | zero =>
      have hj0 : j = curF pr M X u sig p hn 0 := Fin.ext (by rw [hval 0 (Nat.zero_le _), hrj])
      have hsat : sat pr.m (sig' pr M X u sig p) j = (pe pr M X u sig p).2 := by
        rw [← hrj]; exact sat_sig'_0 H hu
      have hnotB : j ∉ Bset pr M X u sig p hn i := by
        rw [hmemB]; rintro (⟨hF, hnY⟩ | ⟨r', hr', he⟩)
        · apply hnY
          have hk0 : 0 < kk pr M X u sig p := by
            rcases Nat.eq_zero_or_pos (kk pr M X u sig p) with h | h
            · exfalso; have := hjF.1 hF; rw [← hrj, ← h, hkk] at this; omega
            · exact h
          refine ⟨0, (mem_Rset i 0).2 ⟨hk0, ?_⟩, hj0.symm⟩
          rw [hrj]; exact (hjF.1 hF).2
        · have hr'k := ((mem_Rset i r').1 hr').1
          have := congrArg Fin.val he
          rw [hval (r' + 1) hr'k] at this
          have := hinj (r' + 1) 0 hr'k (Nat.zero_le _) (by rw [this, hrj])
          omega
      have hle := cur_le_u H hu 0 (Nat.zero_le _)
      rw [hjF', hsat]
      split_ifs with hie
      · simp only [Finset.mem_insert, hj0, true_or, iff_true]
        rw [← hj0, ← hrj]; exact ⟨by omega, hie⟩
      · simp only [hie, and_false, false_iff]; exact hnotB
    | succ r'' =>
      have hsat : sat pr.m (sig' pr M X u sig p) j = sat pr.m sig (cur pr M X u sig p r'') := by
        rw [← hrj]; exact sat_sig'_succ H hu r'' hr
      have hne0 : j ≠ curF pr M X u sig p hn 0 := by
        intro he
        have := congrArg Fin.val he
        rw [hval 0 (Nat.zero_le _)] at this
        have := hinj (r'' + 1) 0 hr (Nat.zero_le _) (by rw [hrj, this])
        omega
      have hZ : (∃ r ∈ Rset pr M X u sig p i, curF pr M X u sig p hn (r + 1) = j) ↔
          sat pr.m sig (cur pr M X u sig p r'') = i := by
        constructor
        · rintro ⟨r', hr', he⟩
          have hr'k := ((mem_Rset i r').1 hr').1
          have := congrArg Fin.val he
          rw [hval (r' + 1) hr'k] at this
          have := hinj (r' + 1) (r'' + 1) hr'k hr (by rw [this, hrj])
          have : r' = r'' := by omega
          subst this; exact ((mem_Rset i r').1 hr').2
        · intro hs
          exact ⟨r'', (mem_Rset i r'').2 ⟨by omega, hs⟩, Fin.ext (by rw [hval (r'' + 1) hr, hrj])⟩
      have hnotFY : ¬ (j ∈ fib pr sig u i ∧
          ¬ ∃ r ∈ Rset pr M X u sig p i, curF pr M X u sig p hn r = j) := by
        rintro ⟨hF, hnY⟩
        apply hnY
        have hju := (hjF.1 hF).1
        have hlt : r'' + 1 < kk pr M X u sig p := by
          rcases Nat.lt_or_ge (r'' + 1) (kk pr M X u sig p) with h | h
          · exact h
          · exfalso
            have : r'' + 1 = kk pr M X u sig p := by omega
            rw [← hrj, this, hkk] at hju; omega
        refine ⟨r'' + 1, (mem_Rset i _).2 ⟨hlt, by rw [hrj]; exact (hjF.1 hF).2⟩,
          Fin.ext (by rw [hval (r'' + 1) hr, hrj])⟩
      have hle := cur_le_u H hu (r'' + 1) hr
      rw [hjF', hsat]
      have hB : j ∈ Bset pr M X u sig p hn i ↔ sat pr.m sig (cur pr M X u sig p r'') = i := by
        rw [hmemB, ← hZ]; constructor
        · rintro (h | h); · exact absurd h hnotFY
          · exact h
        · intro h; exact Or.inr h
      split_ifs
      · rw [Finset.mem_insert, hB]
        constructor
        · rintro ⟨_, h⟩; exact Or.inr h
        · rintro (h | h); · exact absurd h hne0
          · exact ⟨by omega, h⟩
      · rw [hB]; constructor
        · rintro ⟨_, h⟩; exact h
        · intro h; exact ⟨by omega, h⟩
  · push Not at hpath
    have hsat : sat pr.m (sig' pr M X u sig p) j = sat pr.m sig j :=
      sat_sig'_other H hu j j.isLt (fun r hr h => hpath r hr h)
    have hju : j.val ≠ u := by
      intro h; exact hpath _ le_rfl (by rw [hkk, h])
    have hnY : ¬ ∃ r ∈ Rset pr M X u sig p i, curF pr M X u sig p hn r = j := by
      rintro ⟨r, hr, he⟩
      have hr' := ((mem_Rset i r).1 hr).1
      exact hpath r hr'.le (by rw [← hval r hr'.le, he])
    have hnZ : ¬ ∃ r ∈ Rset pr M X u sig p i, curF pr M X u sig p hn (r + 1) = j := by
      rintro ⟨r, hr, he⟩
      have hr' := ((mem_Rset i r).1 hr).1
      exact hpath (r + 1) hr' (by rw [← hval (r + 1) hr', he])
    have hne0 : j ≠ curF pr M X u sig p hn 0 := by
      intro he; exact hpath 0 (Nat.zero_le _) (by rw [← hval 0 (Nat.zero_le _), he])
    have hB : j ∈ Bset pr M X u sig p hn i ↔ j ∈ fib pr sig u i := by
      rw [hmemB]; simp only [hnY, hnZ, not_false_eq_true, and_true, or_false]
    rw [hjF', hsat]
    split_ifs
    · rw [Finset.mem_insert, hB, hjF]; simp only [hne0, false_or]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    · rw [hB, hjF]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
theorem old_fib_max' (H : Inv pr M X u sig p) (hu : u < pr.n) (hM : M.E = Set.univ) (i : ℕ)
    (hi : Vd pr X i) (T : Finset (Fin pr.n)) (hT : ∀ j ∈ T, j.val < u + 1)
    (hTi : (Mf pr M i).Indep (↑T : Set (Fin pr.n))) :
    ∑ j ∈ T, wt pr (np pr M X u sig p) i j ≤ ∑ j ∈ fib pr sig u i, wt pr (np pr M X u sig p) i j := by
  classical
  have hil := Vd_le hi
  apply matroid_local_max (Mf pr M i) (Mf_E pr M hM i) (Finset.univ.filter (fun j : Fin pr.n => j.val < u + 1))
    (fib pr sig u i)
  · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have := ((mem_fib _ _ _ _ _).1 hj).1; omega
  · exact H.ind i hi
  · intro y hy
    rw [wt_np H hu _ _ y.isLt]
    have := H.fib_nonneg hi y hy
    have : (0 : ℤ) ≤ (pinc pr M X u sig p y : ℤ) := Nat.cast_nonneg _
    linarith
  · intro x hx hxF hind
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    apply free_wt' H hu x i hil
    rw [free_iff pr M X u sig x i hil]
    refine ⟨by omega, ?_, hi, hind⟩
    intro hs
    rcases Nat.lt_or_ge x.val u with h | h
    · exact hxF ((mem_fib _ _ _ _ _).2 ⟨h, hs⟩)
    · have : x.val = u := by omega
      rw [this, H.sat_u hu] at hs; omega
  · intro x hx hxF y hy hind
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨hyu, hys⟩ := (mem_fib _ _ _ _ _).1 hy
    have hex : exch pr u sig (ansU pr M X u sig) x y = true := by
      rw [exch_iff pr M X u sig x y (fun h => H.asg y h)]
      refine ⟨by omega, hyu, ?_, by rw [hys]; exact hind⟩
      rw [hys]; intro hs
      rcases Nat.lt_or_ge x.val u with h | h
      · exact hxF ((mem_fib _ _ _ _ _).2 ⟨h, hs⟩)
      · have : x.val = u := by omega
        rw [this, H.sat_u hu] at hs; omega
    have := exch_wt' H hu x y hex
    rw [hys] at this; exact this
  · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hT j hj
  · exact hTi
theorem Bset_indep (H : Inv pr M X u sig p) (hu : u < pr.n) (hM : M.E = Set.univ) (hn : 0 < pr.n)
    (i : ℕ) (hi : Vd pr X i) :
    (Mf pr M i).Indep (↑(Bset pr M X u sig p hn i) : Set (Fin pr.n)) ∧
    (Mf pr M i).closure (↑(Bset pr M X u sig p hn i) : Set (Fin pr.n)) =
      (Mf pr M i).closure (↑(fib pr sig u i) : Set (Fin pr.n)) := by
  classical
  have hval := curF_val H hu hn
  have hinj := cur_inj H hu
  have hil := Vd_le hi
  obtain ⟨_, _, _, _, hfixE, hfixF, _, _⟩ := bfF H hu
  have hR : ∀ r ∈ Rset pr M X u sig p i, r < kk pr M X u sig p ∧
      sat pr.m sig (cur pr M X u sig p r) = i := fun r hr => (mem_Rset i r).1 hr
  have hyF : ∀ r ∈ Rset pr M X u sig p i, curF pr M X u sig p hn r ∈ fib pr sig u i := by
    intro r hr
    rw [mem_fib, hval r (hR r hr).1.le]
    exact ⟨cur_lt_u H hu r (hR r hr).1, (hR r hr).2⟩
  have hsatz : ∀ r ∈ Rset pr M X u sig p i, sat pr.m sig (cur pr M X u sig p (r + 1)) ≠ i := by
    intro r hr
    rw [← (hR r hr).2]; exact (exch_props _ _ _ _ _ _ (arcr H hu r (hR r hr).1).1).2.2
  have hzF : ∀ r ∈ Rset pr M X u sig p i, curF pr M X u sig p hn (r + 1) ∉ fib pr sig u i := by
    intro r hr hm
    rw [mem_fib, hval (r + 1) (hR r hr).1] at hm
    exact hsatz r hr hm.2
  have hexF : ∀ a b : ℕ, a ≤ kk pr M X u sig p → b ≤ kk pr M X u sig p →
      exch pr u sig (ansU pr M X u sig) (curF pr M X u sig p hn a) (curF pr M X u sig p hn b) =
        exch pr u sig (ansU pr M X u sig) (cur pr M X u sig p a) (cur pr M X u sig p b) := by
    intro a b ha hb; rw [hval a ha, hval b hb]
  set K := kk pr M X u sig p + 1
  set key : ℕ → ℤ := fun r => wt pr (np pr M X u sig p) i (cur pr M X u sig p r) * (K : ℤ) + r
  have hkey : ∀ r ∈ Rset pr M X u sig p i, ∀ r' ∈ Rset pr M X u sig p i, key r < key r' →
      wt pr (np pr M X u sig p) i (cur pr M X u sig p r) < wt pr (np pr M X u sig p) i (cur pr M X u sig p r') ∨
      (wt pr (np pr M X u sig p) i (cur pr M X u sig p r) = wt pr (np pr M X u sig p) i (cur pr M X u sig p r') ∧ r < r') := by
    intro r hr r' hr' h
    exact (key_lt_iff _ _ r r' K (by have := (hR r hr).1; omega) (by have := (hR r' hr').1; omega)).1 h
  have hkeyinj : Set.InjOn key (↑(Rset pr M X u sig p i) : Set ℕ) := by
    intro r hr r' hr' he
    exact key_inj _ _ r r' K (by have := (hR r hr).1; omega) (by have := (hR r' hr').1; omega) he
  have hyinj : Set.InjOn (curF pr M X u sig p hn) (↑(Rset pr M X u sig p i) : Set ℕ) := by
    intro r hr r' hr' he
    have := congrArg Fin.val he
    rw [hval r (hR r hr).1.le, hval r' (hR r' hr').1.le] at this
    exact hinj r r' (hR r hr).1.le (hR r' hr').1.le this
  have hzinj : Set.InjOn (fun r => curF pr M X u sig p hn (r + 1)) (↑(Rset pr M X u sig p i) : Set ℕ) := by
    intro r hr r' hr' he
    have := congrArg Fin.val he
    simp only at this
    rw [hval (r + 1) (hR r hr).1, hval (r' + 1) (hR r' hr').1] at this
    have := hinj (r + 1) (r' + 1) (hR r hr).1 (hR r' hr').1 this
    omega
  have h1 : ∀ r ∈ Rset pr M X u sig p i, (Mf pr M i).Indep
      (↑(insert (curF pr M X u sig p hn (r + 1)) ((fib pr sig u i).erase (curF pr M X u sig p hn r))) :
        Set (Fin pr.n)) := by
    intro r hr
    have hex := (arcr H hu r (hR r hr).1).1
    rw [← hexF (r + 1) r (hR r hr).1 (hR r hr).1.le,
      exch_iff pr M X u sig _ _ (fun h => H.asg _ h)] at hex
    have := hex.2.2.2
    rw [hval r (hR r hr).1.le, (hR r hr).2] at this; exact this
  have h2 : ∀ r ∈ Rset pr M X u sig p i, ∀ r' ∈ Rset pr M X u sig p i, key r < key r' →
      ¬ (Mf pr M i).Indep (↑(insert (curF pr M X u sig p hn (r' + 1))
        ((fib pr sig u i).erase (curF pr M X u sig p hn r))) : Set (Fin pr.n)) := by
    intro r hr r' hr' hlt hind
    obtain ⟨hrk, hrs⟩ := hR r hr
    obtain ⟨hr'k, hr's⟩ := hR r' hr'
    have hexab : exch pr u sig (ansU pr M X u sig) (curF pr M X u sig p hn (r' + 1))
        (curF pr M X u sig p hn r) = true := by
      rw [exch_iff pr M X u sig _ _ (fun h => H.asg _ h)]
      rw [hval (r' + 1) hr'k, hval r hrk.le, hrs]
      exact ⟨cur_le_u H hu _ hr'k, cur_lt_u H hu _ hrk, hsatz r' hr', hind⟩
    have hw' := exch_wt' H hu _ _ hexab
    rw [hval (r' + 1) hr'k, hval r hrk.le, hrs] at hw'
    have htp := tight_path H hu r' hr'k
    rw [hr's] at htp
    have hk := hkey r hr r' hr' hlt
    have heq : wt pr (np pr M X u sig p) i (cur pr M X u sig p (r' + 1)) =
        wt pr (np pr M X u sig p) i (cur pr M X u sig p r) ∧ r < r' := by
      rcases hk with hk | hk
      · exfalso; linarith
      · exact ⟨by linarith [hk.1], hk.2⟩
    have hexN : exch pr u sig (ansU pr M X u sig) (cur pr M X u sig p (r' + 1)) (cur pr M X u sig p r) = true := by
      rw [← hexF (r' + 1) r hr'k hrk.le]; exact hexab
    have hfix := hfixE _ (cur_lt_n H hu _ hr'k) _ (cur_lt_n H hu _ hrk.le) hexN
    have hwex := H.exch_wt hu _ _ hexab
    rw [hval (r' + 1) hr'k, hval r hrk.le, hrs] at hwex
    have hc := rcEx_cast pr sig p (cur pr M X u sig p (r' + 1)) (cur pr M X u sig p r) (by rw [hrs]; exact hwex)
    rw [hrs] at hc
    have hA := wt_np H hu i _ (cur_lt_n H hu _ hr'k)
    have hB := wt_np H hu i _ (cur_lt_n H hu _ hrk.le)
    have hdA := cur_d_le H hu (r' + 1) hr'k
    have hdB := cur_d_le H hu r hrk.le
    have hmA := (claimr H hu (r' + 1) hr'k).2.2.1
    have hmB := (claimr H hu r hrk.le).2.2.1
    have hδA := Nat.div_add_mod ((rr pr M X u sig p).1.getD (cur pr M X u sig p (r' + 1)) 0) (K2 pr)
    have hδB := Nat.div_add_mod ((rr pr M X u sig p).1.getD (cur pr M X u sig p r) 0) (K2 pr)
    unfold pinc at hA hB
    unfold wEx at hfix
    generalize (rr pr M X u sig p).1.getD (cur pr M X u sig p (r' + 1)) 0 = δA at *
    generalize (rr pr M X u sig p).1.getD (cur pr M X u sig p r) 0 = δB at *
    generalize (rr pr M X u sig p).2 / K2 pr = DD at *
    generalize δA / K2 pr = dA at *
    generalize δB / K2 pr = dB at *
    generalize rcEx pr sig p (cur pr M X u sig p (r' + 1)) (cur pr M X u sig p r) = rc at *
    rw [Nat.cast_sub hdA] at hA
    rw [Nat.cast_sub hdB] at hB
    have hrc : (rc : ℤ) = dB - dA := by linarith [heq.1]
    have hle : dA ≤ dB := by omega
    have hrcN : rc = dB - dA := by omega
    have hmul : K2 pr * rc = K2 pr * dB - K2 pr * dA := by rw [hrcN, Nat.mul_sub]
    have hmul2 : K2 pr * dA ≤ K2 pr * dB := Nat.mul_le_mul_left _ hle
    have := heq.2
    omega
  have hdep : ∀ r ∈ Rset pr M X u sig p i, ¬ (Mf pr M i).Indep
      (↑(insert (curF pr M X u sig p hn (r + 1)) (fib pr sig u i)) : Set (Fin pr.n)) := by
    intro r hr hind
    obtain ⟨hrk, hrs⟩ := hR r hr
    have hfr : free pr u X sig (ansU pr M X u sig) (curF pr M X u sig p hn (r + 1)) i = true := by
      rw [free_iff pr M X u sig _ i hil, hval (r + 1) hrk]
      exact ⟨cur_le_u H hu _ hrk, hsatz r hr, hi, hind⟩
    have hfix := hfixF _ (curF pr M X u sig p hn (r + 1)).isLt i hil hfr
    rw [hval (r + 1) hrk] at hfix
    have hwf := H.free_wt hu _ i hil hfr
    rw [hval (r + 1) hrk] at hwf
    have hcf := rcFr_cast pr p _ _ hwf
    obtain ⟨hex, htight⟩ := arcr H hu r hrk
    have hwex := H.exch_wt hu (curF pr M X u sig p hn (r + 1)) (curF pr M X u sig p hn r)
      (by rw [hexF (r + 1) r hrk hrk.le]; exact hex)
    rw [hval (r + 1) hrk, hval r hrk.le, hrs] at hwex
    have hc := rcEx_cast pr sig p (cur pr M X u sig p (r + 1)) (cur pr M X u sig p r) (by rw [hrs]; exact hwex)
    rw [hrs] at hc
    have hnn := H.fib_nonneg hi _ (hyF r hr)
    rw [hval r hrk.le] at hnn
    have hle : rcFr pr p (cur pr M X u sig p (r + 1)) i ≤ rcEx pr sig p (cur pr M X u sig p (r + 1)) (cur pr M X u sig p r) := by
      have : (rcFr pr p (cur pr M X u sig p (r + 1)) i : ℤ) ≤ rcEx pr sig p (cur pr M X u sig p (r + 1)) (cur pr M X u sig p r) := by
        rw [hcf, hc]; linarith
      exact_mod_cast this
    have hmul := Nat.mul_le_mul_left (K2 pr) hle
    have hcl := (claimr H hu r hrk.le).2.2.2.1
    have hend := (pe_spec H hu).2.2.2
    unfold wFr at hfix hend
    unfold wEx at htight
    omega
  obtain ⟨hind, hcl⟩ := exch_set (Mf pr M i) (Mf_E pr M hM i) (fib pr sig u i) (H.ind i hi)
    (Rset pr M X u sig p i) (curF pr M X u sig p hn) (fun r => curF pr M X u sig p hn (r + 1)) key
    hkeyinj hyF hzF hyinj hzinj h1 h2
  exact ⟨hind, hcl hdep⟩
theorem new_fib (H : Inv pr M X u sig p) (hu : u < pr.n) (hM : M.E = Set.univ) (hn : 0 < pr.n)
    (i : ℕ) (hi : Vd pr X i) :
    (Mf pr M i).Indep (↑(fib pr (sig' pr M X u sig p) (u + 1) i) : Set (Fin pr.n)) ∧
    ∑ j ∈ fib pr (sig' pr M X u sig p) (u + 1) i, wt pr (np pr M X u sig p) i j =
      ∑ j ∈ fib pr sig u i, wt pr (np pr M X u sig p) i j := by
  classical
  have hval := curF_val H hu hn
  have hinj := cur_inj H hu
  have hil := Vd_le hi
  have hR : ∀ r ∈ Rset pr M X u sig p i, r < kk pr M X u sig p ∧
      sat pr.m sig (cur pr M X u sig p r) = i := fun r hr => (mem_Rset i r).1 hr
  have hyF : ∀ r ∈ Rset pr M X u sig p i, curF pr M X u sig p hn r ∈ fib pr sig u i := by
    intro r hr
    rw [mem_fib, hval r (hR r hr).1.le]
    exact ⟨cur_lt_u H hu r (hR r hr).1, (hR r hr).2⟩
  have hzF : ∀ r ∈ Rset pr M X u sig p i, curF pr M X u sig p hn (r + 1) ∉ fib pr sig u i := by
    intro r hr hm
    rw [mem_fib, hval (r + 1) (hR r hr).1] at hm
    apply (exch_props _ _ _ _ _ _ (arcr H hu r (hR r hr).1).1).2.2
    rw [hm.2, (hR r hr).2]
  have hyinj : Set.InjOn (curF pr M X u sig p hn) (↑(Rset pr M X u sig p i) : Set ℕ) := by
    intro r hr r' hr' he
    have := congrArg Fin.val he
    rw [hval r (hR r hr).1.le, hval r' (hR r' hr').1.le] at this
    exact hinj r r' (hR r hr).1.le (hR r' hr').1.le this
  have hzinj : Set.InjOn (fun r => curF pr M X u sig p hn (r + 1)) (↑(Rset pr M X u sig p i) : Set ℕ) := by
    intro r hr r' hr' he
    have := congrArg Fin.val he
    simp only at this
    rw [hval (r + 1) (hR r hr).1, hval (r' + 1) (hR r' hr').1] at this
    have := hinj (r + 1) (r' + 1) (hR r hr).1 (hR r' hr').1 this
    omega
  have hsumB : ∑ j ∈ Bset pr M X u sig p hn i, wt pr (np pr M X u sig p) i j =
      ∑ j ∈ fib pr sig u i, wt pr (np pr M X u sig p) i j := by
    unfold Bset
    rw [Finset.sum_union]
    · have hsub : (Rset pr M X u sig p i).image (curF pr M X u sig p hn) ⊆ fib pr sig u i := by
        intro j hj; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hj; exact hyF r hr
      rw [← Finset.sum_sdiff hsub]
      congr 1
      rw [Finset.sum_image hyinj, Finset.sum_image hzinj]
      apply Finset.sum_congr rfl
      intro r hr
      rw [hval r (hR r hr).1.le, hval (r + 1) (hR r hr).1]
      have := tight_path H hu r (hR r hr).1
      rw [(hR r hr).2] at this; exact this
    · rw [Finset.disjoint_left]
      intro j hj hj'
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hj'
      exact hzF r hr (Finset.mem_sdiff.1 hj).1
  obtain ⟨hBind, hBcl⟩ := Bset_indep H hu hM hn i hi
  rw [fib_new_eq H hu hn i]
  split_ifs with hie
  · obtain ⟨hpn, hpi, hfr, _⟩ := pe_spec H hu
    have hfr' := hfr
    rw [show (pe pr M X u sig p).1 = (curF pr M X u sig p hn 0).val by
      rw [hval 0 (Nat.zero_le _)]; rfl] at hfr'
    rw [free_iff pr M X u sig _ _ hpi, hie] at hfr'
    obtain ⟨_, hsne, _, hind⟩ := hfr'
    have hcF : curF pr M X u sig p hn 0 ∉ fib pr sig u i := by
      intro h; exact hsne ((mem_fib _ _ _ _ _).1 h).2
    have hcB : curF pr M X u sig p hn 0 ∉ Bset pr M X u sig p hn i := by
      unfold Bset; rw [Finset.mem_union]
      rintro (h | h)
      · exact hcF (Finset.mem_sdiff.1 h).1
      · obtain ⟨r, hr, he⟩ := Finset.mem_image.1 h
        have := congrArg Fin.val he
        rw [hval (r + 1) (hR r hr).1, hval 0 (Nat.zero_le _)] at this
        have := hinj (r + 1) 0 (hR r hr).1 (Nat.zero_le _) this
        omega
    have hncl := ((H.ind i hi).insert_indep_iff_of_notMem (by simpa using hcF)).1 (by simpa using hind)
    refine ⟨?_, ?_⟩
    · rw [Finset.coe_insert, hBind.insert_indep_iff_of_notMem (by simpa using hcB), hBcl]
      exact hncl
    · rw [Finset.sum_insert hcB, hsumB]
      have := tight_end H hu
      rw [hie, ← hval 0 (Nat.zero_le _)] at this
      rw [this, zero_add]
  · exact ⟨hBind, hsumB⟩
theorem inv_step (H : Inv pr M X u sig p) (hu : u < pr.n) (hM : M.E = Set.univ) :
    Inv pr M X (u + 1) (sig' pr M X u sig p) (np pr M X u sig p) := by
  have hn : 0 < pr.n := by omega
  have hkk := cur_kk H hu
  refine ⟨by omega, sig'_length, np_length, ?_, ?_, ?_, ?_⟩
  · intro j hj hj'
    have hnot : ∀ r ≤ kk pr M X u sig p, cur pr M X u sig p r ≠ j := by
      intro r hr h; have := cur_le_u H hu r hr; omega
    refine ⟨by rw [sat_sig'_other H hu j hj hnot]; exact (H.unas j hj (by omega)).1, ?_⟩
    rw [np_getD H hu j hj, (H.unas j hj (by omega)).2]
    have hnr : ¬ (rr pr M X u sig p).1.getD j 0 < infD pr p := by
      intro h; have := reached_le H hu j hj h; omega
    have := unreached_D H hu j hj hnr
    unfold pinc; omega
  · intro j hj
    have hjn : j < pr.n := by omega
    by_cases hpath : ∃ r ≤ kk pr M X u sig p, cur pr M X u sig p r = j
    · obtain ⟨r, hr, rfl⟩ := hpath
      cases r with
      | zero =>
        rw [sat_sig'_0 H hu]
        obtain ⟨hpn, hpi, hfr, _⟩ := pe_spec H hu
        rw [show (pe pr M X u sig p).1 = (⟨(pe pr M X u sig p).1, hpn⟩ : Fin pr.n).val from rfl,
          free_iff pr M X u sig _ _ hpi] at hfr
        exact hfr.2.2.1
      | succ r =>
        rw [sat_sig'_succ H hu r hr]
        exact H.asg _ (cur_lt_u H hu r hr)
    · push Not at hpath
      rw [sat_sig'_other H hu j hjn hpath]
      have : j ≠ u := by intro h; exact hpath _ le_rfl (by rw [hkk, h])
      exact H.asg j (by omega)
  · intro i hi; exact (new_fib H hu hM hn i hi).1
  · intro i hi T hT hTi
    rw [(new_fib H hu hM hn i hi).2]
    exact old_fib_max' H hu hM i hi T hT hTi
end Fib
theorem evalStep_eq {n : ℕ} (M : Matroid (Fin n)) (pr : Par) (X : List Bool) (sig p : List ℕ) (u : ℕ) :
    evalStep M pr X (sig, p) u =
      (augSig pr u X sig p ((augQueries pr.n pr.m u X sig).map (indepOracle M)),
        newPrices pr u X sig p ((augQueries pr.n pr.m u X sig).map (indepOracle M))) := rfl
theorem inv_zero (pr : Par) (M : Matroid (Fin pr.n)) (X : List Bool) :
    Inv pr M X 0 (List.replicate pr.n (pr.m + 1)) (List.replicate pr.n 0) := by
  refine ⟨Nat.zero_le _, by simp, by simp, ?_, ?_, ?_, ?_⟩
  · intro j hj _
    unfold sat; simp [List.getD_eq_getElem?_getD, hj]
  · intro j hj; omega
  · intro i _
    have : fib pr (List.replicate pr.n (pr.m + 1)) 0 i = ∅ := by
      ext j; simp [mem_fib]
    rw [this]; simp
  · intro i _ T hT _
    have hT0 : T = ∅ := by
      ext j; simp only [Finset.notMem_empty, iff_false]; intro h; have := hT j h; omega
    subst hT0
    have : fib pr (List.replicate pr.n (pr.m + 1)) 0 i = ∅ := by
      ext j; simp [mem_fib]
    rw [this]
theorem inv_fold (pr : Par) (M : Matroid (Fin pr.n)) (hM : M.E = Set.univ) (X : List Bool) :
    ∀ u ≤ pr.n, Inv pr M X u
      ((List.range u).foldl (evalStep M pr X) (List.replicate pr.n (pr.m + 1), List.replicate pr.n 0)).1
      ((List.range u).foldl (evalStep M pr X) (List.replicate pr.n (pr.m + 1), List.replicate pr.n 0)).2 := by
  intro u
  induction u with
  | zero => intro _; exact inv_zero pr M X
  | succ u ih =>
    intro hu
    have H := ih (by omega)
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    set sp := (List.range u).foldl (evalStep M pr X) (List.replicate pr.n (pr.m + 1), List.replicate pr.n 0)
    have : sp = (sp.1, sp.2) := rfl
    rw [this, evalStep_eq]
    exact inv_step H (by omega) hM
theorem list_sum_eq_range (l : List ℕ) : l.sum = ∑ t ∈ Finset.range l.length, l.getD t 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.sum_cons, List.length_cons, Finset.sum_range_succ', ih]
    simp [add_comm]
theorem sum_getD_le (l : List ℕ) (N : ℕ) (g : Fin N → ℕ) (hg : Function.Injective g)
    (hlt : ∀ j, g j < l.length) : ∑ j, l.getD (g j) 0 ≤ l.sum := by
  classical
  rw [list_sum_eq_range]
  calc ∑ j, l.getD (g j) 0 = ∑ t ∈ Finset.univ.image g, l.getD t 0 :=
        (Finset.sum_image (s := Finset.univ) (g := g) (f := fun t => l.getD t 0)
          (fun a _ b _ h => hg h)).symm
    _ ≤ _ := ?_
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro t ht; obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 ht; exact Finset.mem_range.2 (hlt j)
  · intros; exact Nat.zero_le _
section Final
variable {pr : Par} {M : Matroid (Fin pr.n)} {X : List Bool} {sig p : List ℕ}
theorem fib_full (i : ℕ) : fib pr sig pr.n i = Finset.univ.filter (fun j : Fin pr.n => sat pr.m sig j = i) := by
  ext j; simp [mem_fib, j.isLt]
theorem total_wt (H : Inv pr M X pr.n sig p) :
    ∑ i ∈ Finset.range (pr.m + 1), ∑ j ∈ fib pr sig pr.n i, wt pr p i j =
      ∑ j : Fin pr.n, wt pr p (sat pr.m sig j) j := by
  classical
  have := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin pr.n)))
    (t := Finset.range (pr.m + 1)) (g := fun j : Fin pr.n => sat pr.m sig j)
    (fun j _ => Finset.mem_range.2 (by have := Vd_le (H.asg j j.isLt); omega))
    (fun j => wt pr p (sat pr.m sig j) j)
  rw [← this]
  apply Finset.sum_congr rfl
  intro i _
  rw [fib_full]
  apply Finset.sum_congr rfl
  intro j hj
  rw [(Finset.mem_filter.1 hj).2]
theorem S_nonneg (H : Inv pr M X pr.n sig p) (i : ℕ) :
    0 ≤ ∑ j ∈ fib pr sig pr.n i, wt pr p i j := by
  by_cases hi : Vd pr X i
  · have := H.max i hi ∅ (by simp) (by simp)
    simpa using this
  · have : fib pr sig pr.n i = ∅ := by
      ext j; simp only [mem_fib, Finset.notMem_empty, iff_false, not_and]
      intro _ h; exact hi (h ▸ H.asg j j.isLt)
    rw [this]; simp
theorem weak_dual (H : Inv pr M X pr.n sig p) (τ : Fin pr.n → Fin pr.m)
    (hτX : ∀ j, X.getD (τ j) false = true) (hτI : ∀ i, M.Indep (τ ⁻¹' {i})) :
    ∑ j : Fin pr.n, wt pr p (τ j) j ≤
      ∑ i ∈ Finset.range pr.m, ∑ j ∈ fib pr sig pr.n i, wt pr p i j := by
  classical
  have := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin pr.n)))
    (t := Finset.range pr.m) (g := fun j : Fin pr.n => (τ j).val)
    (fun j _ => Finset.mem_range.2 (τ j).isLt) (fun j => wt pr p (τ j) j)
  rw [← this]
  apply Finset.sum_le_sum
  intro i hi
  rw [Finset.mem_range] at hi
  have hrw : ∑ j ∈ Finset.univ.filter (fun j : Fin pr.n => (τ j).val = i), wt pr p (τ j) j =
      ∑ j ∈ Finset.univ.filter (fun j : Fin pr.n => (τ j).val = i), wt pr p i j := by
    apply Finset.sum_congr rfl; intro j hj; rw [(Finset.mem_filter.1 hj).2]
  rw [hrw]
  by_cases hX : X.getD i false = true
  · have hvi : Vd pr X i := Or.inl ⟨hi, hX⟩
    apply H.max i hvi _ (fun j _ => j.isLt)
    unfold Mf; rw [if_pos hi]
    have : (↑(Finset.univ.filter (fun j : Fin pr.n => (τ j).val = i)) : Set (Fin pr.n)) = τ ⁻¹' {⟨i, hi⟩} := by
      ext j; simp [Fin.ext_iff]
    rw [this]; exact hτI _
  · have : Finset.univ.filter (fun j : Fin pr.n => (τ j).val = i) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro h; apply hX; rw [← h]; exact hτX j
    rw [this, Finset.sum_empty]; exact S_nonneg H i
theorem sum_wt_eq (p' : List ℕ) (g : Fin pr.n → ℕ) :
    ∑ j : Fin pr.n, wt pr p' (g j) j =
      ∑ j : Fin pr.n, (p'.getD j 0 : ℤ) - ∑ j : Fin pr.n, (dget pr j (g j) : ℤ) := by
  unfold wt; rw [Finset.sum_sub_distrib]
theorem feas_iff : feasSig pr sig = true ↔ ∀ j : Fin pr.n, sat pr.m sig j < pr.m := by
  unfold feasSig; rw [List.all_eq_true]
  simp only [List.mem_range, decide_eq_true_eq]
  exact ⟨fun h j => h j j.isLt, fun h j hj => h ⟨j, hj⟩⟩
theorem tau_le (hd : pr.dist.length = pr.n * pr.m) (τ : Fin pr.n → Fin pr.m) :
    ∑ j : Fin pr.n, dget pr j (τ j) ≤ pr.dist.sum := by
  have hrw : ∀ j : Fin pr.n, dget pr j (τ j) = pr.dist.getD (j.val * pr.m + (τ j).val) 0 := by
    intro j; unfold dget; rw [if_pos (τ j).isLt]
  rw [Finset.sum_congr rfl (fun j _ => hrw j)]
  apply sum_getD_le pr.dist pr.n (fun j => j.val * pr.m + (τ j).val)
  · intro a b h
    simp only at h
    have hpos : 0 < pr.m := Nat.pos_of_ne_zero (fun h0 => by have := (τ a).isLt; omega)
    have h1 : (a.val * pr.m + (τ a).val) / pr.m = a.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (τ a).isLt, Nat.zero_add]
    have h2 : (b.val * pr.m + (τ b).val) / pr.m = b.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (τ b).isLt, Nat.zero_add]
    apply Fin.ext; rw [← h1, ← h2, h]
  · intro j
    rw [hd]
    have h1 := (τ j).isLt
    have h2 : (j.val + 1) * pr.m ≤ pr.n * pr.m := Nat.mul_le_mul_right _ j.isLt
    calc j.val * pr.m + (τ j).val < j.val * pr.m + pr.m := by omega
      _ = (j.val + 1) * pr.m := by ring
      _ ≤ _ := h2
theorem fiber_indep (H : Inv pr M X pr.n sig p) (i : ℕ) (hi : i < pr.m) :
    M.Indep {j : Fin pr.n | sat pr.m sig j = i} := by
  by_cases hX : X.getD i false = true
  · have h := H.ind i (Or.inl ⟨hi, hX⟩)
    unfold Mf at h; rw [if_pos hi, fib_full] at h
    convert h using 1; ext j; simp
  · have : {j : Fin pr.n | sat pr.m sig j = i} = ∅ := by
      ext j
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro h; apply hX
      rcases H.asg j j.isLt with ⟨_, h'⟩ | h'
      · rw [h] at h'; exact h'
      · omega
    rw [this]; exact M.empty_indep
theorem total_eq (H : Inv pr M X pr.n sig p) :
    ∑ i ∈ Finset.range pr.m, ∑ j ∈ fib pr sig pr.n i, wt pr p i j
      + ∑ j ∈ fib pr sig pr.n pr.m, wt pr p pr.m j =
      ∑ j : Fin pr.n, (p.getD j 0 : ℤ) - ∑ j : Fin pr.n, (dget pr j (sat pr.m sig j) : ℤ) := by
  rw [← Finset.sum_range_succ (f := fun i => ∑ j ∈ fib pr sig pr.n i, wt pr p i j), total_wt H,
    sum_wt_eq p (fun j => sat pr.m sig j)]
theorem opt_le (H : Inv pr M X pr.n sig p) (τ : Fin pr.n → Fin pr.m)
    (hτX : ∀ j, X.getD (τ j) false = true) (hτI : ∀ i, M.Indep (τ ⁻¹' {i})) :
    ∑ j : Fin pr.n, dget pr j (sat pr.m sig j) ≤ ∑ j : Fin pr.n, dget pr j (τ j) := by
  have h1 := weak_dual H τ hτX hτI
  rw [sum_wt_eq p (fun j => (τ j).val)] at h1
  have h2 := total_eq H
  have h3 := S_nonneg H pr.m
  have : (∑ j : Fin pr.n, (dget pr j (sat pr.m sig j) : ℤ)) ≤ ∑ j : Fin pr.n, (dget pr j (τ j) : ℤ) := by
    linarith
  exact_mod_cast this
theorem mmw_le (H : Inv pr M X pr.n sig p) (i : ℕ) (hi : i < pr.m) (hX : X.getD i false = true) :
    matroidMaxWeight M (fun j : Fin pr.n => (p.getD j 0 : ℝ) - (dget pr j i : ℝ)) ≤
      ((∑ j ∈ fib pr sig pr.n i, wt pr p i j : ℤ) : ℝ) := by
  unfold matroidMaxWeight
  haveI : Nonempty {T : Finset (Fin pr.n) // M.Indep (T : Set (Fin pr.n))} :=
    ⟨⟨∅, by simpa using M.empty_indep⟩⟩
  apply ciSup_le
  rintro ⟨T, hT⟩
  have h := H.max i (Or.inl ⟨hi, hX⟩) T (fun j _ => j.isLt) (by unfold Mf; rw [if_pos hi]; exact hT)
  have h' := (Int.cast_le (R := ℝ)).2 h
  push_cast [wt] at h'
  simpa [wt] using h'
theorem cert_real {N m : ℕ} (d q : Fin N → ℕ) (S : ℕ → ℤ) (W : Fin m → ℝ)
    (hZ : ∑ j, (d j : ℤ) + ∑ i ∈ Finset.range m, S i ≤ ∑ j, (q j : ℤ))
    (hW : ∀ i : Fin m, W i ≤ (S i : ℝ)) :
    ∑ j, (d j : ℝ) ≤ ∑ j, (q j : ℝ) - ∑ i, W i := by
  have h1 : ∑ i, W i ≤ ∑ i : Fin m, (S i : ℝ) := Finset.sum_le_sum (fun i _ => hW i)
  rw [Fin.sum_univ_eq_sum_range (fun i => (S i : ℝ))] at h1
  have h2 := (Int.cast_le (R := ℝ)).2 hZ
  push_cast at h2
  linarith
theorem final_spec (H : Inv pr M X pr.n sig p) (hd : pr.dist.length = pr.n * pr.m) :
    (feasSig pr sig = true ↔
      ∃ τ : Fin pr.n → Fin pr.m, (∀ j, X.getD (τ j) false = true) ∧ ∀ i, M.Indep (τ ⁻¹' {i})) ∧
    (feasSig pr sig = true →
      (∀ j : Fin pr.n, sat pr.m sig j < pr.m ∧ X.getD (sat pr.m sig j) false = true) ∧
      (∀ i : Fin pr.m, M.Indep {j : Fin pr.n | sat pr.m sig j = i}) ∧
      (∀ τ : Fin pr.n → Fin pr.m, (∀ j, X.getD (τ j) false = true) → (∀ i, M.Indep (τ ⁻¹' {i})) →
        ∑ j : Fin pr.n, dget pr j (sat pr.m sig j) ≤ ∑ j : Fin pr.n, dget pr j (τ j)) ∧
      (∑ j : Fin pr.n, (dget pr j (sat pr.m sig j) : ℝ)) ≤
        ∑ j : Fin pr.n, (p.getD j 0 : ℝ) -
          ∑ i : Fin pr.m, if X.getD i false = true then
            matroidMaxWeight M (fun j => (p.getD j 0 : ℝ) - (dget pr j i : ℝ))
          else 0) := by
  have hasg : feasSig pr sig = true →
      ∀ j : Fin pr.n, sat pr.m sig j < pr.m ∧ X.getD (sat pr.m sig j) false = true := by
    intro hf j
    have hl := feas_iff.1 hf j
    refine ⟨hl, ?_⟩
    rcases H.asg j j.isLt with ⟨_, h'⟩ | h'
    · exact h'
    · omega
  refine ⟨⟨?_, ?_⟩, fun hf => ⟨hasg hf, fun i => fiber_indep H i i.isLt, fun τ h1 h2 => opt_le H τ h1 h2, ?_⟩⟩
  · intro hf
    refine ⟨fun j => ⟨sat pr.m sig j, (hasg hf j).1⟩, fun j => (hasg hf j).2, ?_⟩
    intro i
    have : ((fun j : Fin pr.n => (⟨sat pr.m sig j, (hasg hf j).1⟩ : Fin pr.m)) ⁻¹' {i}) =
        {j : Fin pr.n | sat pr.m sig j = i} := by
      ext j; simp [Fin.ext_iff]
    rw [this]; exact fiber_indep H i i.isLt
  · rintro ⟨τ, h1, h2⟩
    have hle := opt_le H τ h1 h2
    have hτ := tau_le hd τ
    rw [feas_iff]
    intro j
    by_contra hj
    have hjm : sat pr.m sig j = pr.m := by have := Vd_le (H.asg j j.isLt); omega
    have : dget pr j (sat pr.m sig j) ≤ ∑ j : Fin pr.n, dget pr j (sat pr.m sig j) :=
      Finset.single_le_sum (f := fun j : Fin pr.n => dget pr j (sat pr.m sig j)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)
    have hb : dget pr j pr.m = pr.dist.sum + 1 := by
      unfold dget big; rw [if_neg (lt_irrefl _)]
    rw [hjm, hb] at this
    omega
  · apply cert_real _ _ (fun i => ∑ j ∈ fib pr sig pr.n i, wt pr p i j)
    · have h2 := total_eq H
      have h3 := S_nonneg H pr.m
      linarith
    · intro i
      split_ifs with hX
      · exact mmw_le H i i.isLt hX
      · exact_mod_cast S_nonneg H i
end Final
theorem inv_eval {n : ℕ} (M : Matroid (Fin n)) (hM : M.E = Set.univ) (pr : Par) (hn : pr.n = n)
    (X : List Bool) : ∀ M' : Matroid (Fin pr.n), M'.E = Set.univ →
      Inv pr M' X pr.n (evalCand M' pr X).1 (evalCand M' pr X).2 := by
  intro M' hM'
  exact inv_fold pr M' hM' X pr.n le_rfl
end EvalPf
theorem eval_spec {n : ℕ} (M : Matroid (Fin n)) (hM : M.E = Set.univ) (pr : Par)
    (hn : pr.n = n) (hd : pr.dist.length = n * pr.m) (X : List Bool) (hX : X.length = pr.m) :
    (evalCand M pr X).1.length = n ∧ (evalCand M pr X).2.length = n ∧
    (feasSig pr (evalCand M pr X).1 = true ↔
      ∃ τ : Fin n → Fin pr.m, (∀ j, X.getD (τ j) false = true) ∧ ∀ i, M.Indep (τ ⁻¹' {i})) ∧
    (feasSig pr (evalCand M pr X).1 = true →
      (∀ j : Fin n, sat pr.m (evalCand M pr X).1 j < pr.m ∧
        X.getD (sat pr.m (evalCand M pr X).1 j) false = true) ∧
      (∀ i : Fin pr.m, M.Indep {j : Fin n | sat pr.m (evalCand M pr X).1 j = i}) ∧
      (∀ τ : Fin n → Fin pr.m, (∀ j, X.getD (τ j) false = true) → (∀ i, M.Indep (τ ⁻¹' {i})) →
        ∑ j : Fin n, dget pr j (sat pr.m (evalCand M pr X).1 j) ≤ ∑ j : Fin n, dget pr j (τ j)) ∧
      (∑ j : Fin n, (dget pr j (sat pr.m (evalCand M pr X).1 j) : ℝ)) ≤
        ∑ j : Fin n, ((evalCand M pr X).2.getD j 0 : ℝ) -
          ∑ i : Fin pr.m, if X.getD i false = true then
            matroidMaxWeight M (fun j => ((evalCand M pr X).2.getD j 0 : ℝ) - (dget pr j i : ℝ))
          else 0) := by
  subst hn
  have H := EvalPf.inv_eval M hM pr rfl X M hM
  exact ⟨H.lsig, H.lp, EvalPf.final_spec H hd⟩
end FacilityIncompatibilities.UniformMatroid.LS
open FacilityIncompatibilities.UniformMatroid
open FacilityIncompatibilities.UniformMatroid FacilityIncompatibilities.UniformMatroid.LS
theorem solution {n : ℕ} (M : Matroid (Fin n)) (hM : M.E = Set.univ) (pr : Par)
    (hn : pr.n = n) (hd : pr.dist.length = n * pr.m) (X : List Bool) (hX : X.length = pr.m) :
    (evalCand M pr X).1.length = n ∧ (evalCand M pr X).2.length = n ∧
    (feasSig pr (evalCand M pr X).1 = true ↔
      ∃ τ : Fin n → Fin pr.m, (∀ j, X.getD (τ j) false = true) ∧ ∀ i, M.Indep (τ ⁻¹' {i})) ∧
    (feasSig pr (evalCand M pr X).1 = true →
      (∀ j : Fin n, sat pr.m (evalCand M pr X).1 j < pr.m ∧
        X.getD (sat pr.m (evalCand M pr X).1 j) false = true) ∧
      (∀ i : Fin pr.m, M.Indep {j : Fin n | sat pr.m (evalCand M pr X).1 j = i}) ∧
      (∀ τ : Fin n → Fin pr.m, (∀ j, X.getD (τ j) false = true) → (∀ i, M.Indep (τ ⁻¹' {i})) →
        ∑ j : Fin n, dget pr j (sat pr.m (evalCand M pr X).1 j) ≤ ∑ j : Fin n, dget pr j (τ j)) ∧
      (∑ j : Fin n, (dget pr j (sat pr.m (evalCand M pr X).1 j) : ℝ)) ≤
        ∑ j : Fin n, ((evalCand M pr X).2.getD j 0 : ℝ) -
          ∑ i : Fin pr.m, if X.getD i false = true then
            matroidMaxWeight M (fun j => ((evalCand M pr X).2.getD j 0 : ℝ) - (dget pr j i : ℝ))
          else 0) := by
  apply FacilityIncompatibilities.UniformMatroid.LS.eval_spec <;> assumption
