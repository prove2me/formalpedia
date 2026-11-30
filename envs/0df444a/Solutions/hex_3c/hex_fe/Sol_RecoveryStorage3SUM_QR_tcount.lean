-- Prove2me | solution 1 for RecoveryStorage3SUM.QR.tcount
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:58:46.611481+00:00
-- url     : https://prove2.me/submissions/caa8dc07-8849-4cfb-9458-bce7b4e52ef3

import Mathlib
import Definitions.hex_99.hex_d0.Def_RecoveryStorage3SUM_QT

set_option autoImplicit false

namespace RS3_QT_tc

open RecoveryStorage3SUM.QR MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR

theorem countP_take_flatMap {α β : Type} [LinearOrder α] (g : α → List β) (Q : β → Bool) :
    ∀ (l : List α), l.Pairwise (· < ·) → ∀ n : ℕ,
    ((l.flatMap g).take n).countP Q =
      (l.map fun a => ((g a).take
        (n - ((l.filter (fun a' => decide (a' < a))).map fun a' => (g a').length).sum)).countP Q).sum
  | [], _, n => by simp
  | a :: t, h, n => by
    rw [List.pairwise_cons] at h
    rw [List.flatMap_cons, List.take_append, List.countP_append,
      countP_take_flatMap g Q t h.2 (n - (g a).length)]
    simp only [List.map_cons, List.sum_cons, List.filter_cons, lt_irrefl, decide_false,
      Bool.false_eq_true, ite_false]
    have h0 : List.filter (fun a' => decide (a' < a)) t = [] := by
      rw [List.filter_eq_nil_iff]; intro b hb; have := h.1 b hb; simp; exact le_of_lt this
    rw [h0]
    simp only [List.map_nil, List.sum_nil, Nat.sub_zero]
    congr 1
    apply congrArg; apply List.map_congr_left; intro b hb
    have := h.1 b hb
    simp [this, Nat.sub_sub]

theorem take_min_len {β : Type} (l : List β) (m : ℕ) : l.take (min l.length m) = l.take m := by
  rcases le_total l.length m with h | h
  · rw [min_eq_left h, List.take_of_length_le (le_refl _), List.take_of_length_le h]
  · rw [min_eq_right h]

theorem mem_discK_as (X : QCtx) (Rl : List ℤ)
    (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
    (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ) (j : Fin X.JJ) (r u : ℕ) (a : ℤ)
    (ha : a ∈ discK X Rl runs dr j r u) : a ∈ X.as.toFinset := by
  unfold discK at ha
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at ha
  obtain ⟨k, i, ha⟩ := ha
  split_ifs at ha with h1
  · unfold discOne at ha
    split at ha
    · simp at ha
    · split_ifs at ha with h2
      · split at ha
        · rename_i ab hab
          rw [Finset.mem_singleton] at ha
          subst ha
          have hm := List.mem_of_getElem? hab
          unfold partPairs at hm
          simp only [List.mem_flatMap, List.mem_map, Finset.mem_sort] at hm
          obtain ⟨a', ha', b, _, hb⟩ := hm
          rw [← hb]
          unfold part at ha'
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and] at ha'
          obtain ⟨x, _, hx⟩ := ha'
          rw [← hx]; exact x.2
        · simp at ha
      · simp at ha
  · simp at ha

theorem abs_le_Mx (X : QCtx) (a : ℤ) (ha : a ∈ X.as.toFinset) : |a| ≤ (X.Mx : ℤ) := by
  have hb := X.hleg.as_bounded a (List.mem_toFinset.mp ha)
  unfold PolyBounded at hb
  unfold QCtx.Mx; push_cast; exact hb

theorem discK_full (X : QCtx) (Rl : List ℤ)
    (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
    (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ) (j : Fin X.JJ) (r : ℕ) :
    discK X Rl runs dr j r (X.KK * X.LL) = discovered X.bs.toFinset Rl.toFinset (toRun (runs j))
      (RecoveryStorage3SUM.Variant.invOf X.cfg X.as.length X.bs.toFinset Rl.toFinset runs dr j) r := by
  unfold discK discovered
  apply Finset.biUnion_congr rfl; intro k _
  apply Finset.biUnion_congr rfl; intro i _
  have hlt : (k : ℕ) * X.LL + i < X.KK * X.LL := by
    have h1 := k.2; have h2 := i.2
    calc (k : ℕ) * X.LL + i < (k : ℕ) * X.LL + X.LL := by omega
      _ = ((k : ℕ) + 1) * X.LL := by ring
      _ ≤ X.KK * X.LL := Nat.mul_le_mul_right _ h1
  rw [if_pos hlt]
  rfl

theorem range_map_getD (l : List ℤ) : (List.range l.length).map (fun t => l.getD t 0) = l := by
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

theorem bucket_eq (X : QCtx) (p r : ℕ) (a : ℤ) :
    bucket X.bs.toFinset p r a =
      (bucketIdx X p (residue p ((r : ℤ) - a))).map (fun t => (Bsort X).getD t 0) := by
  have hc : X.bs.toFinset.card = (Bsort X).length := by unfold Bsort; simp
  unfold bucketIdx
  rw [hc]
  have hf : List.filter (fun t => decide (residue p ((Bsort X).getD t 0) = residue p ((r : ℤ) - a)))
      (List.range (Bsort X).length) = List.filter
      ((fun b => decide (residue p b = residue p ((r : ℤ) - a))) ∘ (fun t => (Bsort X).getD t 0))
      (List.range (Bsort X).length) := rfl
  rw [hf, ← List.filter_map, range_map_getD]
  unfold bucket Bsort
  symm
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·))
  · exact (Finset.pairwise_sort _ _).filter _
  · exact Finset.pairwise_sort _ _
  · apply List.perm_of_nodup_nodup_toFinset_eq ((Finset.sort_nodup _ _).filter _)
      (Finset.sort_nodup _ _)
    rw [List.toFinset_filter, Finset.sort_toFinset, Finset.sort_toFinset]
    ext b; simp

section limA

variable (X : QCtx) (D : Finset ℤ) (p r : ℕ)

theorem sLE_eq (a : ℤ) (ha : a ∈ D) :
    sLE X D p r a = (∑ a' ∈ D.filter (· < a), cntA X p r a') + cntA X p r a := by
  unfold sLE
  have : D.filter (· ≤ a) = insert a (D.filter (· < a)) := by
    ext v; simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hv, hle⟩; rcases lt_or_eq_of_le hle with h | h
      · exact Or.inr ⟨hv, h⟩
      · exact Or.inl h
    · rintro (h | ⟨hv, h⟩)
      · subst h; exact ⟨ha, le_refl _⟩
      · exact ⟨hv, le_of_lt h⟩
  rw [this, Finset.sum_insert (by simp), add_comm]

theorem sLE_le_total (v : ℤ) : sLE X D p r v ≤ ∑ a ∈ D, cntA X p r a := by
  unfold sLE; exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

theorem limA_eq (ha : ∀ a ∈ D, |a| ≤ (X.Mx : ℤ)) (a : ℤ) (haD : a ∈ D) :
    limA X D p r a = min (cntA X p r a) (X.LL - ∑ a' ∈ D.filter (· < a), cntA X p r a') := by
  have hS := sLE_eq X D p r a haD
  unfold limA mStar
  by_cases h1 : (∑ a ∈ D, cntA X p r a) ≤ X.LL
  · have hA : aStar X D p r = (X.Mx : ℤ) + 1 := by unfold aStar; rw [if_pos h1]
    have hlt : a < aStar X D p r := by
      rw [hA]; have := ha a haD; have := le_abs_self a; linarith
    rw [if_pos hlt]
    have := sLE_le_total X D p r a
    omega
  · have hDne : D.Nonempty := by
      rcases D.eq_empty_or_nonempty with h | h
      · exfalso; apply h1; rw [h]; simp
      · exact h
    have hne : (D.filter fun v => X.LL ≤ sLE X D p r v).Nonempty := by
      refine ⟨D.max' hDne, ?_⟩
      rw [Finset.mem_filter]
      refine ⟨D.max'_mem hDne, ?_⟩
      have : sLE X D p r (D.max' hDne) = ∑ a ∈ D, cntA X p r a := by
        unfold sLE; congr 1; ext v; simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro hv; exact D.le_max' v hv
      omega
    set m := (D.filter fun v => X.LL ≤ sLE X D p r v).min' hne with hm
    have hA : aStar X D p r = m := by unfold aStar; rw [if_neg h1, dif_pos hne]
    have hmmem := (D.filter fun v => X.LL ≤ sLE X D p r v).min'_mem hne
    rw [← hm, Finset.mem_filter] at hmmem
    have hmin : ∀ v ∈ D, X.LL ≤ sLE X D p r v → m ≤ v := fun v hv hL =>
      Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hv, hL⟩)
    rw [hA]
    rcases lt_trichotomy a m with h | h | h
    · rw [if_pos h]
      have : sLE X D p r a < X.LL := by
        by_contra hc; push Not at hc; have := hmin a haD hc; exact absurd h (not_lt.mpr this)
      omega
    · rw [if_neg (by rw [h]; exact lt_irrefl _), if_pos h]
      rw [h]
      have hS' := sLE_eq X D p r m hmmem.1
      omega
    · rw [if_neg (not_lt.mpr (le_of_lt h)), if_neg (ne_of_gt h)]
      have hsub : D.filter (· ≤ m) ⊆ D.filter (· < a) := by
        intro v; simp only [Finset.mem_filter]; rintro ⟨hv, hle⟩; exact ⟨hv, lt_of_le_of_lt hle h⟩
      have h2 : sLE X D p r m ≤ ∑ a' ∈ D.filter (· < a), cntA X p r a' :=
        Finset.sum_le_sum_of_subset hsub
      omega

end limA

theorem card_filter_toFinset {β : Type} [DecidableEq β] (l : List β) (hl : l.Nodup) (P : β → Prop)
    [DecidablePred P] : (l.toFinset.filter P).card = l.countP (fun x => decide (P x)) := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hl.filter _),
    List.toFinset_filter]
  simp

theorem sort_lt (D : Finset ℤ) : (D.sort (· ≤ ·)).Pairwise (· < ·) :=
  ((Finset.pairwise_sort D (· ≤ ·)).and (Finset.sort_nodup D (· ≤ ·))).imp
    fun h => lt_of_le_of_ne h.1 h.2

theorem expansion_nodup (D : Finset ℤ) (f : ℤ → List ℤ) (hf : ∀ a, (f a).Nodup) :
    ((D.sort (· ≤ ·)).flatMap fun a => (f a).map fun b => (a, b)).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun a _ => (hf a).map (fun b b' h => by simpa using h), ?_⟩
  refine (sort_lt D).imp fun {a a'} h => ?_
  intro x hx hx'
  simp only [List.mem_map] at hx hx'
  obtain ⟨b, _, rfl⟩ := hx
  obtain ⟨b', _, hb'⟩ := hx'
  simp only [Prod.mk.injEq] at hb'
  exact absurd hb'.1 (ne_of_gt h)

end RS3_QT_tc

open RS3_QT_tc RecoveryStorage3SUM.QR MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR in
theorem solution (X : RecoveryStorage3SUM.QR.QCtx) (Rl : List ℤ)
    (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
    (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ) (hst : X.st = .ok Rl runs dr) (j : Fin X.JJ)
    (c : ℤ) : RecoveryStorage3SUM.QR.walkSum X Rl runs dr j c =
      RecoveryStorage3SUM.QR.cntT X Rl runs dr j c := by
  classical
  unfold RecoveryStorage3SUM.QR.walkSum RecoveryStorage3SUM.QR.cntT recoverOutput expansion
  rw [← discK_full]
  simp only [toRun]
  set p := (runs j).1
  set rr := residue p c
  set D := RecoveryStorage3SUM.QR.discK X Rl runs dr j rr (X.KK * X.LL)
  have hD : ∀ a ∈ D, |a| ≤ (X.Mx : ℤ) := fun a ha => abs_le_Mx X a (mem_discK_as X Rl runs dr j _ _ a ha)
  rw [Finset.filter_filter, card_filter_toFinset _
    ((expansion_nodup D (fun a => bucket X.bs.toFinset p rr a)
      (fun a => by unfold bucket; exact Finset.sort_nodup _ _)).sublist
      (List.take_sublist _ _)),
    countP_take_flatMap _ _ _ (sort_lt D),
    ← List.sum_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
  apply Finset.sum_congr rfl
  intro a ha
  have hlen : ∀ a', ((bucket X.bs.toFinset p rr a').map fun b => (a', b)).length = cntA X p rr a' := by
    intro a'; rw [List.length_map, bucket_eq, List.length_map]; rfl
  simp only [hlen]
  rw [← List.sum_toFinset _ ((Finset.sort_nodup _ _).filter _), List.toFinset_filter,
    Finset.sort_toFinset, limA_eq X D p rr hD a ha]
  rw [show cntA X p rr a = (bucketIdx X p (residue p ((rr : ℤ) - a))).length from rfl, take_min_len,
    bucket_eq, ← List.map_take, ← List.map_take, List.countP_map, List.countP_map]
  simp only [decide_eq_true_eq]
  apply List.countP_congr
  intro t _
  simp only [Function.comp]
  rw [decide_eq_true_iff, decide_eq_true_iff]
  simp only [PairOK, Finset.mem_product]
  tauto
