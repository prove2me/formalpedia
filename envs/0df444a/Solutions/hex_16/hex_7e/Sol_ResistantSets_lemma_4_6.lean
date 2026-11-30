-- Prove2me | solution 1 for ResistantSets.lemma_4_6
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T16:33:41.338993+00:00
-- url     : https://prove2.me/submissions/1beaab00-797d-431d-9c68-69f84fa0209b

import Mathlib
import Definitions.hex_18.hex_c0.Def_ResistantSets_twist
import Definitions.hex_95.hex_c9.Def_ResistantSets_IsResistant
import Definitions.hex_a2.hex_bc.Def_ResistantSets_IsHypercube

/-!
Informal proof. Let L be the last coordinate; every point of S has x_L = 1.
* If X_L = 0, every point of S △ X has coordinate L equal to 1, so two distinct minimal points
  would share L; resistance forbids this, so S △ X has at most one minimal point.
* Span closure: let a, b ∈ S and z agree with a wherever a and b agree. Put X = z △ e_L
  (X_L = 0). The minimal points below a △ X and b △ X coincide, and (a △ X) ∧ (b △ X) ≤ e_L,
  so that minimal point is e_L, i.e. e_L △ X = z ∈ S.
* Face: fix a ∈ S and let I be the coordinates on which all of S agrees with a. For z with
  z = a on I, induct on the distance from some c ∈ S to z: for j with c_j ≠ z_j, j ∉ I, so a
  or a witness for j ∉ I differs from c at j, and span closure puts c △ e_j in S.
-/

namespace ResistantSets.Common
open ResistantSets

theorem rs_mem_twist {n : ℕ} (S : Finset (Fin n → Bool)) (x y : Fin n → Bool) :
    y ∈ twist S x ↔ vxor y x ∈ S := by
  unfold twist
  constructor
  · intro h
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
    have : vxor (vxor z x) x = z := by funext j; simp [vxor]
    rwa [this]
  · intro h
    exact Finset.mem_image.2 ⟨vxor y x, h, by funext j; simp [vxor]⟩

@[simp] theorem rs_vxor_apply {n : ℕ} (x y : Fin n → Bool) (j : Fin n) :
    vxor x y j = xor (x j) (y j) := rfl

@[simp] theorem rs_unitVec_apply {n : ℕ} (i j : Fin n) : unitVec i j = decide (j = i) := rfl

@[simp] theorem rs_vxor_vxor_cancel {n : ℕ} (x y : Fin n → Bool) : vxor (vxor x y) y = x := by
  funext j; simp

theorem rs_le_iff {n : ℕ} (c a : Fin n → Bool) : c ≤ a ↔ ∀ i, c i = true → a i = true := by
  simp only [Pi.le_def, Bool.le_iff_imp]

theorem rs_isMinimalPoint_iff {n : ℕ} (T : Finset (Fin n → Bool)) (a : Fin n → Bool) :
    IsMinimalPoint T a ↔ Minimal (· ∈ T) a := by
  unfold IsMinimalPoint
  constructor
  · rintro ⟨ha, h⟩
    exact ⟨ha, fun c hc hca => (h c hc ((rs_le_iff c a).1 hca)).ge⟩
  · rintro ⟨ha, h⟩
    exact ⟨ha, fun c hc hca => le_antisymm ((rs_le_iff c a).2 hca) (h hc ((rs_le_iff c a).2 hca))⟩

theorem rs_exists_minimalPoint_le {n : ℕ} (T : Finset (Fin n → Bool)) (a : Fin n → Bool)
    (ha : a ∈ T) : ∃ b, IsMinimalPoint T b ∧ ∀ i, b i = true → a i = true := by
  obtain ⟨b, hba, hb⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ T) a ha
  exact ⟨b, (rs_isMinimalPoint_iff T b).2 hb, (rs_le_iff b a).1 hba⟩

/-- If all points of `S △ X` share a true coordinate, `S △ X` has at most one minimal point. -/
theorem rs_minimalPoint_unique_of_common {n : ℕ} (S : Finset (Fin n → Bool))
    (hS : IsResistant S) (X : Fin n → Bool) (L : Fin n)
    (hL : ∀ p ∈ twist S X, p L = true) (a b : Fin n → Bool)
    (ha : IsMinimalPoint (twist S X) a) (hb : IsMinimalPoint (twist S X) b) : a = b := by
  by_contra h
  exact hS X a b ha hb h L ⟨hL a ha.1, hL b hb.1⟩

/-- Span closure: if every point of a resistant `S` has coordinate `L` true, then with
`a, b ∈ S`, every `z` agreeing with `a` wherever `a` and `b` agree is in `S`. -/
theorem rs_span_closed {n : ℕ} (S : Finset (Fin n → Bool)) (hS : IsResistant S) (L : Fin n)
    (hSL : ∀ s ∈ S, s L = true) (a b : Fin n → Bool) (ha : a ∈ S) (hb : b ∈ S)
    (z : Fin n → Bool) (hz : ∀ i, a i = b i → z i = a i) : z ∈ S := by
  have hzL : z L = true := by rw [hz L (by rw [hSL a ha, hSL b hb])]; exact hSL a ha
  set X := vxor z (unitVec L) with hX
  have hL : ∀ p ∈ twist S X, p L = true := by
    intro p hp
    have := hSL _ ((rs_mem_twist S X p).1 hp)
    simpa [X, hzL] using this
  have haT : vxor a X ∈ twist S X := (rs_mem_twist S X _).2 (by simpa using ha)
  have hbT : vxor b X ∈ twist S X := (rs_mem_twist S X _).2 (by simpa using hb)
  obtain ⟨m, hm, hma⟩ := rs_exists_minimalPoint_le _ _ haT
  obtain ⟨m', hm', hmb⟩ := rs_exists_minimalPoint_le _ _ hbT
  have hmm := rs_minimalPoint_unique_of_common S hS X L hL m m' hm hm'
  subst hmm
  have hme : m = unitVec L := by
    funext i
    by_cases hi : i = L
    · subst hi; simp [hL m hm.1]
    · simp only [rs_unitVec_apply, hi, decide_false]
      by_contra hc
      have h1 := hma i (by simpa using hc)
      have h2 := hmb i (by simpa using hc)
      have h3 := hz i
      simp only [X, rs_vxor_apply, rs_unitVec_apply, hi, decide_false, Bool.xor_false] at h1 h2
      revert h1 h2 h3
      cases a i <;> cases b i <;> cases z i <;> simp
  have := (rs_mem_twist S X m).1 hm.1
  rw [hme] at this
  convert this using 1
  funext i; simp only [X, rs_vxor_apply]
  generalize unitVec L i = d; cases d <;> cases z i <;> rfl

end ResistantSets.Common

open ResistantSets ResistantSets.Common

theorem solution {n : ℕ} (hn : 1 ≤ n) (S : Finset (Fin n → Bool)) (hS : IsResistant S)
    (h0 : S.filter (fun x => x (lastCoord n (by omega)) = false) = ∅) :
    IsHypercube S := by
  set L := lastCoord n (by omega)
  have hSL : ∀ s ∈ S, s L = true := by
    intro s hs
    by_contra h
    have : s ∈ S.filter (fun x => x L = false) := Finset.mem_filter.2 ⟨hs, by simpa using h⟩
    rw [h0] at this
    simp at this
  rcases S.eq_empty_or_nonempty with hE | ⟨a, ha⟩
  · exact Or.inl hE
  right
  refine ⟨Finset.univ.filter (fun i => ∀ s ∈ S, s i = a i), a, fun x => ⟨?_, ?_⟩⟩
  · intro hx i hi
    exact (Finset.mem_filter.1 hi).2 x hx
  · intro hx
    have key : ∀ k : ℕ, ∀ c ∈ S, (Finset.univ.filter (fun i => c i ≠ x i)).card = k → x ∈ S := by
      intro k
      induction k with
      | zero =>
        intro c hc hk
        have : c = x := by
          funext i
          by_contra h
          have : i ∈ Finset.univ.filter (fun i => c i ≠ x i) := by simp [h]
          rw [Finset.card_eq_zero.1 hk] at this
          simp at this
        exact this ▸ hc
      | succ k ih =>
        intro c hc hk
        obtain ⟨j, hj⟩ := Finset.card_pos.1 (by omega : 0 < (Finset.univ.filter (fun i => c i ≠ x i)).card)
        have hj' : c j ≠ x j := (Finset.mem_filter.1 hj).2
        have hjI : ∃ t ∈ S, t j ≠ c j := by
          by_cases hca : c j = a j
          · by_contra hno
            push Not at hno
            apply hj'
            rw [hca]
            exact (hx j (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun s hs => (hno s hs).trans hca⟩)).symm
          · exact ⟨a, ha, fun h => hca h.symm⟩
        obtain ⟨t, ht, htc⟩ := hjI
        have hc' : vxor c (unitVec j) ∈ S := by
          refine rs_span_closed S hS L hSL c t hc ht _ (fun i hi => ?_)
          by_cases hij : i = j
          · subst hij; exact absurd hi.symm htc
          · simp [hij]
        refine ih _ hc' ?_
        have : Finset.univ.filter (fun i => c i ≠ x i) =
            insert j (Finset.univ.filter (fun i => vxor c (unitVec j) i ≠ x i)) := by
          ext i
          rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_filter]
          by_cases hij : i = j
          · subst hij; simp [hj']
          · simp [hij]
        rw [this, Finset.card_insert_of_notMem] at hk
        · omega
        · rw [Finset.mem_filter]
          simp only [rs_vxor_apply, rs_unitVec_apply, decide_true]
          revert hj'; cases c j <;> cases x j <;> simp
    exact key _ a ha rfl
