-- Prove2me | solution 1 for ColourCodeMWD.separated_observation
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-12-12T06:11:44.602359+00:00
-- url     : https://prove2.me/submissions/6c4fea7b-4a71-4bff-9e7a-22bff0b23778

import Mathlib
import Definitions.hex_8e.hex_f5.Def_ColourCodeMWD_Lattice

set_option autoImplicit false

open ColourCodeMWD
open QECDecodingHardness.AllThree

namespace P2MHole01_3218bd5f
theorem inVerts_false (u v : ℤ) (p : Point) :
    p ∈ triangleVertices (false, (u, v)) ↔
    p = (u, v) ∨ p = (u + 1, v) ∨ p = (u, v + 1) := by
  simp only [triangleVertices, if_neg (show false ≠ true from Bool.false_ne_true)]
  simp

theorem inVerts_true (u v : ℤ) (p : Point) :
    p ∈ triangleVertices (true, (u, v)) ↔
    p = (u + 1, v) ∨ p = (u, v + 1) ∨ p = (u + 1, v + 1) := by
  simp only [triangleVertices]
  simp

theorem solution (t : Triangle) (p q : Point) (hp : p ∈ triangleVertices t) (hq : q ∈ triangleVertices t)
  (hne : p ≠ q) : dualGraph.Adj p q := by
  simp only [dualGraph]
  unfold DualAdj
  cases t with
  | mk b pt =>
    cases b with
    | false =>
      rw [inVerts_false pt.1 pt.2] at hp hq
      rcases hp with rfl | rfl | rfl
      all_goals
        rcases hq with rfl | rfl | rfl
        <;> (try { contradiction })
        <;> ring_nf
        <;> simp [Prod.ext_iff]
    | true =>
      rw [inVerts_true pt.1 pt.2] at hp hq
      rcases hp with rfl | rfl | rfl
      all_goals
        rcases hq with rfl | rfl | rfl
        <;> (try { contradiction })
        <;> ring_nf
        <;> simp [Prod.ext_iff]
end P2MHole01_3218bd5f

/- Geometric core (Walters–Turner, arXiv:2603.04234v1, Observation, p. 3): any two distinct
vertices of an elementary triangle are adjacent in the dual triangular lattice. -/
-- riskiest
lemma triangle_pairwise_adj (t : Triangle) (p q : Point)
    (hp : p ∈ triangleVertices t) (hq : q ∈ triangleVertices t) (hne : p ≠ q) :
    dualGraph.Adj p q := by
  (first | exact P2MHole01_3218bd5f.solution t p q hp hq hne | (apply P2MHole01_3218bd5f.solution <;> assumption))

namespace P2MHole02_60aa5f14
theorem solution (E : Finset Triangle) (S : Finset Point) (hE : Generates E S) (p : Point) (hp : p ∈ S) :
  (1 : ℕ) ≤ incidenceCount E p := by
  simp only [Generates] at hE
  simp only [syndromeOf] at hE
  rw [← hE] at hp
  simp only [Finset.mem_filter] at hp
  have hodd : Odd (incidenceCount E p) := hp.2
  have h1 : 1 ≤ incidenceCount E p := by
    rcases hodd with ⟨k, hk⟩
    omega
  exact h1
end P2MHole02_60aa5f14

/- If `E` generates `S`, every defect `p ∈ S` lies in an odd (hence ≥ 1) number of triangles. -/
lemma defect_incidence_one_le (E : Finset Triangle) (S : Finset Point)
    (hE : Generates E S) (p : Point) (hp : p ∈ S) :
    1 ≤ incidenceCount E p := by
  (first | exact P2MHole02_60aa5f14.solution E S hE p hp | (apply P2MHole02_60aa5f14.solution <;> assumption))

namespace P2MHole03_29bc67a6
/-- Double-counting: both sides count the pairs `(a, b) ∈ A ×ˢ B` with `R a b`. -/
theorem count_pairs_left {α β} [DecidableEq α] [DecidableEq β] (A : Finset α) (B : Finset β)
    (R : α → β → Prop) [hR : DecidableRel R] :
    ∑ a ∈ A, (Finset.filter (fun b => R a b) B).card =
      (Finset.filter (fun ab : α × β => R ab.1 ab.2) (A ×ˢ B)).card := by
  calc
    ∑ a ∈ A, (Finset.filter (fun b => R a b) B).card
        = ∑ a ∈ A, ∑ b ∈ B, (if R a b then (1 : ℕ) else 0) := by
      simp [Finset.sum_boole, Nat.cast_id]
    _ = ∑ ab ∈ A ×ˢ B, (if R ab.1 ab.2 then (1 : ℕ) else 0) := by
      rw [Finset.sum_product]
    _ = (Finset.filter (fun ab : α × β => R ab.1 ab.2) (A ×ˢ B)).card := by
      simp [Finset.sum_boole, Nat.cast_id]

/-- `(A ×ˢ B)` is the image of `(B ×ˢ A)` under the swap of coordinates. -/
theorem prod_swap_image {α β} [DecidableEq α] [DecidableEq β] (A : Finset α) (B : Finset β) :
    A ×ˢ B = (B ×ˢ A).image (fun ba : β × α => (ba.2, ba.1)) := by
  apply Finset.ext
  intro p
  simp only [Finset.mem_product, Finset.mem_image]
  constructor
  · intro ⟨ha, hb⟩
    refine ⟨⟨p.2, p.1⟩, ⟨hb, ha⟩, rfl⟩
  · intro h
    obtain ⟨ba, hba, rfl⟩ := h
    rcases hba with ⟨hb, ha⟩
    exact ⟨ha, hb⟩

/-- The swap of coordinates is injective. -/
theorem prod_swap_injective {α β : Type*} :
    Function.Injective (fun ba : β × α => (ba.2, ba.1)) := by
  intro ba1 ba2 h
  rcases ba1 with ⟨t, p⟩
  rcases ba2 with ⟨t', p'⟩
  simp only [Prod.mk.injEq] at h ⊢
  exact ⟨h.2, h.1⟩

/-- `(U ∩ S).card = (S.filter (· ∈ U)).card`, i.e. the inter is just the filter with the factors swapped. -/
theorem inter_filter_card {S : Finset Point} (t : Triangle) :
    (triangleVertices t ∩ S).card = (Finset.filter (fun p : Point => p ∈ triangleVertices t) S).card := by
  rw [Finset.inter_comm]
  rfl

theorem solution (S : Finset Point) (E : Finset Triangle) :
  ∑ p ∈ S, incidenceCount E p = ∑ t ∈ E, (triangleVertices t ∩ S).card := by
  simp only [incidenceCount]
  have hL : ∑ p ∈ S, (Finset.filter (fun t => p ∈ triangleVertices t) E).card =
        (Finset.filter (fun pe : Point × Triangle => pe.1 ∈ triangleVertices pe.2) (S ×ˢ E)).card :=
    count_pairs_left S E (fun p t => p ∈ triangleVertices t)
  rw [hL, prod_swap_image, Finset.filter_image,
      Finset.card_image_of_injective _ prod_swap_injective]
  have h' : ∑ t ∈ E, (Finset.filter (fun p => p ∈ triangleVertices t) S).card =
        (Finset.filter (fun ts : Triangle × Point => ts.2 ∈ triangleVertices ts.1) (E ×ˢ S)).card :=
    count_pairs_left E S (fun t p => p ∈ triangleVertices t)
  have hR : ∑ t ∈ E, (triangleVertices t ∩ S).card =
        (Finset.filter (fun ts : Triangle × Point => ts.2 ∈ triangleVertices ts.1) (E ×ˢ S)).card := by
    rw [Finset.sum_congr rfl (fun t ht => inter_filter_card t), h']
  rw [hR]
end P2MHole03_29bc67a6

/- Double count of incidences `(p, t) : p ∈ S, p ∈ vertices t`, by defects and by errors. -/
lemma double_count (S : Finset Point) (E : Finset Triangle) :
    (∑ p ∈ S, incidenceCount E p) = ∑ t ∈ E, (triangleVertices t ∩ S).card := by
  (first | exact P2MHole03_29bc67a6.solution S E | (apply P2MHole03_29bc67a6.solution <;> assumption))

/- If two nonneg integer functions on `s` are pointwise ordered (`f ≤ g`) and their sums are
equal, they are equal everywhere on `s` (the sum of the nonneg differences is 0). -/
lemma sum_eq_sum_of_le {α : Type*} (s : Finset α) (f g : α → ℕ)
    (hle : ∀ p ∈ s, f p ≤ g p) (hsum : (∑ p ∈ s, f p) = ∑ p ∈ s, g p) :
    ∀ p ∈ s, f p = g p := by
  intro p hp
  apply le_antisymm
  · exact hle p hp
  · have hpoint : ∀ q ∈ s, g q = f q + (g q - f q) := fun q hq => (Nat.add_sub_of_le (hle q hq)).symm
    have hadd : ∑ q ∈ s, f q + ∑ q ∈ s, (g q - f q) = ∑ q ∈ s, f q := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun q hq => (hpoint q hq).symm), hsum]
    have hadd0 : ∑ q ∈ s, f q + ∑ q ∈ s, (g q - f q) = ∑ q ∈ s, f q + 0 := by
      rw [Nat.add_zero]
      exact hadd
    have hsum0 : ∑ q ∈ s, (g q - f q) = 0 := Nat.add_left_cancel hadd0
    have hzero : g p - f p = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).1 hsum0 p hp
    have h2 : f p + (g p - f p) = f p := by rw [hzero, Nat.add_zero]
    exact (Nat.add_sub_of_le (hle p hp)).symm.trans h2 |>.le

/- Walters–Turner, arXiv:2603.04234v1, Observation (Section IV A, PDF 3): exact covers of
separated syndromes, p. 3. Let `S` be a separated syndrome and `E` an error-set generating
`S`. Then (1) each error (every triangle) contains at most one defect of `S`; (2) `|E| ≥ |S|`; (3) if `E` is an
exact cover of `S`, every defect lies in exactly one error of `E` and every error of `E`
contains exactly one defect. -/
theorem solution (S : Finset Point) (E : Finset Triangle)
    (hS : IsSeparated S) (hE : Generates E S) :
    (∀ t : Triangle, (triangleVertices t ∩ S).card ≤ 1) ∧
    S.card ≤ E.card ∧
    (IsExactCover E S →
      (∀ p ∈ S, incidenceCount E p = 1) ∧ ∀ t ∈ E, (triangleVertices t ∩ S).card = 1) := by
  have part1 : ∀ t : Triangle, (triangleVertices t ∩ S).card ≤ 1 := by
    intro t
    refine Finset.card_le_one.mpr ?_
    intro p hp q hq
    by_contra hne
    have hpS : p ∈ S := (Finset.mem_inter.mp hp).2
    have hqS : q ∈ S := (Finset.mem_inter.mp hq).2
    have hadj : dualGraph.Adj p q :=
      triangle_pairwise_adj t p q (Finset.mem_inter.mp hp).1 (Finset.mem_inter.mp hq).1 hne
    exact (hS p hpS q hqS) hadj
  have hsum : (∑ p ∈ S, incidenceCount E p) = ∑ t ∈ E, (triangleVertices t ∩ S).card :=
    double_count S E
  have hlo : S.card ≤ ∑ p ∈ S, incidenceCount E p := by
    calc
      _ = ∑ p ∈ S, 1 := by simp [Finset.sum_const]
      _ ≤ ∑ p ∈ S, incidenceCount E p :=
        Finset.sum_le_sum (fun p hp => defect_incidence_one_le E S hE p hp)
  have hhi : ∑ t ∈ E, (triangleVertices t ∩ S).card ≤ E.card := by
    calc
      _ ≤ ∑ t ∈ E, 1 := Finset.sum_le_sum (fun t ht => part1 t)
      _ = E.card := by simp [Finset.sum_const]
  constructor
  · exact part1
  · constructor
    · have hmid : ∑ p ∈ S, incidenceCount E p ≤ ∑ t ∈ E, (triangleVertices t ∩ S).card := hsum.le
      linarith
    · intro hex
      have hEcard : E.card = S.card := hex.1
      have hmid : ∑ p ∈ S, incidenceCount E p ≤ ∑ t ∈ E, (triangleVertices t ∩ S).card := hsum.le
      have hAeq : ∑ p ∈ S, 1 = ∑ p ∈ S, incidenceCount E p := by
        calc
          _ = S.card := by simp [Finset.sum_const]
          _ = ∑ p ∈ S, incidenceCount E p := by linarith
      have hBeq : ∑ t ∈ E, (triangleVertices t ∩ S).card = ∑ t ∈ E, 1 := by
        have hsB : S.card ≤ ∑ t ∈ E, (triangleVertices t ∩ S).card := by linarith
        have hBs : ∑ t ∈ E, (triangleVertices t ∩ S).card ≤ S.card := by linarith
        rw [← (le_antisymm hsB hBs)]
        simp [Finset.sum_const]
        exact hEcard.symm
      refine ⟨?_, ?_⟩
      · refine fun p hp =>
          (sum_eq_sum_of_le S (fun _ => 1) (fun p => incidenceCount E p)
            (fun q hq => defect_incidence_one_le E S hE q hq) hAeq p hp).symm
      · exact sum_eq_sum_of_le E (fun t => (triangleVertices t ∩ S).card) (fun _ => 1)
          (fun t ht => part1 t) hBeq
