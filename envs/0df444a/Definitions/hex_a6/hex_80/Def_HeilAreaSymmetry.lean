-- Prove2me | Definitions.hex_a6.hex_80.Def_HeilAreaSymmetry
-- name    : HeilAreaSymmetry
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T14:30:59.936625+00:00
-- url     : https://prove2.me/theorems/a680346c-ba24-5a99-84bd-6e174da280c7
-- title:
--   Heilbronn Giraudin module AreaSymmetry
-- statement:
--   Module `AreaSymmetry` of the Giraudin Heilbronn family construction (six-level digit design, lift box division by $r^3$), as part of the Heilbronn family theorem upload. Definitions and proved lemmas from mvp593/math heilbronn-triangle, retargeted to Lean v4.33.1 with minimal drift fixes documented in the branch.
-- source:
--   mvp593/math heilbronn-triangle/Submission/AreaSymmetry.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1 (ite/dite renames, prod_le_prod, isClosed_of_discrete, convert fixes).

import Definitions.hex_2f.hex_13.Def_HeilHeilbronnStatement
import Definitions.hex_f4.hex_0e.Def_HeilGiraudinAlteration


/-! Algebraic symmetries of the normalized Euclidean triangle area. -/
namespace Heilbronn.Giraudin

/-- Triangle area is invariant under cyclic permutation of its vertices. -/
theorem triangleArea_cyclic (p q r : OAI.Problem355.Point) :
    OAI.Problem355.triangleArea p q r = OAI.Problem355.triangleArea q r p := by
  unfold OAI.Problem355.triangleArea
  congr 1
  ring_nf

/-- Swapping the last two vertices only changes the sign of the oriented
area, so it leaves the absolute triangle area unchanged. -/
theorem triangleArea_swap_last (p q r : OAI.Problem355.Point) :
    OAI.Problem355.triangleArea p q r = OAI.Problem355.triangleArea p r q := by
  unfold OAI.Problem355.triangleArea
  have h :
      (r.1 - p.1) * (q.2 - p.2) - (r.2 - p.2) * (q.1 - p.1) =
        -((q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)) := by ring
  rw [h, abs_neg]

#print axioms Heilbronn.Giraudin.triangleArea_cyclic
#print axioms Heilbronn.Giraudin.triangleArea_swap_last

/-- On a fixed three-element edge, the existential bad-triple predicate is
exactly the small-area event for any chosen ordering of its vertices. -/
theorem badTripleEdges_area_iff {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (f : ι → OAI.Problem355.Point) (e : Finset ι)
    (i j k : ι) (δ : ℝ)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (he : e = {i, j, k}) (hsub : e ⊆ S) :
    e ∈ Heilbronn.Giraudin.Alteration.badTripleEdges S f
      (fun a b c => OAI.Problem355.triangleArea a b c < δ) ↔
      OAI.Problem355.triangleArea (f i) (f j) (f k) < δ := by
  classical
  constructor
  · intro hmem
    rcases (Finset.mem_filter.mp hmem).2 with
      ⟨a, ha, b, hb, c, hc, hab, hac, hbc, harea⟩
    have ha' : a = i ∨ a = j ∨ a = k := by simpa [he] using ha
    have hb' : b = i ∨ b = j ∨ b = k := by simpa [he] using hb
    have hc' : c = i ∨ c = j ∨ c = k := by simpa [he] using hc
    rcases ha' with rfl | rfl | rfl <;>
      rcases hb' with rfl | rfl | rfl <;>
      rcases hc' with rfl | rfl | rfl <;>
      simp_all [triangleArea_cyclic, triangleArea_swap_last]
  · intro harea
    have hi : i ∈ S := hsub (by simp [he])
    have hj : j ∈ S := hsub (by simp [he])
    have hk : k ∈ S := hsub (by simp [he])
    have hm := Heilbronn.Giraudin.Alteration.triple_mem_badTripleEdges
      S f (fun a b c => OAI.Problem355.triangleArea a b c < δ)
      hi hj hk hij hik hjk harea
    simpa [he] using hm

#print axioms Heilbronn.Giraudin.badTripleEdges_area_iff

/-- A distinct-output bad edge implies the corresponding fixed ordering has
small area and three distinct projected values. -/
theorem badTripleEdges_distinct_area_iff {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (f : ι → OAI.Problem355.Point) (e : Finset ι)
    (i j k : ι) (δ : ℝ)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (he : e = {i, j, k}) (hsub : e ⊆ S) :
    e ∈ Heilbronn.Giraudin.Alteration.badTripleEdges S f
      (fun a b c => OAI.Problem355.triangleArea a b c < δ ∧
        a ≠ b ∧ a ≠ c ∧ b ≠ c) ↔
      OAI.Problem355.triangleArea (f i) (f j) (f k) < δ ∧
        f i ≠ f j ∧ f i ≠ f k ∧ f j ≠ f k := by
  classical
  constructor
  · intro hmem
    rcases (Heilbronn.Giraudin.Alteration.mem_badTripleEdges_iff
      S f (fun a b c => OAI.Problem355.triangleArea a b c < δ ∧
        a ≠ b ∧ a ≠ c ∧ b ≠ c) e).mp hmem with
      ⟨hecard, a, ha, b, hb, c, hc, hab, hac, hbc, hcond⟩
    have hsub' : e ⊆ S := (Finset.mem_powersetCard.mp hecard).1
    have haS := hsub' ha
    have hbS := hsub' hb
    have hcS := hsub' hc
    have hareaOnly := Heilbronn.Giraudin.Alteration.triple_mem_badTripleEdges
      S f (fun x y z => OAI.Problem355.triangleArea x y z < δ)
      haS hbS hcS hab hac hbc hcond.1
    have hABCsub : ({a, b, c} : Finset ι) ⊆ e := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hABCcard : ({a, b, c} : Finset ι).card = 3 :=
      Finset.card_triple_eq_three_iff.mpr ⟨hab, hac, hbc⟩
    have hEcard : e.card = 3 := (Finset.mem_powersetCard.mp hecard).2
    have hABC : ({a, b, c} : Finset ι) = e :=
      Finset.eq_of_subset_of_card_le hABCsub (by omega)
    have hareaOnlyE : e ∈ Heilbronn.Giraudin.Alteration.badTripleEdges S f
        (fun x y z => OAI.Problem355.triangleArea x y z < δ) := hABC ▸ hareaOnly
    have harea := (badTripleEdges_area_iff S f e i j k δ
      hij hik hjk he hsub).mp hareaOnlyE
    have himg : (({a, b, c} : Finset ι).image f).card = 3 := by
      simpa only [Finset.image_insert, Finset.image_singleton] using
        (Finset.card_triple_eq_three_iff.mpr
          ⟨hcond.2.1, hcond.2.2.1, hcond.2.2.2⟩)
    have himagecard : (e.image f).card = e.card := by
      rw [← hABC, hABCcard]
      exact himg
    have hinj := Finset.card_image_iff.mp himagecard
    have hi : i ∈ e := he.symm ▸ (by simp : i ∈ ({i, j, k} : Finset ι))
    have hj : j ∈ e := he.symm ▸ (by simp : j ∈ ({i, j, k} : Finset ι))
    have hk : k ∈ e := he.symm ▸ (by simp : k ∈ ({i, j, k} : Finset ι))
    exact ⟨harea,
      fun h => hij (hinj hi hj h),
      fun h => hik (hinj hi hk h),
      fun h => hjk (hinj hj hk h)⟩
  · rintro ⟨harea, hfi, hfk, hjk'⟩
    have hi : i ∈ S := hsub (by simp [he])
    have hj : j ∈ S := hsub (by simp [he])
    have hk : k ∈ S := hsub (by simp [he])
    have hm := Heilbronn.Giraudin.Alteration.triple_mem_badTripleEdges
      S f (fun a b c => OAI.Problem355.triangleArea a b c < δ ∧
        a ≠ b ∧ a ≠ c ∧ b ≠ c)
      hi hj hk hij hik hjk ⟨harea, hfi, hfk, hjk'⟩
    simpa [he] using hm

#print axioms Heilbronn.Giraudin.badTripleEdges_distinct_area_iff

/-- The marginal of a bad three-index edge is bounded by the marginal for a
fixed ordering of that edge's vertices. -/
theorem badTriple_edge_probability_le {Ω ι : Type*} [DecidableEq ι]
    (outcomes : Finset Ω) (weight : Ω → ℝ) (S : Finset ι)
    (f : Ω → ι → OAI.Problem355.Point) (e : Finset ι) (δ q : ℝ)
    (he : e ∈ S.powersetCard 3)
    (hcoord : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i ≠ j → i ≠ k → j ≠ k →
      (∑ ω ∈ outcomes,
        if OAI.Problem355.triangleArea (f ω i) (f ω j) (f ω k) < δ
          then weight ω else 0) ≤ q) :
    (∑ ω ∈ outcomes,
      if e ∈ Heilbronn.Giraudin.Alteration.badTripleEdges S (f ω)
        (fun a b c => OAI.Problem355.triangleArea a b c < δ)
        then weight ω else 0) ≤ q := by
  classical
  obtain ⟨i, j, k, hij, hik, hjk, heq⟩ :=
    Finset.card_eq_three.mp (Finset.mem_powersetCard.mp he).2
  have hi : i ∈ S := (Finset.mem_powersetCard.mp he).1 (by simp [heq])
  have hj : j ∈ S := (Finset.mem_powersetCard.mp he).1 (by simp [heq])
  have hk : k ∈ S := (Finset.mem_powersetCard.mp he).1 (by simp [heq])
  have hsub : ({i, j, k} : Finset ι) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hi
    · exact hj
    · exact hk
  have hevent (ω : Ω) :
      {i, j, k} ∈ Heilbronn.Giraudin.Alteration.badTripleEdges S (f ω)
        (fun a b c => OAI.Problem355.triangleArea a b c < δ) ↔
      OAI.Problem355.triangleArea (f ω i) (f ω j) (f ω k) < δ :=
    badTripleEdges_area_iff S (f ω) {i, j, k} i j k δ hij hik hjk rfl hsub
  simpa only [heq, hevent] using hcoord i hi j hj k hk hij hik hjk

#print axioms Heilbronn.Giraudin.badTriple_edge_probability_le

/-- The distinct-output bad-edge marginal is bounded by the fixed-order
coordinate marginal, with no collision correction term. -/
theorem badTriple_edge_probability_le_distinct {Ω ι : Type*} [DecidableEq ι]
    (outcomes : Finset Ω) (weight : Ω → ℝ) (S : Finset ι)
    (f : Ω → ι → OAI.Problem355.Point) (e : Finset ι) (δ q : ℝ)
    (he : e ∈ S.powersetCard 3)
    (hcoord : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i ≠ j → i ≠ k → j ≠ k →
      (∑ ω ∈ outcomes,
        if OAI.Problem355.triangleArea (f ω i) (f ω j) (f ω k) < δ ∧
            f ω i ≠ f ω j ∧ f ω i ≠ f ω k ∧ f ω j ≠ f ω k
          then weight ω else 0) ≤ q) :
    (∑ ω ∈ outcomes,
      if e ∈ Heilbronn.Giraudin.Alteration.badTripleEdges S (f ω)
        (fun a b c => OAI.Problem355.triangleArea a b c < δ ∧
          a ≠ b ∧ a ≠ c ∧ b ≠ c)
        then weight ω else 0) ≤ q := by
  classical
  obtain ⟨i, j, k, hij, hik, hjk, heq⟩ :=
    Finset.card_eq_three.mp (Finset.mem_powersetCard.mp he).2
  have hi : i ∈ S := (Finset.mem_powersetCard.mp he).1 (by simp [heq])
  have hj : j ∈ S := (Finset.mem_powersetCard.mp he).1 (by simp [heq])
  have hk : k ∈ S := (Finset.mem_powersetCard.mp he).1 (by simp [heq])
  have hsub : ({i, j, k} : Finset ι) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hi
    · exact hj
    · exact hk
  have hevent (ω : Ω) :
      {i, j, k} ∈ Heilbronn.Giraudin.Alteration.badTripleEdges S (f ω)
        (fun a b c => OAI.Problem355.triangleArea a b c < δ ∧
          a ≠ b ∧ a ≠ c ∧ b ≠ c) ↔
      OAI.Problem355.triangleArea (f ω i) (f ω j) (f ω k) < δ ∧
        f ω i ≠ f ω j ∧ f ω i ≠ f ω k ∧ f ω j ≠ f ω k :=
    badTripleEdges_distinct_area_iff S (f ω) {i, j, k} i j k δ
      hij hik hjk rfl hsub
  simpa only [heq, hevent] using hcoord i hi j hj k hk hij hik hjk

#print axioms Heilbronn.Giraudin.badTriple_edge_probability_le_distinct

end Heilbronn.Giraudin


