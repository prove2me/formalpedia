-- Prove2me | solution 1 for OnlineCRS.Matching.degree_bound
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-12-01T15:35:45.533661+00:00
-- url     : https://prove2.me/submissions/173622e1-36ae-4819-b169-792f57dbd4dd

import Mathlib
import Definitions.hex_80.hex_d4.Def_OnlineCRS_Matching_Model

open OnlineCRS OnlineCRS.Matching
open scoped Pointwise

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Membership in the scaled relaxation gives the scaling witness `y` explicitly:
`x ∈ b • P_G` is literally the existence of `y ∈ P_G` with `x = b • y` (definitionally). -/
lemma relax_witness (G : EdmondsMatching65.Polyhedron.Graph V E) (b : ℝ) (x : E → ℝ)
    (hx : x ∈ b • matchingRelax G) : ∃ y ∈ matchingRelax G, b • y = x := by
  exact hx

/-- Pointwise scalar multiplication on edge-weight functions: `(b • y) h = b * y h`. -/
lemma real_pointwise_apply (b : ℝ) (y : E → ℝ) (h : E) : (b • y) h = b * y h := by
  exact Real.ext_cauchy rfl

namespace P2MHole01_275901b3
theorem solution {V E : Type} [inst : Fintype V] [inst_1 : DecidableEq V] [inst_2 : Fintype E]
  [inst_3 : DecidableEq E] (G : EdmondsMatching65.Polyhedron.Graph V E) (b : ℝ) (x : E → ℝ) (u v : V)
  (hxd : ∑ h ∈ edgeStar G u, x h ≤ b) (g : E) (hg : G.ends g = s(u, v)) :
  ∑ h ∈ edgeStar G u \ {g}, x h ≤ b - x g := by
  classical
  have hmem : g ∈ edgeStar G u := by
    simp only [edgeStar, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff, hg]
    simp
  have hsub : {g} ⊆ edgeStar G u := by
    intro h hh
    rw [Finset.mem_singleton] at hh
    subst h
    exact hmem
  have hsum : ∑ h ∈ edgeStar G u \ {g}, x h + x g = ∑ h ∈ edgeStar G u, x h := by
    simpa [Finset.sum_singleton] using Finset.sum_sdiff hsub
  linarith [hsum, hxd]
end P2MHole01_275901b3

-- riskiest
/-- The star sum at an endpoint, with `g` removed: since `g` is incident to `u`
(`G.ends g = s(u, v)`), the degree constraint `∑_{δ(u)} x ≤ b` minus the `x g` term
bounds `∑_{δ(u) \ {g}} x` by `b - x g`. (Theorem 2.7, p. 14, first inequality.) -/
lemma star_excl_bound (G : EdmondsMatching65.Polyhedron.Graph V E) (b : ℝ) (x : E → ℝ)
    (u v : V) (hxd : ∑ h ∈ edgeStar G u, x h ≤ b) (g : E)
    (hg : G.ends g = s(u, v)) :
    (∑ h ∈ edgeStar G u \ {g}, x h) ≤ b - x g := by
  (first | exact P2MHole01_275901b3.solution G b x u v hxd g hg | (apply P2MHole01_275901b3.solution <;> assumption))

namespace P2MHole02_a1c59207
theorem solution {E : Type} [inst : Fintype E] [inst_1 : DecidableEq E] (A B : Finset E) (f : E → ℝ)
  (hf : ∀ a ∈ A ∪ B, (0 : ℝ) ≤ f a) : ∑ a ∈ A ∪ B, f a ≤ ∑ a ∈ A, f a + ∑ b ∈ B, f b := by
  calc
    (∑ a ∈ A ∪ B, f a)
      ≤ ∑ a ∈ A ∪ B, ((if a ∈ A then f a else 0) + (if a ∈ B then f a else 0)) := by
        apply Finset.sum_le_sum
        intro a ha
        rcases (Finset.mem_union.mp ha) with haA | haB
        · have hfa : 0 ≤ f a := hf a (Finset.mem_union.mpr (Or.inl haA))
          split_ifs with hA1 hB1 <;> nlinarith
        · have hfb : 0 ≤ f a := hf a (Finset.mem_union.mpr (Or.inr haB))
          split_ifs with hA2 hB2 <;> nlinarith
    _ = ∑ a ∈ A ∪ B, (if a ∈ A then f a else 0) + ∑ a ∈ A ∪ B, (if a ∈ B then f a else 0) := by
      rw [Finset.sum_add_distrib]
    _ = ∑ a ∈ A, f a + ∑ b ∈ B, f b := by
      have hsA : (A ∪ B).filter (fun a => a ∈ A) = A := by ext a; simp
      have h1 : ∑ a ∈ A ∪ B, (if a ∈ A then f a else 0) = ∑ a ∈ A, f a := by
        rw [← Finset.sum_filter (p := fun a => a ∈ A) f, hsA]
      have hsB : (A ∪ B).filter (fun a => a ∈ B) = B := by ext a; simp
      have h2 : ∑ a ∈ A ∪ B, (if a ∈ B then f a else 0) = ∑ b ∈ B, f b := by
        rw [← Finset.sum_filter (p := fun a => a ∈ B) f, hsB]
      rw [h1, h2]
end P2MHole02_a1c59207

/-- Sum over a union is bounded by the sum of the sums, for a nonnegative function:
`∑_{A ∪ B} f ≤ (∑_A f) + (∑_B f)` (overlap is counted twice, which only helps). -/
lemma union_sum_le (A B : Finset E) (f : E → ℝ) (hf : ∀ a ∈ A ∪ B, 0 ≤ f a) :
    (∑ a ∈ A ∪ B, f a) ≤ (∑ a ∈ A, f a) + (∑ b ∈ B, f b) := by
  (first | exact P2MHole02_a1c59207.solution A B f hf | (apply P2MHole02_a1c59207.solution <;> assumption))

/-- Proof of Theorem 2.7, pp. 13–14: the union of the two endpoint neighborhoods. -/
theorem solution {V E : Type} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (G : EdmondsMatching65.Polyhedron.Graph V E)
    (b : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (x : E → ℝ)
    (hx : x ∈ b • matchingRelax G) (g : E) (u v : V)
    (hg : G.ends g = s(u, v)) :
    ∑ h ∈ otherIncident G u v g, x h ≤ 2 * (b - x g) := by
  obtain ⟨y, hy, hxy⟩ := relax_witness G b x hx
  have hxn : ∀ h, 0 ≤ x h := by
    intro h
    rw [← hxy, real_pointwise_apply b y h]
    exact mul_nonneg hb0 (hy.1 h)
  have hpy : b • y = fun h => b * y h := by
    rw [Pi.smul_def]
    rfl
  have hxu : ∑ h ∈ edgeStar G u, x h ≤ b := by
    rw [← hxy, hpy, ← Finset.mul_sum]
    calc
      _ ≤ b * 1 := mul_le_mul_of_nonneg_left (hy.2 u) hb0
      _ = b := by rw [mul_one]
  have hxv : ∑ h ∈ edgeStar G v, x h ≤ b := by
    rw [← hxy, hpy, ← Finset.mul_sum]
    calc
      _ ≤ b * 1 := mul_le_mul_of_nonneg_left (hy.2 v) hb0
      _ = b := by rw [mul_one]
  have hg' : G.ends g = s(v, u) := by rw [hg, Sym2.eq_swap]
  have hu : ∑ h ∈ edgeStar G u \ {g}, x h ≤ b - x g :=
    star_excl_bound G b x u v hxu g hg
  have hv : ∑ h ∈ edgeStar G v \ {g}, x h ≤ b - x g :=
    star_excl_bound G b x v u hxv g hg'
  have hU : ∑ h ∈ (edgeStar G u \ {g}) ∪ (edgeStar G v \ {g}), x h ≤
      (∑ h ∈ edgeStar G u \ {g}, x h) + (∑ h ∈ edgeStar G v \ {g}, x h) :=
    union_sum_le (edgeStar G u \ {g}) (edgeStar G v \ {g}) x (fun a _ => hxn a)
  rw [otherIncident, Finset.union_sdiff_distrib]
  calc
    _ ≤ (∑ h ∈ edgeStar G u \ {g}, x h) + (∑ h ∈ edgeStar G v \ {g}, x h) := hU
    _ ≤ (b - x g) + (b - x g) := add_le_add hu hv
    _ = 2 * (b - x g) := by ring
