-- Prove2me | solution 1 for PvsNP.card_le_of_boolean_moment_rule
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T10:16:26.715046+00:00
-- url     : https://prove2.me/submissions/7a39d3b0-284d-4f3e-be0e-7a000efa5c02

import Mathlib

set_option autoImplicit false

namespace ExtensionMomentProof

open Matrix

variable {I F : Type} [DecidableEq I] [Field F]

private theorem subset_incidence_isUnit (family : Finset (Finset I)) :
    IsUnit (Matrix.of (fun s t : ↥family => if t.val ⊆ s.val then (1 : F) else 0)) := by
  classical
  let Z : Matrix ↥family ↥family F := Matrix.of (fun s t =>
    if t.val ⊆ s.val then 1 else 0)
  change IsUnit Z
  apply Matrix.mulVec_injective_iff_isUnit.mp
  have injective : Function.Injective Z.mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro f null
    have vanishes (s : Finset I) : ∀ hs : s ∈ family, f ⟨s, hs⟩ = 0 := by
      refine Finset.strongInductionOn s ?_
      intro s ih hs
      let a : ↥family := ⟨s, hs⟩
      have row := congrFun null a
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at row
      rw [Finset.sum_eq_single a] at row
      · simpa [Z] using row
      · intro t _ different
        by_cases within : t.val ⊆ s
        · have proper : t.val ⊂ s := Finset.ssubset_iff_subset_ne.mpr
            ⟨within, fun same => different (Subtype.ext same)⟩
          change Z a t * f t = 0
          rw [show f t = 0 from ih t.val proper t.property, mul_zero]
        · change (if t.val ⊆ s then (1 : F) else 0) * f t = 0
          rw [if_neg within, zero_mul]
      · simp
    funext s
    exact vanishes s.val s.property
  exact injective

/-- Weighted subset intersections give a nonsingular matrix on any
downward-closed family, provided every coordinate weight differs from one. -/
theorem intersection_moment_isUnit (family : Finset (Finset I))
    (downward : ∀ s ∈ family, ∀ t ⊆ s, t ∈ family)
    (a : I → F) (nonunit : ∀ i, a i ≠ 1) :
    IsUnit (Matrix.of (fun s t : ↥family => ∏ i ∈ s.val ∩ t.val, a i)) := by
  classical
  let Z : Matrix ↥family ↥family F := Matrix.of (fun s t =>
    if t.val ⊆ s.val then 1 else 0)
  let weight (s : Finset I) : F := ∏ i ∈ s, (a i - 1)
  let D : Matrix ↥family ↥family F := Matrix.diagonal (fun s => weight s.val)
  have unitZ : IsUnit Z := subset_incidence_isUnit family
  have unitD : IsUnit D := by
    apply Matrix.isUnit_diagonal.mpr
    apply Pi.isUnit_iff.mpr
    intro s
    apply isUnit_iff_ne_zero.mpr
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => sub_ne_zero.mpr (nonunit i))
  have factor :
      Matrix.of (fun s t : ↥family => ∏ i ∈ s.val ∩ t.val, a i) = Z * D * Zᵀ := by
    ext s t
    have expand : (∏ i ∈ s.val ∩ t.val, a i) =
        ∑ u ∈ (s.val ∩ t.val).powerset, weight u := by
      simpa [weight] using Finset.prod_add (fun i => a i - 1)
        (fun _ => (1 : F)) (s.val ∩ t.val)
    rw [Matrix.of_apply, expand, Matrix.mul_apply]
    simp only [D, Matrix.mul_diagonal, Matrix.transpose_apply, Z, Matrix.of_apply]
    have term (u : ↥family) :
        (if u.val ⊆ s.val then (1 : F) else 0) * weight u.val *
            (if u.val ⊆ t.val then (1 : F) else 0) =
          if u.val ∈ (s.val ∩ t.val).powerset then weight u.val else 0 := by
      simp only [Finset.mem_powerset, Finset.subset_inter_iff]
      split_ifs <;> simp_all
    simp_rw [term]
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun u _ => u.val) ?_ ?_ ?_ ?_
    · intro u mem
      exact (Finset.mem_filter.mp mem).2
    · intro u _ v _ same
      exact Subtype.ext same
    · intro u mem
      have sub := Finset.mem_powerset.mp mem
      have inh := downward s.val s.property u (sub.trans Finset.inter_subset_left)
      exact ⟨⟨u, inh⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem⟩, rfl⟩
    · intro u _
      rfl
  rw [factor]
  exact (unitZ.mul unitD).mul ((Matrix.isUnit_transpose (A := Z)).mpr unitZ)

/-- Non-Boolean extension coordinates give a nonsingular union-moment
matrix on every downward-closed family of squarefree monomials. -/
theorem union_moment_isUnit (family : Finset (Finset I))
    (downward : ∀ s ∈ family, ∀ t ⊆ s, t ∈ family)
    (a : I → F) (notZero : ∀ i, a i ≠ 0) (notOne : ∀ i, a i ≠ 1) :
    IsUnit (Matrix.of (fun s t : ↥family => ∏ i ∈ s.val ∪ t.val, a i)) := by
  classical
  let weight (s : ↥family) : F := ∏ i ∈ s.val, a i
  let D := Matrix.diagonal weight
  let K : Matrix ↥family ↥family F :=
    Matrix.of (fun s t => ∏ i ∈ s.val ∩ t.val, (a i)⁻¹)
  have unitD : IsUnit D := by
    apply Matrix.isUnit_diagonal.mpr
    apply Pi.isUnit_iff.mpr
    intro s
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun i _ => notZero i))
  have unitK : IsUnit K := intersection_moment_isUnit family downward
    (fun i => (a i)⁻¹) (fun i h => notOne i (inv_eq_one.mp h))
  have factor :
      Matrix.of (fun s t : ↥family => ∏ i ∈ s.val ∪ t.val, a i) = D * K * D := by
    ext s t
    simp only [D, Matrix.mul_diagonal, Matrix.diagonal_mul, K, Matrix.of_apply, weight]
    rw [Finset.prod_inv_distrib]
    have identity : (∏ i ∈ s.val ∪ t.val, a i) * (∏ i ∈ s.val ∩ t.val, a i) =
        (∏ i ∈ s.val, a i) * (∏ i ∈ t.val, a i) := Finset.prod_union_inter
    calc
      _ = ((∏ i ∈ s.val ∪ t.val, a i) * (∏ i ∈ s.val ∩ t.val, a i)) *
          (∏ i ∈ s.val ∩ t.val, a i)⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ (Finset.prod_ne_zero_iff.mpr (fun i _ => notZero i)), mul_one]
      _ = _ := by rw [identity]; ac_rfl
  rw [factor]
  exact (unitD.mul unitK).mul unitD

/-- Evaluation of a squarefree monomial at a Boolean point. -/
noncomputable def boolMonomial (b : I → Bool) (s : Finset I) : F :=
  if ∀ i ∈ s, b i = true then 1 else 0

private theorem boolMonomial_union (b : I → Bool) (s t : Finset I) :
    boolMonomial (F := F) b (s ∪ t) = boolMonomial b s * boolMonomial b t := by
  classical
  have both : (∀ i ∈ s ∪ t, b i = true) ↔
      (∀ i ∈ s, b i = true) ∧ (∀ i ∈ t, b i = true) := by
    simp only [Finset.mem_union]
    constructor
    · intro h
      exact ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩
    · rintro ⟨left, right⟩ i (hi | hi)
      · exact left i hi
      · exact right i hi
  simp only [boolMonomial, both]
  split_ifs <;> simp_all

/-- A weighted Boolean evaluation rule that reproduces the union
moments of a non-Boolean point uses at least one query per basis element. -/
theorem card_le_of_boolean_moment_rule {Query : Type} [Fintype Query]
    (family : Finset (Finset I)) (downward : ∀ s ∈ family, ∀ t ⊆ s, t ∈ family)
    (a : I → F) (notZero : ∀ i, a i ≠ 0) (notOne : ∀ i, a i ≠ 1)
    (b : Query → I → Bool) (w : Query → F)
    (rep : ∀ s t : ↥family, (∏ i ∈ s.val ∪ t.val, a i) =
      ∑ q, w q * boolMonomial (b q) (s.val ∪ t.val)) :
    family.card ≤ Fintype.card Query := by
  classical
  let M : Matrix ↥family ↥family F :=
    Matrix.of (fun s t => ∏ i ∈ s.val ∪ t.val, a i)
  let L : Matrix ↥family Query F :=
    Matrix.of (fun s q => w q * boolMonomial (b q) s.val)
  let R : Matrix Query ↥family F :=
    Matrix.of (fun q t => boolMonomial (b q) t.val)
  have factor : M = L * R := by
    ext s t
    simp only [M, Matrix.of_apply, rep, Matrix.mul_apply, L, R]
    simp_rw [boolMonomial_union, mul_assoc]
  obtain ⟨unitM, hunitM⟩ : IsUnit M := union_moment_isUnit family downward a notZero notOne
  calc
    family.card = Fintype.card (↥family) := (Fintype.card_coe family).symm
    _ = M.rank := by rw [← hunitM, Matrix.rank_unit]
    _ ≤ L.rank := factor ▸ Matrix.rank_mul_le_left L R
    _ ≤ Fintype.card Query := Matrix.rank_le_card_width L

end ExtensionMomentProof

theorem solution {I F : Type} [DecidableEq I] [Field F] {Query : Type} [Fintype Query]
    (family : Finset (Finset I)) (downward : ∀ s ∈ family, ∀ t ⊆ s, t ∈ family)
    (a : I → F) (notZero : ∀ i, a i ≠ 0) (notOne : ∀ i, a i ≠ 1)
    (b : Query → I → Bool) (w : Query → F)
    (rep : ∀ s t : ↥family, (∏ i ∈ s.val ∪ t.val, a i) =
      ∑ q, w q * (if ∀ i ∈ s.val ∪ t.val, b q i = true then (1 : F) else 0)) :
    family.card ≤ Fintype.card Query := by
  exact ExtensionMomentProof.card_le_of_boolean_moment_rule family downward a notZero notOne b w rep

#print axioms solution
