-- Prove2me | Definitions.hex_05.hex_a4.Def_SQChunk009
-- name    : SQChunk009
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T20:10:12.140964+00:00
-- url     : https://prove2.me/theorems/05a416e3-2e30-5e62-b48e-c5e5645543ac
-- title:
--   Square exponentiation chunk 09
-- statement:
--   Chunk 09 of the modular Lean proof of the square-exponentiation spectral problem, in topo order after SQChunk008.
-- source:
--   Local v4.33.1 port; see handoffs/squareexp/chunk_09.metadata.json.

import Definitions.hex_ec.hex_b3.Def_SQChunk001
import Definitions.hex_88.hex_9f.Def_SQChunk007
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Logic.Equiv.Prod
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.MetricSpace.IsometricSMul

set_option autoImplicit false

/-! unit 0: OAI.LinearAlgebra.MatrixExponent.Routing.GeometryTerms -/
section
/-!
# Squared-distance comparison and variance

We use the geodesic comparison form of the CAT(0) inequality.
The expectations are uniform finite averages.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Routing

open scoped BigOperators

def Comparison (Y : Type*) [MetricSpace Y] : Prop :=
  ∀ (x y : Y) (t : ℝ), 0 ≤ t → t ≤ 1 →
    ∃ m : Y, dist x m = t * dist x y ∧
      ∀ z, dist m z ^ 2 ≤
        (1 - t) * dist x z ^ 2 + t * dist y z ^ 2 - t * (1 - t) * dist x y ^ 2

def Bary {Y A : Type*} [MetricSpace Y] [Fintype A] (x : A → Y) (o : Y) : Prop :=
  ∀ z, (𝔼 i, dist o (x i) ^ 2) + dist o z ^ 2 ≤ (𝔼 i, dist z (x i) ^ 2)

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-!
# Geodesic terms

For a fixed fraction, interpolation in a space satisfying squared
distance comparison is uniformly continuous in both endpoints.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open UniformSpace

abbrev Fraction := ↥(Set.Icc (0 : ℝ) 1)

def Along {Y : Type*} [PseudoMetricSpace Y] (u : Fraction) (x y m : Y) : Prop :=
  ∀ z, dist m z ^ 2 ≤ (1 - u.val) * dist x z ^ 2 + u.val * dist y z ^ 2 -
    u.val * (1 - u.val) * dist x y ^ 2

section
variable {Y : Type*} [PseudoMetricSpace Y] {u : Fraction} {x y m x' y' m' : Y}

def Fraction.rev (u : Fraction) : Fraction :=
  ⟨1 - u.val, sub_nonneg.mpr u.2.2, sub_le_self _ u.2.1⟩

theorem Along.rev (h : Along u x y m) : Along u.rev y x m := by
  intro z
  rw [dist_comm y x]
  change dist m z ^ 2 ≤ (1 - (1 - u.val)) * dist y z ^ 2 + (1 - u.val) * dist x z ^ 2 -
    (1 - u.val) * (1 - (1 - u.val)) * dist x y ^ 2
  linarith only [h z]

private theorem Along.dist_le (h : Along u x y m) : dist x m ≤ u.val * dist x y := by
  have hh := h x
  rw [dist_self, dist_comm m x, dist_comm y x] at hh
  apply (sq_le_sq₀ dist_nonneg (mul_nonneg u.2.1 dist_nonneg)).mp
  linarith only [hh]

theorem Along.start (h : Along u x y m) : dist x m = u.val * dist x y := by
  have hh := h.rev.dist_le
  change dist y m ≤ (1 - u.val) * dist y x at hh
  rw [dist_comm y m, dist_comm y x] at hh
  linarith [h.dist_le, dist_triangle x m y]

theorem Along.dist_right (h : Along u x y m) (h' : Along u x y' m') :
    dist m m' ≤ u.val * dist y y' := by
  have h₁ := h m'
  rw [h'.start, dist_comm y m'] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (h' y) u.2.1
  rw [dist_comm y' y] at h₂
  apply (sq_le_sq₀ dist_nonneg (mul_nonneg u.2.1 dist_nonneg)).mp
  linarith only [h₁, h₂]

theorem uniformContinuous_along (f : Y → Y → Y) (hf : ∀ x y, Along u x y (f x y)) :
    UniformContinuous₂ f := by
  apply LipschitzWith.uniformContinuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  rintro ⟨x, y⟩ ⟨z, w⟩
  have h₁ := (hf x y).rev.dist_right (hf z y).rev
  have h₂ := (hf z y).dist_right (hf z w)
  have h₃ := mul_le_mul_of_nonneg_left (le_max_left (dist x z) (dist y w)) u.rev.2.1
  have h₄ := mul_le_mul_of_nonneg_left (le_max_right (dist x z) (dist y w)) u.2.1
  change dist (f x y) (f z w) ≤ 1 * max (dist x z) (dist y w)
  dsimp only [Fraction.rev] at h₁ h₃
  linarith only [h₁, h₂, h₃, h₄, dist_triangle (f x y) (f z y) (f z w)]
end

variable {Y : Type*} [MetricSpace Y] (C : Comparison Y)

def Comparison.seg (u : Fraction) (x y : Y) : Y := (C x y u u.2.1 u.2.2).choose

theorem Comparison.along (u : Fraction) (x y : Y) : Along u x y (C.seg u x y) :=
  (C x y u u.2.1 u.2.2).choose_spec.2

theorem Along.unique {u : Fraction} {x y m m' : Y}
    (h : Along u x y m) (h' : Along u x y m') : m = m' := by
  have hh := h.dist_right h'
  simpa using hh

/-- Expressions in marked sites, with no new generators for barycenters. -/
inductive Term (G : Type*) where
  | mark (g : G)
  | seg (u : Fraction) (a b : Term G)

namespace Term
variable {G : Type*}

def eval (x : G → Y) : Term G → Y
  | .mark g => x g
  | .seg u a b => C.seg u (eval x a) (eval x b)

def map {G' : Type*} (f : G → G') : Term G → Term G'
  | .mark g => .mark (f g)
  | .seg u a b => .seg u (map f a) (map f b)

instance [Group G] : MulAction G (Term G) where
  smul g := map (g * ·)
  one_smul t := by
    change map (1 * ·) t = t
    induction t with
    | mark => simp [map]
    | seg u a b ha hb => exact congrArg₂ (seg u) ha hb
  mul_smul g h t := by
    change map (g * h * ·) t = map (g * ·) (map (h * ·) t)
    induction t with
    | mark => simp [map, mul_assoc]
    | seg u a b ha hb => exact congrArg₂ (seg u) ha hb

end Term
end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-! unit 1: OAI.LinearAlgebra.MatrixExponent.Routing.Partitions -/
section
/-!
# Routing permutations of a finite product

Peel off perfect matchings between the source and destination first coordinates.
Each matching becomes a row by permuting second coordinates before and after
the given permutation. This is an existence result without runtime bounds.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Equiv

variable {A B : Type*} [Fintype A]

/-- A bijection fixing the row of every point outside `s` preserves the
remaining rows as a set. -/
private lemma stays_inside (g : Perm (A × B)) (s : Finset B)
    (hg : ∀ a b, b ∉ s → (g (a, b)).2 = b) (a : A) (b : B) (hb : b ∈ s) :
    (g (a, b)).2 ∈ s := by
  by_contra h
  let c := (g (a, b)).2
  have inj : Function.Injective (fun x => (g (x, c)).1) := by
    intro x y hxy
    exact congrArg Prod.fst (g.injective (Prod.ext hxy ((hg x c h).trans (hg y c h).symm)))
  obtain ⟨x, hx⟩ := inj.bijective_of_finite.2 (g (a, b)).1
  have he : (x, c) = (a, b) := g.injective (Prod.ext hx (hg x c h))
  have : c = b := congrArg Prod.snd he
  exact h (show c ∈ s from this.symm ▸ hb)

private lemma matching (g : Perm (A × B)) (s : Finset B) (hs : s.Nonempty)
    (hg : ∀ a b, b ∉ s → (g (a, b)).2 = b) :
    ∃ p : Perm A, ∀ a, ∃ b ∈ s, (g (a, b)).1 = p a := by
  classical
  let N (a : A) := s.image fun b => (g (a, b)).1
  have hall (t : Finset A) : t.card ≤ (t.biUnion N).card := by
    have maps : Set.MapsTo g (↑(t ×ˢ s)) (↑(t.biUnion N ×ˢ s)) := by
      rintro ⟨a, b⟩ hab
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
      exact Finset.mem_product.mpr
        ⟨Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr ⟨b, hb, rfl⟩⟩,
         stays_inside g s hg a b hb⟩
    have h := Finset.card_le_card_of_injOn g maps g.injective.injOn
    simp only [Finset.card_product] at h
    exact Nat.le_of_mul_le_mul_right h hs.card_pos
  obtain ⟨f, hf, hm⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  exact ⟨Equiv.ofBijective f hf.bijective_of_finite, fun a => Finset.mem_image.mp (hm a)⟩

/-- Any permutation factors into permutations of columns, rows, then columns. -/
theorem perm_factor [Fintype B] (g : Perm (A × B)) :
    ∃ u v w : Perm (A × B),
      (∀ p, (u p).1 = p.1) ∧ (∀ p, (v p).2 = p.2) ∧ (∀ p, (w p).1 = p.1) ∧
      g = u * v * w := by
  classical
  suffices ∀ (s : Finset B) (g : Perm (A × B)), (∀ a b, b ∉ s → (g (a, b)).2 = b) →
      ∃ u v w : Perm (A × B),
        (∀ p, (u p).1 = p.1) ∧ (∀ p, (v p).2 = p.2) ∧ (∀ p, (w p).1 = p.1) ∧
        g = u * v * w from this Finset.univ g (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro g hg
    exact ⟨1, g, 1, fun _ => rfl, fun p => hg _ _ (by simp), fun _ => rfl, by simp⟩
  | @insert b s hb ih =>
    intro g hg
    obtain ⟨p, hp⟩ := matching g (insert b s) ⟨b, by simp⟩ hg
    choose x hx he using hp
    let y (a : A) := (g (p.symm a, x (p.symm a))).2
    have hy (a : A) : y a ∈ insert b s := stays_inside g _ hg _ _ (hx _)
    let X := prodCongrRight fun a => swap b (x a)
    let Y := prodCongrRight fun a => swap b (y a)
    have ht (a : A) (c : B) (hc : c ∉ s) : ((Y * g * X) (a, c)).2 = c := by
      by_cases heq : c = b
      · subst c
        have ht : g (a, x a) = (p a, y (p a)) := Prod.ext (he a) (by simp [y])
        simp [X, Y, Perm.mul_apply, ht]
      · have h : c ∉ insert b s := by simp [heq, hc]
        have xne : c ≠ x a := fun e => h (e.symm ▸ hx a)
        have yne (j : A) : c ≠ y j := fun e => h (e.symm ▸ hy j)
        change (Y (g (a, swap b (x a) c))).2 = c
        rw [swap_apply_of_ne_of_ne heq xne]
        change swap b (y (g (a, c)).1) (g (a, c)).2 = c
        rw [hg a c h, swap_apply_of_ne_of_ne heq (yne _)]
    obtain ⟨u, v, w, hu, hv, hw, he⟩ := ih (Y * g * X) ht
    refine ⟨Y⁻¹ * u, v, w * X⁻¹, hu, hv, fun z => hw (X⁻¹ z), ?_⟩
    calc
      g = Y⁻¹ * (Y * g * X) * X⁻¹ := by simp [mul_assoc]
      _ = (Y⁻¹ * u) * v * (w * X⁻¹) := by rw [he]; simp [mul_assoc]

end OAI.LinearAlgebra.MatrixExponent.Routing
end

section
/-!
# Centers for finite placements and bounded group orbits

Minimizing the common upper bound of a family of strongly convex
functions treats both the average and the largest squared distance.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Routing

open scoped BigOperators Topology
open Filter

variable {Y : Type*} [MetricSpace Y]

/-- Minimize a simultaneous upper bound. The midpoint estimate forces any
decreasing minimizing sequence to be Cauchy. -/
theorem minimize [CompleteSpace Y] {I : Type*} [Nonempty I]
    (f : I → Y → ℝ) (hc : ∀ i, Continuous (f i)) (hn : ∀ i z, 0 ≤ f i z)
    (hb : ∃ (a : ℝ) (z : Y), ∀ i, f i z ≤ a)
    (hv : ∀ (x y : Y) (t : ℝ), 0 ≤ t → t ≤ 1 → ∃ m, ∀ i,
      f i m ≤ (1 - t) * f i x + t * f i y - t * (1 - t) * dist x y ^ 2) :
    ∃ (o : Y) (a : ℝ), (∀ i, f i o ≤ a) ∧
      ∀ (z : Y) (b : ℝ), (∀ i, f i z ≤ b) → a + dist o z ^ 2 ≤ b := by
  let S := {a : ℝ | ∃ z, ∀ i, f i z ≤ a}
  have hbelow : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro b ⟨z, hz⟩
    exact (hn (Classical.arbitrary I) z).trans (hz _)
  let a := sInf S
  have hmin (z : Y) (b : ℝ) (h : ∀ i, f i z ≤ b) : a ≤ b :=
    csInf_le hbelow ⟨z, h⟩
  obtain ⟨u, hu, hlim, hS⟩ := exists_seq_tendsto_sInf (show S.Nonempty from hb) hbelow
  choose x hx using hS
  have hxu : CauchySeq x := by
    refine cauchySeq_of_le_tendsto_0' (fun n => Real.sqrt (4 * (u n - a))) ?_ ?_
    · intro n k hnk
      obtain ⟨m, hm⟩ := hv (x n) (x k) (1 / 2) (by norm_num) (by norm_num)
      have h : a ≤ u n - dist (x n) (x k) ^ 2 / 4 := by
        apply hmin m
        intro i
        linarith [hm i, hx n i, hx k i, hu hnk]
      exact Real.le_sqrt_of_sq_le (by linarith)
    · have ha : Tendsto u atTop (𝓝 a) := hlim
      simpa using ((ha.sub_const a).const_mul 4).sqrt
  obtain ⟨o, ho⟩ := cauchySeq_tendsto_of_complete hxu
  have hfo (i : I) : f i o ≤ a :=
    le_of_tendsto_of_tendsto' ((hc i).tendsto o |>.comp ho) hlim (fun n => hx n i)
  refine ⟨o, a, hfo, ?_⟩
  intro z b hz
  have hab := hmin z b hz
  by_contra! bad
  have hd : 0 < dist o z ^ 2 := by linarith
  let t := (a + dist o z ^ 2 - b) / (2 * dist o z ^ 2)
  have hpos : 0 < t := div_pos (sub_pos.mpr bad) (by positivity)
  have hle : t ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have he : t * (2 * dist o z ^ 2) = a + dist o z ^ 2 - b :=
    div_mul_cancel₀ _ (by positivity)
  obtain ⟨m, hm⟩ := hv o z t hpos.le hle
  have hh : a ≤ (1 - t) * a + t * b - t * (1 - t) * dist o z ^ 2 := by
    apply hmin m
    intro i
    refine (hm i).trans ?_
    gcongr
    · exact hfo i
    · exact hz i
  have : 0 < t * (a + dist o z ^ 2 - b - t * dist o z ^ 2) :=
    mul_pos hpos (by linarith)
  linarith

theorem Comparison.bary [CompleteSpace Y] (h : Comparison Y)
    {A : Type*} [Fintype A] [Nonempty A] (x : A → Y) : ∃ o, Bary x o := by
  let f (_ : Unit) (z : Y) := 𝔼 i, dist z (x i) ^ 2
  have hc (i : Unit) : Continuous (f i) := by
    simp only [f, Fintype.expect_eq_sum_div_card]
    fun_prop
  have hn (i : Unit) (z : Y) : 0 ≤ f i z :=
    Finset.expect_nonneg fun _ _ => sq_nonneg _
  let z := x (Classical.arbitrary A)
  obtain ⟨o, a, ha, ho⟩ := minimize f hc hn ⟨f () z, z, fun _ => le_rfl⟩ (by
    intro u v t ht ht'
    obtain ⟨m, _, hm⟩ := h u v t ht ht'
    refine ⟨m, fun _ => ?_⟩
    have he := Finset.expect_le_expect (s := Finset.univ) fun i _ => hm (x i)
    simpa only [Finset.expect_sub_distrib, Finset.expect_add_distrib, ← Finset.mul_expect,
      Fintype.expect_const] using he)
  exact ⟨o, fun y => (add_le_add_left (ha ()) _).trans (ho y (f () y) fun _ => le_rfl)⟩

variable {G : Type*} [Group G] [MulAction G Y] [IsIsometricSMul G Y]

theorem Bary.fixed {A : Type*} [Fintype A] {x : A → Y} {o : Y}
    (h : Bary x o) {g : G} (hx : ∀ i, g • x i = x i) : g • o = o := by
  have hd (i : A) : dist (g • o) (x i) = dist o (x i) := by
    rw [← hx i, dist_smul, hx]
  have hv := h (g • o)
  simp_rw [hd] at hv
  exact (dist_eq_zero.mp (by nlinarith : dist o (g • o) = 0)).symm

/-- The center of a bounded orbit is fixed and within half the squared bound of
the starting point. The bound is on squared distances. -/
theorem Comparison.orbit [CompleteSpace Y] (h : Comparison Y) (K : Subgroup G)
    (x : Y) (R : ℝ) (hb : ∀ g ∈ K, dist x (g • x) ^ 2 ≤ R) :
    ∃ o, (∀ g ∈ K, g • o = o) ∧ 2 * dist x o ^ 2 ≤ R := by
  let f (g : K) (y : Y) := dist y ((g : G) • x) ^ 2
  obtain ⟨o, a, ha, ho⟩ := minimize f (fun _ => by unfold f; fun_prop)
    (fun _ _ => sq_nonneg _) ⟨R, x, fun g => hb g g.property⟩ (by
      intro u v t ht ht'
      obtain ⟨m, _, hm⟩ := h u v t ht ht'
      exact ⟨m, fun g => hm _⟩)
  refine ⟨o, ?_, ?_⟩
  · intro g hg
    have hk : ∀ i, f i (g • o) ≤ a := by
      intro i
      have hh := ha ⟨g⁻¹ * i, K.mul_mem (K.inv_mem hg) i.property⟩
      change dist o ((g⁻¹ * i.val) • x) ^ 2 ≤ a at hh
      rw [← dist_smul g, ← mul_smul, mul_inv_cancel_left] at hh
      exact hh
    have := ho (g • o) a hk
    exact (dist_eq_zero.mp (by nlinarith : dist o (g • o) = 0)).symm
  · have hrad : dist o x ^ 2 ≤ a := by simpa [f] using ha 1
    rw [dist_comm]
    linarith [ho x R fun g => hb g g.property]

end OAI.LinearAlgebra.MatrixExponent.Routing
end

section
/-!
# Matching independent partitions

The partition represented by `g` is the coset `g H` of the stabilizer of
the original partition. An independent pair `e, f` of lists can be matched
with a third list in two ways. The group-theoretic condition below is all
that the displacement estimate uses about matching.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Routing

/-- `v` fixes the `e`-partitions, `w` takes them to their `g`-translates,
and both take the `f`-partitions to the same third list. -/
def Bridges {G : Type*} [Group G] (H K : Subgroup G) {d : ℕ} (e f : Fin d → G) : Prop :=
  ∀ g ∈ K, ∃ v w : G,
    (∀ i, (e i)⁻¹ * (v * e i) ∈ H) ∧
    (∀ i, (g * e i)⁻¹ * (w * e i) ∈ H) ∧
    (∀ i, (v * f i)⁻¹ * (w * f i) ∈ H)

end OAI.LinearAlgebra.MatrixExponent.Routing
end

section
/-!
# Independent partition lists admit simultaneous matching

In each fiber write the address as a product of the first list of names
and the second list with its unused coordinates. Three-stage permutation
routing then gives the common third list needed in the displacement estimate.
The same argument works in a smaller group closed under this factorization.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Routing

/-- A factorization alternating between the two joint stabilizers produces
the two matches required for the displacement estimate. -/
theorem bridges_of_factor {G : Type*} [Group G] (H K : Subgroup G) {d : ℕ}
    (e f : Fin d → G)
    (factor : ∀ g ∈ K, ∃ u v w : G, g = u * v * w ∧
      (∀ i, (e i)⁻¹ * (u * e i) ∈ H) ∧ (∀ i, (f i)⁻¹ * (v * f i) ∈ H) ∧
      (∀ i, (e i)⁻¹ * (w * e i) ∈ H)) :
    Bridges H K e f := by
  intro g hg
  obtain ⟨u, v, w, rfl, hu, hv, hw⟩ := factor g hg
  refine ⟨u, u * v, hu, ?_, ?_⟩
  · intro i
    simpa [mul_inv_rev, mul_assoc] using H.inv_mem (hw i)
  · intro i
    simpa [mul_inv_rev, mul_assoc] using hv i

variable {J : Type} {X C : J → Type}

/-- The permutations preserving each name, simultaneously for all instances. -/
def preserving (name : ∀ i, X i → C i) : Subgroup (∀ i, Equiv.Perm (X i)) where
  carrier := {g | ∀ i x, name i (g i x) = name i x}
  one_mem' := fun _ _ => rfl
  mul_mem' hg hh := fun i x => (hg i _).trans (hh i x)
  inv_mem' {g} hg := fun i x => by simpa using (hg i ((g i).symm x)).symm

theorem factor_in_fibers {X C A B : Type} [Fintype A] [Fintype B]
    (s : X ≃ C × (A × B)) (g : Equiv.Perm X) (hg : ∀ x, (s (g x)).1 = (s x).1) :
    ∃ u v w : Equiv.Perm X, g = u * v * w ∧
      (∀ x, (s (u x)).1 = (s x).1 ∧ (s (u x)).2.1 = (s x).2.1) ∧
      (∀ x, (s (v x)).1 = (s x).1 ∧ (s (v x)).2.2 = (s x).2.2) ∧
      (∀ x, (s (w x)).1 = (s x).1 ∧ (s (w x)).2.1 = (s x).2.1) := by
  let r := s.permCongr g
  have hr (c : C) (p : A × B) : (r (c, p)).1 = c := by simp [r, hg]
  let φ (c : C) (p : A × B) := (r (c, p)).2
  have hi (c : C) : Function.Injective (φ c) := by
    intro x y h
    exact congrArg Prod.snd (r.injective (Prod.ext ((hr c x).trans (hr c y).symm) h))
  let ψ (c : C) := Equiv.ofBijective (φ c) ⟨hi c, Finite.surjective_of_injective (hi c)⟩
  choose u v w hu hv hw he using fun c => perm_factor (ψ c)
  let lift (t : C → Equiv.Perm (A × B)) := s.symm.permCongr (Equiv.prodCongrRight t)
  have hl (t : C → Equiv.Perm (A × B)) (x : X) :
      s (lift t x) = ((s x).1, t (s x).1 (s x).2) := by
    simp [lift, Equiv.prodCongrRight]
  refine ⟨lift u, lift v, lift w, ?_, ?_, ?_, ?_⟩
  · apply Equiv.ext
    intro x
    apply s.injective
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hl, hl, hl]
    refine Prod.ext (hg x) ?_
    have hx := DFunLike.congr_fun (he (s x).1) (s x).2
    simpa [ψ, φ, r] using hx
  · intro x; rw [hl]; exact ⟨rfl, hu _ _⟩
  · intro x; rw [hl]; exact ⟨rfl, hv _ _⟩
  · intro x; rw [hl]; exact ⟨rfl, hw _ _⟩

/-- A family of permutation functions. An instance index determines the
address format, and a world supplies the input at every instance. Fixed
families and the three factors in a product chart must be available. -/
structure PermSystem (X : J → Type) (G : Type) [Group G] where
  World : Type
  read : World → G →* (∀ j, Equiv.Perm (X j))
  fixed : (∀ j, Equiv.Perm (X j)) → G
  read_fixed : ∀ t a, read t (fixed a) = a
  factor : ∀ {C A B : J → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    (s : ∀ i, X i ≃ C i × (A i × B i)) (g : G),
    (∀ t i x, (s i (read t g i x)).1 = (s i x).1) →
    ∃ u v w : G, g = u * v * w ∧
      (∀ t i x, (s i (read t u i x)).1 = (s i x).1 ∧ (s i (read t u i x)).2.1 = (s i x).2.1) ∧
      (∀ t i x, (s i (read t v i x)).1 = (s i x).1 ∧ (s i (read t v i x)).2.2 = (s i x).2.2) ∧
      (∀ t i x, (s i (read t w i x)).1 = (s i x).1 ∧ (s i (read t w i x)).2.1 = (s i x).2.1)

namespace PermSystem
variable {G : Type} [Group G] (M : PermSystem X G)

/-- Require membership on every input. -/
def pull (H : Subgroup (∀ i, Equiv.Perm (X i))) : Subgroup G where
  carrier := {g | ∀ t, M.read t g ∈ H}
  one_mem' := by simp
  mul_mem' ha hb t := by rw [map_mul]; exact H.mul_mem (ha t) (hb t)
  inv_mem' ha t := by rw [map_inv]; exact H.inv_mem (ha t)

theorem pull_mono {H K : Subgroup (∀ i, Equiv.Perm (X i))} (h : H ≤ K) :
    M.pull H ≤ M.pull K := fun _ hg t => h (hg t)

def full (X : J → Type) : PermSystem X (∀ i, Equiv.Perm (X i)) where
  World := Unit
  read _ := MonoidHom.id _
  fixed := id
  read_fixed _ _ := rfl
  factor s g h := by
    choose u v w he hu hv hw using fun i => factor_in_fibers (s i) (g i) (h () i)
    exact ⟨u, v, w, funext he, fun _ => hu, fun _ => hv, fun _ => hw⟩

@[simp] theorem full_pull (H : Subgroup (∀ i, Equiv.Perm (X i))) : (full X).pull H = H :=
  le_antisymm (fun _ hg => hg ()) (fun _ hg _ => hg)

/-- The joint names are coordinates on a product in each base fiber.
Unused coordinates may be included in either of the two factors. -/
theorem bridges_of_product {Y A B : J → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    (base : ∀ i, X i → C i) (name : ∀ i, X i → Y i)
    {d : ℕ} (e f : Fin d → ∀ i, Equiv.Perm (X i)) (s : ∀ i, X i ≃ C i × (A i × B i))
    (hs : ∀ i x, (s i x).1 = base i x)
    (he : ∀ j i x y, (s i x).1 = (s i y).1 → (s i x).2.1 = (s i y).2.1 →
      name i ((e j i).symm x) = name i ((e j i).symm y))
    (hf : ∀ j i x y, (s i x).1 = (s i y).1 → (s i x).2.2 = (s i y).2.2 →
      name i ((f j i).symm x) = name i ((f j i).symm y)) :
    Bridges (M.pull (preserving name)) (M.pull (preserving base)) (M.fixed ∘ e) (M.fixed ∘ f) := by
  apply bridges_of_factor
  intro g hg
  have hg' (t : M.World) (i : J) (x : X i) : (s i (M.read t g i x)).1 = (s i x).1 := by
    rw [hs, hs, hg t]
  obtain ⟨u, v, w, heq, hu, hv, hw⟩ := M.factor s g hg'
  refine ⟨u, v, w, heq, ?_, ?_, ?_⟩
  · intro j t
    simp only [map_inv, map_mul, Function.comp_apply, read_fixed]
    intro i x
    simpa using he j i _ _ (hu t i (e j i x)).1 (hu t i (e j i x)).2
  · intro j t
    simp only [map_inv, map_mul, Function.comp_apply, read_fixed]
    intro i x
    simpa using hf j i _ _ (hv t i (f j i x)).1 (hv t i (f j i x)).2
  · intro j t
    simp only [map_inv, map_mul, Function.comp_apply, read_fixed]
    intro i x
    simpa using he j i _ _ (hw t i (e j i x)).1 (hw t i (e j i x)).2

end PermSystem
end OAI.LinearAlgebra.MatrixExponent.Routing
end

section
/-!
# Displacement on a single plane

We only need to match *pairs* of partitions. For at least half of the
ordered pairs the matching argument bounds the diameter of the orbit by
twice the pair distance. Squaring and averaging gives a diameter bound
in terms of the variance of the affine placement.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Routing

open scoped BigOperators Classical

variable {Y A B D E G : Type*} [MetricSpace Y]

/-- The incidence estimate at `q ≥ 100` in flag-counting normalization. -/
def Incidence (Y : Type*) [MetricSpace Y] [Fintype E] [Fintype A]
    (p : E → A) (l : E → B) : Prop :=
  ∀ (x : A → Y) (y : B → Y) (o : Y), Bary x o →
    9 * (∑ i, (dist o (x (p i)) ^ 2 + dist o (y (l i)) ^ 2)) ≤
      10 * ∑ i, dist (x (p i)) (y (l i)) ^ 2

theorem Incidence.estimate [Fintype E] [Nonempty E] [Fintype A]
    {p : E → A} {l : E → B} (h : Incidence Y p l)
    {x : A → Y} (y : B → Y) {o : Y} (ho : Bary x o) :
    9 * ((𝔼 i, dist o (x (p i)) ^ 2) + (𝔼 i, dist o (y (l i)) ^ 2)) ≤
      10 * (𝔼 i, dist (x (p i)) (y (l i)) ^ 2) := by
  rw [← Finset.expect_add_distrib]
  simp only [Fintype.expect_eq_sum_div_card, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h x y o ho) (by positivity)

theorem expect_pair [Fintype A] [Fintype B] (f : A × B → ℝ) :
    (𝔼 p, f p) = 𝔼 i, 𝔼 j, f (i, j) := by
  rw [← Finset.univ_product_univ, Finset.expect_product]

theorem dist_sq_triangle (x y z : Y) :
    dist x z ^ 2 ≤ 2 * dist x y ^ 2 + 2 * dist y z ^ 2 := by
  have h := pow_le_pow_left₀ dist_nonneg (dist_triangle x y z) 2
  nlinarith only [h, sq_nonneg (dist x y - dist y z)]

variable [Group G] [MulAction G Y] [IsIsometricSMul G Y]

def Fixes (K : Subgroup G) (x : Y) : Prop := ∀ g ∈ K, g • x = x

omit [MetricSpace Y] [IsIsometricSMul G Y] in
private theorem Fixes.coset {K : Subgroup G} {x : Y} (hx : Fixes K x)
    {g h : G} (he : g⁻¹ * h ∈ K) : h • x = g • x := by
  rw [← mul_inv_cancel_left g h, mul_smul, hx _ he]

private theorem pair_displacement {H K : Subgroup G} {x : Y} (hx : Fixes H x)
    {a b : G} (ha : a ∈ K)
    (hp : Bridges H K (fun _ : Fin 1 => a) (fun _ => b)) {g : G} (hg : g ∈ K) :
    dist x (g • x) ≤ 2 * dist (a • x) (b • x) := by
  obtain ⟨v, w, hv, hw, hb⟩ := hp (a * g * a⁻¹) (K.mul_mem (K.mul_mem ha hg) (K.inv_mem ha))
  have h₁ : v • (a • x) = a • x := by simpa [mul_smul] using hx.coset (hv 0)
  have h₂ : w • (a • x) = a • (g • x) := by simpa [mul_smul] using hx.coset (hw 0)
  have h₃ : w • (b • x) = v • (b • x) := by simpa [mul_smul] using hx.coset (hb 0)
  calc
    dist x (g • x) = dist (v • (a • x)) (w • (a • x)) := by rw [h₁, h₂, dist_smul]
    _ ≤ dist (v • (a • x)) (v • (b • x)) + dist (w • (b • x)) (w • (a • x)) := by
      rw [h₃]
      exact dist_triangle _ _ _
    _ = _ := by rw [dist_smul, dist_smul, dist_comm (b • x), two_mul]

/-- Cosets for the affine point partitions and their projections along
each direction. `l` gives the affine line through a flag. -/
structure PlaneAction [Fintype A] (H K : Subgroup G) (L : D → Subgroup G)
    (l : A × D → B) (σ : A → G) : Prop where
  mem : ∀ a, σ a ∈ K
  projects : ∀ a a' d d', l (a, d) = l (a', d') →
    d = d' ∧ (σ a)⁻¹ * σ a' ∈ L d
  half : Fintype.card (A × A) ≤ 2 * (Finset.univ.filter fun p : A × A =>
    Bridges H K (fun _ : Fin 1 => σ p.1) (fun _ => σ p.2)).card

private theorem half_bound [Fintype E] [Nonempty E] (s : Finset E) (f : E → ℝ) (v : ℝ)
    (hv : 0 ≤ v) (hf : ∀ e, 0 ≤ f e) (hs : Fintype.card E ≤ 2 * s.card)
    (h : ∀ e ∈ s, v ≤ f e) : v ≤ 2 * (𝔼 e, f e) := by
  have hm : (s.card : ℝ) * v ≤ ∑ e : E, f e := by
    calc
      _ = ∑ _ ∈ s, v := by simp
      _ ≤ ∑ e ∈ s, f e := Finset.sum_le_sum h
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) (fun i _ _ => hf i)
  rw [← Fintype.card_mul_expect] at hm
  have hs' : (Fintype.card E : ℝ) ≤ 2 * s.card := by exact_mod_cast hs
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card E : ℝ) by positivity)
  linarith only [hm, mul_le_mul_of_nonneg_right hs' hv]

variable [Fintype A] [Nonempty A] {H K : Subgroup G} {L : D → Subgroup G}
  {l : A × D → B} {σ : A → G}

private theorem PlaneAction.orbit_bound (h : PlaneAction H K L l σ) {x : Y}
    (hx : Fixes H x) (o : Y) (g : G) (hg : g ∈ K) :
    dist x (g • x) ^ 2 ≤ 32 * (𝔼 i, dist o (σ i • x) ^ 2) := by
  let f (e : A × A) := 8 * dist o (σ e.1 • x) ^ 2 + 8 * dist o (σ e.2 • x) ^ 2
  have hb : dist x (g • x) ^ 2 ≤ 2 * (𝔼 e, f e) := by
    refine half_bound _ f _ (sq_nonneg _) (fun _ => by unfold f; positivity) h.half ?_
    intro e he
    have ht := dist_sq_triangle (σ e.1 • x) o (σ e.2 • x)
    rw [dist_comm (σ e.1 • x) o] at ht
    have hd := pair_displacement hx (h.mem _) (Finset.mem_filter.mp he).2 hg
    dsimp only [f]
    linarith only [ht, pow_le_pow_left₀ dist_nonneg hd 2]
  rw [expect_pair] at hb
  simp only [f, Finset.expect_add_distrib, ← Finset.mul_expect, Fintype.expect_const] at hb
  linarith

/-- Given a point fixed by the base and one fixed by each direction, there
is a plane-fixed point controlled by the mean base-to-direction energy. -/
theorem PlaneAction.fixed [Fintype D] [Nonempty D] [CompleteSpace Y]
    (h : PlaneAction H K L l σ) (C : Comparison Y) (hi : Incidence Y Prod.fst l)
    {x : Y} (hx : Fixes H x) (y : D → Y) (hy : ∀ d, Fixes (L d) (y d)) :
    ∃ z, Fixes K z ∧ 9 * dist x z ^ 2 ≤ 160 * (𝔼 d, dist x (y d) ^ 2) := by
  let v := fun a => σ a • x
  let w := fun e : A × D => σ e.1 • y e.2
  have hline : ∃ u : B → Y, ∀ e, u (l e) = w e := by
    have hw : ∀ b, ∃ z, ∀ e, l e = b → z = w e := by
      intro b
      by_cases he : ∃ e, l e = b
      · obtain ⟨⟨a, d⟩, h₁⟩ := he
        refine ⟨w (a, d), ?_⟩
        rintro ⟨a', d'⟩ h₂
        obtain ⟨rfl, hp⟩ := h.projects _ _ _ _ (h₁.trans h₂.symm)
        exact ((hy d).coset hp).symm
      · exact ⟨x, fun e he' => (he ⟨e, he'⟩).elim⟩
    choose u hu using hw
    exact ⟨u, fun e => hu _ e rfl⟩
  obtain ⟨u, hu⟩ := hline
  obtain ⟨o, ho⟩ := C.bary v
  obtain ⟨z, hz, hd⟩ := C.orbit K x _ (h.orbit_bound hx o)
  refine ⟨z, hz, ?_⟩
  have hb := hi.estimate u ho
  have hn : 0 ≤ (𝔼 i : A × D, dist o (u (l i)) ^ 2) :=
    Finset.expect_nonneg (fun _ _ => sq_nonneg _)
  have hv : 9 * (𝔼 i : A × D, dist o (v i.1) ^ 2) ≤
      10 * (𝔼 i : A × D, dist (v i.1) (u (l i)) ^ 2) := by linarith
  simp only [hu, v, w, dist_smul] at hv
  rw [expect_pair, expect_pair] at hv
  simp only [Fintype.expect_const] at hv
  linarith only [hd, hv]

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-!
# Successive geodesic means

The sample space is a full finite power. Conditioning on the tail of a
tuple reduces the mean squared error to a one-step variance computation.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open scoped BigOperators

variable {Y : Type*} [MetricSpace Y] (C : Comparison Y)

private def weight (n : ℕ) : Set.Icc (0 : ℝ) 1 :=
  ⟨1 / ((n : ℝ) + 2), by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩

/-- Mean of an ordered tuple, read from its last entry to its first. -/
def sampleMean {T : Type*} (f : Fraction → T → T → T) :
    (n : ℕ) → (Fin (n + 1) → T) → T
  | 0, x => x 0
  | n + 1, x => f (weight n) (sampleMean f n (Fin.tail x)) (x 0)

theorem sampleMean_map {T T' : Type*} (f : Fraction → T → T → T)
    (g : Fraction → T' → T' → T') (φ : T → T')
    (h : ∀ u x y, φ (f u x y) = g u (φ x) (φ y)) (n : ℕ) (x : Fin (n + 1) → T) :
    φ (sampleMean f n x) = sampleMean g n (φ ∘ x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sampleMean, h, ih]
    rfl

@[fun_prop] theorem continuous_sampleMean (n : ℕ) : Continuous (sampleMean C.seg n) := by
  induction n with
  | zero => exact continuous_apply _
  | succ n ih =>
    have h := (uniformContinuous_along (C.seg (weight n)) (C.along (weight n))).continuous
    have ht : Continuous (fun x : Fin (n + 1 + 1) → Y => Fin.tail x) :=
      continuous_pi fun i => continuous_apply i.succ
    exact h.comp ((ih.comp ht).prodMk (continuous_apply 0))

variable {A : Type*} [Fintype A] [Nonempty A]

private theorem step_estimate {x : A → Y} {o : Y} (ho : Bary x o) (n : ℕ) (y : Y) :
    ((n : ℝ) + 2) ^ 2 * (𝔼 i, dist (C.seg (weight n) y (x i)) o ^ 2) ≤
      ((n : ℝ) + 1) ^ 2 * dist y o ^ 2 + (𝔼 i, dist o (x i) ^ 2) := by
  let t := (weight n).val
  have ht : 0 ≤ t * (1 - t) := mul_nonneg (weight n).2.1 (sub_nonneg.mpr (weight n).2.2)
  have h (i : A) : dist (C.seg (weight n) y (x i)) o ^ 2 ≤
      (1 - t) * dist y o ^ 2 + t * dist o (x i) ^ 2 - t * (1 - t) * dist y (x i) ^ 2 := by
    rw [dist_comm o]
    exact C.along _ _ _ o
  have he := Finset.expect_le_expect (s := Finset.univ) (fun i _ => h i)
  simp only [Finset.expect_sub_distrib, Finset.expect_add_distrib, ← Finset.mul_expect,
    Fintype.expect_const] at he
  have hb := mul_le_mul_of_nonneg_left (ho y) ht
  rw [dist_comm o y] at hb
  have hh : (𝔼 i, dist (C.seg (weight n) y (x i)) o ^ 2) ≤
      (1 - t) ^ 2 * dist y o ^ 2 + t ^ 2 * (𝔼 i, dist o (x i) ^ 2) := by linarith only [he, hb]
  calc
    _ ≤ ((n : ℝ) + 2) ^ 2 * ((1 - t) ^ 2 * dist y o ^ 2 + t ^ 2 * (𝔼 i, dist o (x i) ^ 2)) :=
      mul_le_mul_of_nonneg_left hh (sq_nonneg _)
    _ = _ := by dsimp [t, weight]; field_simp; ring

/-- The expected squared error of the sample mean is at most the variance
of one draw divided by the number of independent draws. -/
theorem sampleMean_error {x : A → Y} {o : Y} (ho : Bary x o) (n : ℕ) :
    ((n : ℝ) + 1) * (𝔼 u : Fin (n + 1) → A, dist (sampleMean C.seg n (x ∘ u)) o ^ 2) ≤
      𝔼 i, dist o (x i) ^ 2 := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_add, one_mul]
    refine le_of_eq (Fintype.expect_equiv (Equiv.funUnique (Fin 1) A) _ _ ?_)
    intro u
    exact congrArg (· ^ 2) (dist_comm _ _)
  | succ n ih =>
    let f := fun u : Fin (n + 1) → A => sampleMean C.seg n (x ∘ u)
    have he : (𝔼 u : Fin (n + 1 + 1) → A, dist (sampleMean C.seg (n + 1) (x ∘ u)) o ^ 2) =
        𝔼 u : Fin (n + 1) → A, 𝔼 i, dist (C.seg (weight n) (f u) (x i)) o ^ 2 := by
      let E := (Fin.consEquiv (fun _ : Fin (n + 1 + 1) => A)).symm.trans (Equiv.prodComm _ _)
      let F := fun p : (Fin (n + 1) → A) × A => dist (C.seg (weight n) (f p.1) (x p.2)) o ^ 2
      exact (Fintype.expect_equiv E _ F (fun _ => rfl)).trans (expect_pair F)
    have h := Finset.expect_le_expect (s := Finset.univ)
      (fun u _ => step_estimate C ho n (f u))
    simp only [Finset.expect_add_distrib, ← Finset.mul_expect, Fintype.expect_const] at h
    rw [he, Nat.cast_succ]
    have hb := mul_le_mul_of_nonneg_left ih (show 0 ≤ (n : ℝ) + 1 by positivity)
    dsimp only [f] at h ⊢
    apply le_of_mul_le_mul_left _ (show 0 < (n : ℝ) + 2 by positivity)
    linarith only [h, hb]

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-!
# Incidence as inequalities in finitely many geodesic terms

Replace the barycenter by a random successive mean. Its mean squared
error is uniformly controlled by the second moment about any anchor.
The resulting tests are linear in squared distances. They pass through
uniform finite averages and pointwise limits without any choice of
compatible barycenters.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open scoped BigOperators Topology
open Filter

variable {Y A E B T : Type*} [MetricSpace Y]

def dsq (x y : Y) : ℝ := dist x y ^ 2

private theorem young (x y z : Y) {t : ℝ} (ht : 0 < t) :
    dsq x z ≤ (1 + t) * dsq y z + (1 + t⁻¹) * dsq x y := by
  have h := pow_le_pow_left₀ dist_nonneg (dist_triangle x y z) 2
  apply le_of_mul_le_mul_left _ ht
  unfold dsq
  rw [mul_add, ← mul_assoc t (1 + t⁻¹), mul_add t 1, mul_inv_cancel₀ ht.ne']
  linarith only [mul_le_mul_of_nonneg_left h ht.le, sq_nonneg (t * dist y z - dist x y)]

variable [Fintype E] [Nonempty E] [Fintype A] [Nonempty A]

/-- Cost of moving both sides of the flag distribution to `z`. -/
def joint (R : T → T → ℝ) (u v : E → T) (z : T) : ℝ :=
  𝔼 i, (R z (u i) + R z (v i))

private theorem joint_le (u v : E → Y) (z w : Y) {t : ℝ} (ht : 0 < t) :
    joint dsq u v z ≤ (1 + t) * joint dsq u v w + 2 * (1 + t⁻¹) * dsq z w := by
  have h (i : E) : dsq z (u i) + dsq z (v i) ≤
      (1 + t) * (dsq w (u i) + dsq w (v i)) + 2 * (1 + t⁻¹) * dsq z w := by
    linarith only [young z w (u i) ht, young z w (v i) ht]
  have hh := Finset.expect_le_expect (s := Finset.univ) (fun i _ => h i)
  simpa only [joint, Finset.expect_add_distrib, ← Finset.mul_expect, Fintype.expect_const] using hh

def Tests (R : T → T → ℝ) (s : Fraction → T → T → T) (p : E → A) (l : E → B) : Prop :=
  ∀ (x : A → T) (y : B → T) (b : T) (n : ℕ) (t : ℝ), 0 < t →
    9 * (𝔼 u : Fin (n + 1) → A, joint R (x ∘ p) (y ∘ l) (sampleMean s n (x ∘ u))) ≤
      10 * (1 + t) * (𝔼 i, R (x (p i)) (y (l i))) +
        18 * (1 + t⁻¹) / (n + 1) * (𝔼 i, R b (x i))

omit [Nonempty E] in
private theorem sample_variance (C : Comparison Y) {x : A → Y} {o : Y}
    (ho : Bary x o) (b : Y) (n : ℕ) :
    (𝔼 u : Fin (n + 1) → A, dsq (sampleMean C.seg n (x ∘ u)) o) ≤
      (𝔼 i, dsq b (x i)) / (n + 1) := by
  unfold dsq
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [sampleMean_error C ho n, ho b, sq_nonneg (dist o b)]

theorem Incidence.tests [CompleteSpace Y] {p : E → A} {l : E → B}
    (h : Incidence Y p l) (C : Comparison Y) : Tests dsq C.seg p l := by
  intro x y b n t ht
  obtain ⟨o, ho⟩ := C.bary x
  let J := joint dsq (x ∘ p) (y ∘ l)
  let m := fun u : Fin (n + 1) → A => sampleMean C.seg n (x ∘ u)
  have hJ : 9 * J o ≤ 10 * (𝔼 i, dsq (x (p i)) (y (l i))) := by
    unfold J joint dsq
    rw [Finset.expect_add_distrib]
    exact h.estimate y ho
  have h₁ (u : Fin (n + 1) → A) : J (m u) ≤ (1 + t) * J o + 2 * (1 + t⁻¹) * dsq (m u) o :=
    joint_le _ _ _ _ ht
  have he := Finset.expect_le_expect (s := Finset.univ) (fun u _ => h₁ u)
  simp only [Finset.expect_add_distrib, ← Finset.mul_expect, Fintype.expect_const] at he
  have hv := mul_le_mul_of_nonneg_left (sample_variance C ho b n)
    (show 0 ≤ 18 * (1 + t⁻¹) by positivity)
  have hi := mul_le_mul_of_nonneg_left hJ (show 0 ≤ 1 + t by positivity)
  dsimp only [m, J] at he hi
  simp only [div_eq_mul_inv] at hv ⊢
  linarith only [he, hv, hi]

theorem Tests.incidence {p : E → A} {l : E → B}
    {C : Comparison Y} (h : Tests dsq C.seg p l) : Incidence Y p l := by
  intro x y o ho
  let J := joint dsq (x ∘ p) (y ∘ l)
  let R := 𝔼 i, dsq (x (p i)) (y (l i))
  let V := 𝔼 i, dsq o (x i)
  have htend : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hlim (t : ℝ) (ht : 0 < t) : 9 * J o ≤ 10 * (1 + t) ^ 2 * R := by
    let K := 18 * (2 + t) * (1 + t⁻¹) * V
    have hb (n : ℕ) : 9 * J o ≤ 10 * (1 + t) ^ 2 * R + K * ((n : ℝ) + 1)⁻¹ := by
      let m := fun u : Fin (n + 1) → A => sampleMean C.seg n (x ∘ u)
      have h₁ (u : Fin (n + 1) → A) : J o ≤ (1 + t) * J (m u) + 2 * (1 + t⁻¹) * dsq (m u) o := by
        rw [show dsq (m u) o = dsq o (m u) by simp only [dsq, dist_comm]]
        exact joint_le _ _ _ _ ht
      have he := Finset.expect_le_expect (s := Finset.univ) (fun u _ => h₁ u)
      simp only [Finset.expect_add_distrib, ← Finset.mul_expect, Fintype.expect_const] at he
      have hv := mul_le_mul_of_nonneg_left (sample_variance C ho o n)
        (show 0 ≤ 18 * (1 + t⁻¹) by positivity)
      have hi := mul_le_mul_of_nonneg_left (h x y o n t ht) (show 0 ≤ 1 + t by positivity)
      dsimp only [m, J, K, R, V] at he ⊢
      simp only [div_eq_mul_inv] at hi hv
      linarith only [he, hi, hv]
    simpa using ge_of_tendsto' ((htend.const_mul K).const_add (10 * (1 + t) ^ 2 * R)) hb
  have hf : Continuous (fun t : ℝ => 10 * (1 + t) ^ 2 * R) := by fun_prop
  have hJ : 9 * J o ≤ 10 * R := by
    simpa using ge_of_tendsto' ((hf.tendsto 0).comp htend) (fun n => hlim _ (by positivity))
  simp only [J, joint, R, dsq, Function.comp_apply, Fintype.expect_eq_sum_div_card,
    ← mul_div_assoc, div_le_div_iff_of_pos_right (show 0 < (Fintype.card E : ℝ) by positivity)] at hJ
  exact hJ

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-!
# Completing a table of squared distances on geodesic terms

The table need not separate terms. Metric completion identifies terms
of zero distance and extends both interpolation and the group action.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open scoped BigOperators
open UniformSpace

variable {G Y A B E T : Type*}

theorem Tests.dense [MetricSpace Y] [Fintype E] [Fintype A] {p : E → A} {l : E → B}
    {R : T → T → ℝ} {s : Fraction → T → T → T}
    (h : Tests R s p l) (C : Comparison Y) (f : T → Y)
    (hd : DenseRange f) (hs : ∀ u x y, f (s u x y) = C.seg u (f x) (f y))
    (hr : ∀ x y, dsq (f x) (f y) = R x y) : Tests dsq C.seg p l := by
  intro x y b n t ht
  let P := fun z : (A → Y) × (B → Y) × Y =>
    9 * (𝔼 u : Fin (n + 1) → A,
      joint dsq (z.1 ∘ p) (z.2.1 ∘ l) (sampleMean C.seg n (z.1 ∘ u))) ≤
      10 * (1 + t) * (𝔼 i, dsq (z.1 (p i)) (z.2.1 (l i))) +
        18 * (1 + t⁻¹) / (n + 1) * (𝔼 i, dsq z.2.2 (z.1 i))
  have hclosed : IsClosed {z | P z} := by
    simp only [P, joint, dsq, Fintype.expect_eq_sum_div_card, Function.comp_def]
    exact isClosed_le (by fun_prop) (by fun_prop)
  have h' := (DenseRange.piMap (fun _ : A => hd)).prodMap
    ((DenseRange.piMap (fun _ : B => hd)).prodMap hd)
  refine h'.induction_on (p := P) (x, y, b) hclosed ?_
  rintro ⟨a, c, d⟩
  change P (f ∘ a, f ∘ c, f d)
  have hm (u : Fin (n + 1) → A) :
      sampleMean C.seg n ((f ∘ a) ∘ u) = f (sampleMean s n (a ∘ u)) :=
    (sampleMean_map s C.seg f hs n _).symm
  dsimp only [P]
  simp only [hm, joint, Function.comp_apply, hr]
  exact h a c d n t ht

/-- Comparison and pseudometric laws on a table of squared distances. -/
def Table (R : Term G → Term G → ℝ) : Prop :=
  (∀ x y, 0 ≤ R x y) ∧
  (∀ x, R x x = 0) ∧
  (∀ x y, R x y = R y x) ∧
  (∀ x y z, Real.sqrt (R x z) ≤ Real.sqrt (R x y) + Real.sqrt (R y z)) ∧
  ∀ t x y z, R (.seg t x y) z ≤
    (1 - t.val) * R x z + t.val * R y z - t.val * (1 - t.val) * R x y

private abbrev Table.metric {R : Term G → Term G → ℝ} (h : Table R) :
    PseudoMetricSpace (Term G) where
  dist x y := Real.sqrt (R x y)
  dist_self x := by rw [h.2.1]; exact Real.sqrt_zero
  dist_comm x y := by rw [h.2.2.1]
  dist_triangle := h.2.2.2.1

theorem completion_along [PseudoMetricSpace T] {s : T → T → T} {u : Fraction}
    (h : ∀ x y, Along u x y (s x y)) (x y : Completion T) :
    Along u x y (Completion.map₂ s x y) := by
  intro z
  induction x, y, z using Completion.induction_on₃ with
  | hp =>
    have hc : Continuous (fun a : Completion T × Completion T × Completion T =>
        Completion.map₂ s a.1 a.2.1) := Completion.continuous_map₂ (by fun_prop) (by fun_prop)
    exact isClosed_le (by fun_prop) (by fun_prop)
  | ih x y z =>
    rw [Completion.map₂_coe_coe _ _ _ (uniformContinuous_along s h)]
    simpa only [Completion.dist_eq] using h x y z

/-- An invariant table gives an isometric action on a complete space. -/
theorem Table.realize {G : Type} [Group G] {R : Term G → Term G → ℝ}
    (h : Table R) (hg : ∀ (g : G) x y, R (g • x) (g • y) = R x y) :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : CompleteSpace Y) (_ : MulAction G Y)
      (_ : IsIsometricSMul G Y) (C : Comparison Y) (f : Term G → Y),
      DenseRange f ∧ (∀ t x y, f (.seg t x y) = C.seg t (f x) (f y)) ∧
        (∀ x y, dsq (f x) (f y) = R x y) ∧ ∀ (g : G) x, f (g • x) = g • f x := by
  let := h.metric
  have he (x y : Term G) : dist x y ^ 2 = R x y := Real.sq_sqrt (h.1 x y)
  have hs (u : Fraction) (x y : Term G) : Along u x y (.seg u x y) := by
    intro z
    simp only [he]
    exact h.2.2.2.2 _ _ _ _
  have hi (g : G) : Isometry ((g • ·) : Term G → Term G) :=
    Isometry.of_dist_eq (fun x y => congrArg Real.sqrt (hg g x y))
  have : UniformContinuousConstSMul G (Term G) := ⟨fun g => (hi g).uniformContinuous⟩
  let Y := Completion (Term G)
  have : IsIsometricSMul G Y := ⟨fun g => (hi g).completion_map⟩
  have C : Comparison Y := by
    intro x y t ht ht'
    have ha := completion_along (hs ⟨t, ht, ht'⟩) x y
    exact ⟨_, ha.start, ha⟩
  refine ⟨Y, inferInstance, inferInstance, inferInstance, inferInstance, C, Completion.coe',
    Completion.denseRange_coe, ?_, ?_, Completion.coe_smul⟩
  · intro t x y
    have ha := completion_along (hs t) (x : Y) (y : Y)
    rw [Completion.map₂_coe_coe _ _ _ (uniformContinuous_along _ (hs t))] at ha
    exact ha.unique (C.along _ _ _)
  · intro x y
    exact (congrArg (· ^ 2) (Completion.dist_eq x y)).trans (he x y)

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-! unit 2: OAI.LinearAlgebra.MatrixExponent.Shaving.Defs -/
/-!
# The two compression scales

A wide network counts stations and all their ports. A trivalent network
counts stations and exposed ports. Tables of arity above three must come
from a finite dictionary. The stages may use different dictionary limits
but must all work over the same field.
-/

namespace OAI.LinearAlgebra.MatrixExponent
open Filter

/-- Trivalent size of an exact tensor power with independent exterior bits. -/
def PowerSize {F : Type} [Field F] {a b : Wire} (k : Val a → Val b → F) (d m : ℕ) : Prop :=
  ∃ v, Net F (copies a d) (copies b d) (power k d) v ∧ m = v + d * (wd a + wd b)

/-- The conclusion of Theorem 2.1, uniformly in the starting network. -/
def Compresses (F : Type) [Field F] : Prop :=
  ∀ η : ℝ, 0 < η → ∃ γ : ℝ, 0 < γ ∧ ∀ κ : ℝ, 0 < κ →
    ∀ᶠ n : ℕ in atTop, ∀ (a b : Wire) (k : Val a → Val b → F) (v : ℕ),
      Net F a b k v →
      let e := wd a + wd b
      let m := v + e
      let h : ℝ := Nat.clog 2 n
      n ≤ e → (m : ℝ) ≤ (n : ℝ) ^ (21 / 20 : ℝ) →
      ∃ d m' : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ (n : ℝ) ^ κ ∧ PowerSize k d m' ∧
        (m' : ℝ) ≤ d * ((m : ℝ) * h ^ (-γ) + (e : ℝ) * h ^ η)

/-- A station and port count with at most `B` distinct high-arity labels. -/
def Labeled {K : Type} [Field K] {a b : Wire} (k : Val a → Val b → K)
    (B s u : ℕ) : Prop :=
  ∃ L : Finset (Table K), L.card ≤ B ∧ Wide K u (↑L) a b k s

/-- One application of the table-network lemma in Section 5. -/
def ArityStep (K : Type) [Field K] (n B B' : ℕ) (b δ a ξ : ℝ) : Prop :=
  let h : ℝ := Nat.clog 2 n
  ∀ (x y : Wire) (k : Val x → Val y → K) (s u M : ℕ),
    Labeled k B s u → (u : ℝ) ≤ h ^ b →
    s ≤ M → n ≤ M → (M : ℝ) ≤ (n : ℝ) ^ (11 / 10 : ℝ) →
    ((wd x + wd y : ℕ) : ℝ) ≤ M * h ^ (-(2 * a)) →
    ∃ r s' u' : ℕ, 1 ≤ r ∧ (r : ℝ) ≤ (n : ℝ) ^ ξ ∧
      Labeled (power k r) B' s' u' ∧
      (s' : ℝ) ≤ (M : ℝ) * r * h ^ (-((1 - δ) * a)) ∧
      (u' : ℝ) ≤ h ^ (b + (1 + δ) * a)

/-- Only finitely many arity exponents are needed for a fixed saving. The
field and label limits are chosen before the starting network. -/
def ArityReduction (F : Type) [Field F] : Prop :=
  ∀ δ β : ℝ, 0 < δ → δ ≤ 1 / 10 → 0 < β → β ≤ 1 / 2 →
    ∃ α : ℝ, 0 < α ∧ ∀ (a : ℝ) (J : ℕ), 0 < a → a < α → 0 < J →
      β + (1 + δ) * a * J ≤ 1 / 2 → ∀ ξ : ℝ, 0 < ξ → ∃ C : ℝ, 0 < C ∧
        ∀ᶠ n : ℕ in atTop, ∃ (K : Type) (_ : Field K) (_ : Algebra F K)
          (_ : Module.Finite F K) (B : ℕ → ℕ),
          (Module.finrank F K : ℝ) ≤ C * Real.log (Nat.clog 2 n) ∧
          ∀ j : ℕ, j < J → ArityStep K n (B j) (B (j + 1)) (β + (1 + δ) * a * j) δ a ξ

end OAI.LinearAlgebra.MatrixExponent

/-! unit 3: OAI.LinearAlgebra.MatrixExponent.Shaving.FieldStage -/
section
/-! Logarithmic costs and subpolynomial batch sizes in the compression theorem. -/

open Filter

namespace OAI.LinearAlgebra.MatrixExponent.Shaving

theorem tendsto_height : Tendsto (fun n : ℕ => (Nat.clog 2 n : ℝ)) atTop atTop := by
  have h : Tendsto (Nat.clog 2) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_gt_atTop (2 ^ k)] with n hn
    exact ((Nat.lt_clog_iff_pow_lt (by decide)).2 hn).le
  exact tendsto_natCast_atTop_atTop.comp h

/-- Tables with arity bounded by the square root of the height fit into
batches of size at most any fixed positive power of the input size. -/
theorem batch_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ u : ℕ, (u : ℝ) ≤ (Nat.clog 2 n : ℝ) ^ (1 / 2 : ℝ) →
      (2 : ℝ) ^ u ≤ (n : ℝ) ^ ε := by
  filter_upwards [eventually_gt_atTop 1, tendsto_height.eventually_ge_atTop 2,
    (Real.tendsto_sqrt_atTop.comp tendsto_height).eventually_ge_atTop (2 / ε)]
    with n hn hh hs u hu
  let H := Nat.clog 2 n
  change 2 / ε ≤ Real.sqrt H at hs
  have hpred : (H.pred : ℝ) = (H : ℝ) - 1 := by
    rw [Nat.pred_eq_sub_one, Nat.cast_sub (Nat.clog_pos (by decide) hn), Nat.cast_one]
  have hstep : (u : ℝ) ≤ (H.pred : ℝ) * ε := by
    rw [hpred]
    calc
      (u : ℝ) ≤ Real.sqrt H := by simpa only [Real.sqrt_eq_rpow] using hu
      _ ≤ (H : ℝ) / 2 * ε := by
        have hx := mul_le_mul_of_nonneg_left ((div_le_iff₀ hε).1 hs) (Real.sqrt_nonneg H)
        rw [← mul_assoc, Real.mul_self_sqrt (by positivity)] at hx
        linarith
      _ ≤ ((H : ℝ) - 1) * ε := mul_le_mul_of_nonneg_right (by linarith) hε.le
  calc
    (2 : ℝ) ^ u = (2 : ℝ) ^ (u : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (2 : ℝ) ^ ((H.pred : ℝ) * ε) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hstep
    _ = ((2 : ℝ) ^ H.pred) ^ ε := by rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
    _ ≤ _ := by
      apply Real.rpow_le_rpow (by positivity) _ hε.le
      exact_mod_cast (Nat.pow_pred_clog_lt_self (b := 2) (by decide) hn).le

theorem cost_le (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h : ℝ in atTop, C * (Real.log h) ^ 2 ≤ h ^ ε := by
  have hl := (isLittleO_log_rpow_rpow_atTop 2 hε).const_mul_left C
  filter_upwards [eventually_ge_atTop 0, hl.eventuallyLE] with h hh hle
  rw [Real.rpow_two, Real.norm_of_nonneg (Real.rpow_nonneg hh ε)] at hle
  exact (le_abs_self _).trans hle

end OAI.LinearAlgebra.MatrixExponent.Shaving
end

/-!
# A single finite extension for all width scales

A fixed extension for the local identities must embed into the working
field. Rounding a target cardinality up to a power of its order gives
both the polynomial upper bound and the logarithmic degree bound.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Shaving
open Filter

theorem extension (F L : Type) [Field F] [Field L] [Finite L] [Algebra F L] (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h : ℕ in atTop,
      ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra L K) (_ : Algebra F K)
        (_ : IsScalarTower F L K) (_ : Module.Finite F K),
        A * (1 + h ^ 4) ^ A ≤ Fintype.card K ∧ Fintype.card K ≤ h ^ (5 * A + 2) ∧
        (Module.finrank F K : ℝ) ≤ C * Real.log h := by
  let Q := Nat.card L
  have hQ : 1 < Q := Finite.one_lt_card
  let B := 5 * A + 1
  let C := (Module.finrank F L : ℝ) * (B + 1) / Real.log Q
  have hlog : 0 < Real.log (Q : ℝ) := Real.log_pos (by exact_mod_cast hQ)
  have : Module.Finite F L := Module.Finite.of_finite
  have hdim : 0 < Module.finrank F L := Module.finrank_pos
  refine ⟨C, by unfold C; positivity, ?_⟩
  filter_upwards [eventually_ge_atTop A, eventually_ge_atTop Q] with h hA hq
  have hh : 1 < h := hQ.trans_le hq
  have hb : 0 < B := by dsimp [B]; omega
  have hl : 1 < h ^ B := Nat.one_lt_pow hb.ne' hh
  let n := Nat.clog Q (h ^ B)
  have hn : 0 < n := Nat.clog_pos hQ hl
  have : NeZero n := ⟨hn.ne'⟩
  let p := ringChar L
  have : Fact p.Prime := ⟨CharP.char_is_prime L p⟩
  let K := FiniteField.Extension L p n
  let : Fintype K := Fintype.ofFinite _
  let : Algebra F K := Algebra.compHom K (algebraMap F L)
  have : IsScalarTower F L K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hc : Fintype.card K = Q ^ n := by
    rw [← Nat.card_eq_fintype_card]
    exact FiniteField.natCard_extension L p n
  have hlo : h ^ B ≤ Q ^ n := Nat.le_pow_clog hQ _
  have hhi : Q ^ n ≤ h ^ (B + 1) := by
    rw [show n = n.pred + 1 from (Nat.succ_pred_eq_of_pos hn).symm, pow_succ, pow_succ]
    exact Nat.mul_le_mul (Nat.pow_pred_clog_lt_self hQ hl).le hq
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    Module.Finite.of_finite, ?_, by rwa [hc], ?_⟩
  · rw [hc]
    have hp : 1 + h ^ 4 ≤ h ^ 5 := by
      rw [show h ^ 5 = h * h ^ 4 by ring]
      have := Nat.mul_le_mul_right (h ^ 4) hh
      have := Nat.one_le_pow 4 h (by omega)
      omega
    calc
      _ ≤ h * (h ^ 5) ^ A := Nat.mul_le_mul hA (Nat.pow_le_pow_left hp A)
      _ = h ^ B := by unfold B; rw [pow_succ' h (5 * A), pow_mul]
      _ ≤ _ := hlo
  · have he : (Q : ℝ) ^ n ≤ (h : ℝ) ^ (B + 1 : ℕ) := by exact_mod_cast hhi
    have hd := Real.log_le_log (by positivity) he
    rw [Real.log_pow, Real.log_pow, Nat.cast_add, Nat.cast_one] at hd
    rw [← Module.finrank_mul_finrank F L K, Nat.cast_mul,
      show Module.finrank L K = n from FiniteField.finrank_extension L p n]
    calc
      _ ≤ (Module.finrank F L : ℝ) * ((B + 1) * Real.log h / Real.log Q) :=
        mul_le_mul_of_nonneg_left ((le_div_iff₀ hlog).mpr hd) (by positivity)
      _ = _ := by unfold C; ring

end OAI.LinearAlgebra.MatrixExponent.Shaving
end

section
/-!
# Keeping the working field fixed across stages

Only a finite progression of width exponents is used. Uniformity of
a cutoff in the continuum of possible exponents is unnecessary.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Shaving
open Filter

/-- Enough names to include any polynomial-sized dictionary. -/
def dictionary (n : ℕ) := 2 ^ ((Nat.clog 2 (Nat.clog 2 n)) ^ 2)

/-- One stage, uniformly over fields in the permitted size window. -/
def UniformStage (F : Type) [Field F] : Prop :=
  ∀ δ β : ℝ, 0 < δ → δ ≤ 1 / 10 → 0 < β → β ≤ 1 / 2 →
    ∃ (α : ℝ) (A : ℕ) (L : Type) (_ : Field L) (_ : Finite L) (_ : Algebra F L),
      0 < α ∧ ∀ a b ξ : ℝ, 0 < a → a < α → β ≤ b → b ≤ 1 / 2 → 0 < ξ →
        ∀ᶠ n : ℕ in atTop, ∀ (K : Type) [Field K] [Fintype K] [Algebra L K]
          [Algebra F K] [IsScalarTower F L K], let h := Nat.clog 2 n
          A * (1 + h ^ 4) ^ A ≤ Fintype.card K → Fintype.card K ≤ h ^ (5 * A + 2) →
          ArityStep K n (dictionary n) (dictionary n) b δ a ξ

theorem UniformStage.reduction {F : Type} [Field F] (step : UniformStage F) :
    ArityReduction F := by
  intro δ β hd hd' hb hb'
  obtain ⟨α, A, L, _, _, _, hα, hs⟩ := step δ β hd hd' hb hb'
  refine ⟨α, hα, ?_⟩
  intro a J ha ha' _ hJ ξ hx
  have hs' (j : Fin J) := hs a (β + (1 + δ) * a * j.val) ξ ha ha'
    (le_add_of_nonneg_right (by positivity)) (le_trans (by gcongr; exact j.isLt.le) hJ) hx
  obtain ⟨C, hC, he⟩ := extension F L A
  have ht : Tendsto (Nat.clog 2) atTop atTop := by
    apply tendsto_atTop.2
    intro B
    filter_upwards [tendsto_height.eventually_ge_atTop (B : ℝ)] with n hn
    exact_mod_cast hn
  refine ⟨C, hC, ?_⟩
  filter_upwards [ht.eventually he, eventually_all.mpr hs'] with n hf hu
  obtain ⟨K, _, _, _, _, _, _, hlo, hhi, hdeg⟩ := hf
  exact ⟨K, inferInstance, inferInstance, inferInstance, fun _ => dictionary n, hdeg,
    fun j hj => hu ⟨j, hj⟩ K hlo hhi⟩

end OAI.LinearAlgebra.MatrixExponent.Shaving
end

/-! unit 4: OAI.LinearAlgebra.MatrixExponent.Shaving.Design -/
section
/-!
# Iteration budgets

Work with exponents of two throughout. A grouping of `2^r` blocks
consumes exactly `r` bits of the block index. After `s j` such
groupings there are `2^(M l)` blocks, each descended from stacks
of `2^t` independent copies.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Shaving
open Filter

private theorem round_up (x : ℝ) (hx : 0 ≤ x) (k : ℕ) :
    (2 : ℝ) ^ (x * k) ≤ (2 : ℝ) ^ (k*⌈x⌉₊) ∧ (2 : ℝ) ^ (k*⌈x⌉₊) ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ (x * k) := by
  rw [← Real.rpow_natCast 2 (k*⌈x⌉₊), Nat.cast_mul, ← Real.rpow_natCast 2 k,
    ← Real.rpow_add (by norm_num)]
  have lo := mul_le_mul_of_nonneg_right (Nat.le_ceil x) (Nat.cast_nonneg k)
  have hi := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one hx).le (Nat.cast_nonneg k)
  constructor <;> exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- Set `G=2^g`, `q=2^p`. Choose a round count `j`, stack exponent `t`
and height exponent `l`. The final bound covers the complete replication
cost with group exponent `c(j+1)`, uniformly before seeing any input. -/
theorem stage_parameters (g p c s M : ℕ) (hg : 0 < g) (a b δ ξ : ℝ)
    (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 < b) (hb' : b ≤ 1)
    (hp : (p : ℝ) ≤ g * (1 + δ / 3)) (hξ : 0 < ξ) :
    ∀ᶠ n : ℕ in atTop,
      let h : ℝ := Nat.clog 2 n
      ∃ j t l : ℕ, 0 < j ∧ h ≤ (2 : ℝ) ^ l ∧ (2 : ℝ) ^ l ≤ 2 * h ∧
        h ^ b ≤ (2 : ℝ) ^ t ∧ (2 : ℝ) ^ t ≤ 2 * h ^ b ∧
        h ^ a ≤ (2 : ℝ) ^ (g * j) ∧ (2 : ℝ) ^ (g * j) ≤ (2 : ℝ) ^ g * h ^ a ∧
        (2 : ℝ) ^ (p * j) ≤ (2 : ℝ) ^ p * h ^ ((1 + δ / 3) * a) ∧
        (2 : ℝ) ^ (c * (j + 1)) ≤ (2 : ℝ) ^ (2 * c) * h ^ (c * a) ∧
        (2 : ℝ) ^ (t + M * l + c * (j + 1) * (s * j)) ≤ (n : ℝ) ^ ξ := by
  let K := 2 + 1 / Real.log 2
  let C := (1 + M + c * s : ℝ) * K ^ 2
  have hlog : 0 < Real.log 2 := by positivity
  have hk : 1 ≤ K := by unfold K; linarith [one_div_pos.mpr hlog]
  filter_upwards [tendsto_height.eventually_gt_atTop 1,
    (Real.tendsto_log_atTop.comp tendsto_height).eventually_ge_atTop 1,
    tendsto_height.eventually (cost_le C (by norm_num : (0 : ℝ) < 1 / 2)),
    batch_le hξ] with n hh hl hpoly hbatch
  let h : ℝ := Nat.clog 2 n
  change 1 < h at hh
  change 1 ≤ Real.log h at hl
  let x := Real.log h / Real.log 2
  have hx : 0 < x := div_pos (by linarith) hlog
  have he : (2 : ℝ) ^ x = h := by
    unfold x
    rw [Real.rpow_def_of_pos (by norm_num), mul_div_cancel₀ _ hlog.ne', Real.exp_log (by linarith)]
  have bound (u : ℝ) (hu : 0 ≤ u) (k : ℕ) :
      h ^ (u * k) ≤ (2 : ℝ) ^ (k*⌈x * u⌉₊) ∧ (2 : ℝ) ^ (k*⌈x * u⌉₊) ≤ (2 : ℝ) ^ k * h ^ (u * k) := by
    rw [← he, ← Real.rpow_mul (by norm_num), ← mul_assoc]
    exact round_up _ (mul_nonneg hx.le hu) k
  let v := a / g
  have hgr : (0 : ℝ) < g := Nat.cast_pos.mpr hg
  have hv : 0 < v := div_pos ha hgr
  have hva : v ≤ a := div_le_self ha.le (by exact_mod_cast hg)
  have hvg : v * g = a := div_mul_cancel₀ _ hgr.ne'
  let l := ⌈x * 1⌉₊
  let t := ⌈x * b⌉₊
  let j := ⌈x * v⌉₊
  have hj : 0 < j := Nat.ceil_pos.mpr (mul_pos hx hv)
  have hL : h ≤ (2 : ℝ) ^ l ∧ (2 : ℝ) ^ l ≤ 2 * h := by simpa [l] using bound 1 zero_le_one 1
  have hT : h ^ b ≤ (2 : ℝ) ^ t ∧ (2 : ℝ) ^ t ≤ 2 * h ^ b := by simpa [t] using bound b hb.le 1
  have hG := bound v hv.le g
  rw [hvg] at hG
  refine ⟨j, t, l, hj, hL.1, hL.2, hT.1, hT.2, hG.1, hG.2, ?_, ?_, ?_⟩
  · refine (bound v hv.le p).2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hh.le ?_) (by positivity))
    have := mul_le_mul_of_nonneg_left hp hv.le
    rwa [← mul_assoc, hvg, mul_comm a] at this
  · have hc : v * c ≤ (c : ℝ) * a := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hva (Nat.cast_nonneg _)
    calc
      _ = (2 : ℝ) ^ c * (2 : ℝ) ^ (c * j) := by rw [← pow_add]; congr 1; ring
      _ ≤ (2 : ℝ) ^ c * ((2 : ℝ) ^ c * h ^ ((c : ℝ) * a)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (bound v hv.le c).2.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hh.le hc) (by positivity))
      _ = _ := by rw [← mul_assoc, ← pow_add, ← two_mul]
  · let H := K * Real.log h
    have hH : 1 ≤ H := one_le_mul_of_one_le_of_one_le hk hl
    have small (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) : (⌈x * u⌉₊:ℝ) + 1 ≤ H := by
      have := Nat.ceil_lt_add_one (mul_nonneg hx.le hu)
      have hxu := mul_le_mul_of_nonneg_left hu' hx.le
      have hH' : H = 2 * Real.log h + x := by unfold H K x; ring
      linarith
    have hsq : H ≤ H ^ 2 := by nlinarith
    have ht' : (t : ℝ) ≤ H ^ 2 := by linarith [small b hb.le hb']
    have hl' : (l : ℝ) ≤ H ^ 2 := by linarith [small 1 zero_le_one le_rfl]
    have hj' : (j : ℝ) + 1 ≤ H := small v hv.le (hva.trans ha')
    apply hbatch
    refine le_trans ?_ hpoly
    push_cast
    change (t : ℝ) + M * l + c * (j + 1) * (s * j) ≤ C * (Real.log h) ^ 2
    calc
      _ ≤ H ^ 2 + M * H ^ 2 + c * H * (s * H) := by gcongr; linarith
      _ = _ := by unfold C H; ring

/-- Choose the exponent controlling all group sizes before the height
is known. The factor `C^(j+1)` covers growth in host occurrences. -/
theorem group_exponent (C G q ε : ℝ) (hC : 1 ≤ C) (hG : 1 ≤ G) (hq : 1 ≤ q)
    (hε : 0 < ε) (r₀ : ℝ) :
    ∃ c : ℕ, ∀ i j : ℕ, i ≤ j →
      r₀ ≤ (2 : ℝ) ^ (c * (j + 1)) ∧ C ^ (j + 1) * (q * G) ^ i ≤ ε * (2 : ℝ) ^ (c * (j + 1)) := by
  let B := C * (q * G)
  have hqG := one_le_mul_of_one_le_of_one_le hq hG
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le hC hqG
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  obtain ⟨c, hc, hr, hd⟩ := ((ht.eventually_ge_atTop B).and
    ((ht.eventually_ge_atTop r₀).and (ht.eventually_ge_atTop (B / ε)))).exists
  refine ⟨c, fun i j hij => ?_⟩
  rw [pow_mul]
  have hb := hB.trans hc
  constructor
  · exact hr.trans (by simpa using pow_le_pow_right₀ hb (by omega : 1 ≤ j + 1))
  · calc
      _ ≤ B ^ (j + 1) := by
        rw [show B = C * (q * G) by rfl, mul_pow C]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hqG (hij.trans (Nat.le_succ _))) (by positivity)
      _ = B ^ j * B := pow_succ _ _
      _ ≤ ((2 : ℝ) ^ c) ^ j * ((2 : ℝ) ^ c * ε) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hc j)
          ((div_le_iff₀ hε).mp hd) (by positivity) (by positivity)
      _ = _ := by rw [pow_succ]; ring

/-- Check both admission conditions of round `i`. Here `A` counts all
allocated occurrences at the current grouping step and `T,L` are the
initial scale and total width budget. -/
theorem iteration_slack {D G q C L T A m d h a e ε r : ℝ} {i j : ℕ}
    (hD : 0 < D) (hG : 1 ≤ G) (hq : 1 ≤ q) (hh : 0 < h)
    (dr : 0 < r) (hm : 0 ≤ m) (hd : 0 ≤ d) (hij : i ≤ j)
    (initial : m * d ≤ L) (allocated : A * T ≤ C ^ (j + 1) * L)
    (steps : G ^ j ≤ G * h ^ a) (height : D * G ≤ h ^ a)
    (group : C ^ (j + 1) * (q * G) ^ i ≤ ε * r) (exterior : e ≤ m * h ^ (-(2 * a))) :
    A * (T * q ^ i) / r ≤ ε * (L / G ^ i) ∧ e * d ≤ (L / G ^ i) / D := by
  have hL : 0 ≤ L := (mul_nonneg hm hd).trans initial
  have hg : 0 < G ^ i := pow_pos (zero_lt_one.trans_le hG) _
  constructor
  · rw [← mul_div_assoc, div_le_div_iff₀ dr hg]
    calc
      _ = (A * T) * (q * G) ^ i := by rw [mul_pow]; ring
      _ ≤ (C ^ (j + 1) * L) * (q * G) ^ i := mul_le_mul_of_nonneg_right allocated (by positivity)
      _ = L * (C ^ (j + 1) * (q * G) ^ i) := by ring
      _ ≤ L * (ε * r) := mul_le_mul_of_nonneg_left group hL
      _ = _ := by ring
  · rw [le_div_iff₀ hD, le_div_iff₀ hg]
    have hcap : D * G ^ i ≤ h ^ (2 * a) := calc
      _ ≤ D * (G * h ^ a) := mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hG hij).trans steps) hD.le
      _ ≤ h ^ a * h ^ a := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right height (by positivity)
      _ = _ := by rw [← Real.rpow_add hh, ← two_mul]
    calc
      _ = (e * d) * (D * G ^ i) := by ring
      _ ≤ (m * h ^ (-(2 * a)) * d) * h ^ (2 * a) :=
        mul_le_mul (mul_le_mul_of_nonneg_right exterior hd) hcap (by positivity) (by positivity)
      _ = m * d := by rw [mul_right_comm m, mul_assoc, ← Real.rpow_add hh]; simp
      _ ≤ _ := initial

end OAI.LinearAlgebra.MatrixExponent.Shaving
end

section
/-!
# Volume and arity at the end of a stage

The iteration saves `h^a` in total width. Split the logarithmic slack
`aδ` between the descriptions, the cost of realizing the transcript, and
the remaining constant factors.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Shaving
open Filter

/-- Any fixed power of the logarithm fits in any positive power budget. -/
theorem polylog_le (C : ℝ) (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h : ℝ in atTop, C * (Real.log h) ^ r ≤ h ^ ε := by
  have hl := (isLittleO_log_rpow_rpow_atTop r hε).const_mul_left C
  filter_upwards [eventually_ge_atTop 0, hl.eventuallyLE] with h hh ht
  rw [Real.rpow_natCast, Real.norm_of_nonneg (Real.rpow_nonneg hh ε)] at ht
  exact (le_abs_self _).trans ht

/-- Quasipolynomial work in the height uses at most `1/h` of a linear
input-size budget. -/
theorem assembly_remainder (C : ℝ) (r : ℕ) :
    ∀ᶠ n : ℕ in atTop, let h : ℝ := Nat.clog 2 n
      (2 : ℝ) ^ (C * (Real.log h) ^ r) * h ≤ n := by
  filter_upwards [tendsto_height.eventually_gt_atTop 1,
    tendsto_height.eventually (polylog_le (3*|C|) r (by norm_num : (0 : ℝ) < 1 / 2)),
    tendsto_height.eventually (polylog_le (3 / Real.log 2) 1 (by norm_num : (0 : ℝ) < 1 / 2)),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2) |>.comp tendsto_height).eventually_ge_atTop 3,
    batch_le (by norm_num : (0 : ℝ) < 1)] with n hh h₁ h₂ h₃ hb
  let h : ℝ := Nat.clog 2 n
  change 1 < h at hh
  change 3*|C| * (Real.log h) ^ r ≤ h ^ (1 / 2 : ℝ) at h₁
  change 3 / Real.log 2 * (Real.log h) ^ 1 ≤ h ^ (1 / 2 : ℝ) at h₂
  change 3 ≤ h ^ (1 / 2 : ℝ) at h₃
  let x := |C| * (Real.log h) ^ r + Real.log h / Real.log 2
  have hlog : 0 < Real.log h := Real.log_pos hh
  have hx : 0 ≤ x := by unfold x; positivity
  have he : (2 : ℝ) ^ (Real.log h / Real.log 2) = h := by
    rw [Real.rpow_def_of_pos (by norm_num), mul_div_cancel₀ _ (by positivity),
      Real.exp_log (by linarith)]
  have hsmall : (⌈x⌉₊:ℝ) ≤ h ^ (1 / 2 : ℝ) := by
    refine (Nat.ceil_lt_add_one hx).le.trans ?_
    unfold x
    simp only [pow_one, div_eq_mul_inv] at h₂ ⊢
    linarith
  calc
    _ ≤ (2 : ℝ) ^ x := by
      unfold x
      rw [Real.rpow_add (by norm_num), he]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))) (by positivity)
    _ ≤ (2 : ℝ)^⌈x⌉₊ := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
    _ ≤ _ := by simpa only [Real.rpow_one] using hb _ hsmall

/-- `P` is the processor count, `V` the record volume, `m` the input size,
`S` the initial block count and `d` the replication factor. The five volume
terms are common work, short control, terminal payloads, exposed bits,
and the subpolynomial additive error. -/
theorem assembly_saving {h m S d K P V size arity a b C C₀ C₂ M δ : ℝ}
    (hh : 1 ≤ h) (hm : 0 ≤ m) (hS : 0 ≤ S) (hd : S * h ^ b ≤ d)
    (hK : 0 ≤ K) (ha : 0 ≤ a) (ha' : a ≤ 1) (hδ : 0 < δ)
    (hC : C * a + 2 * a ≤ b) (h₀ : C₀ ≤ M) (h₂ : C₂ ≤ M) :
    let τ := a * δ / 3
    7 * K ≤ h ^ τ →
    P ≤ m * S * h ^ (C * a + τ) / h ^ M →
    V ≤ P * h ^ C₂ + m * S * h ^ (C * a + τ) + m * d * h ^ (-a + τ) + m * d * h ^ (-(2 * a) + τ) + m * d / h →
    size ≤ K * (P * h ^ C₀ + V * h ^ τ + m * d / h) →
    arity ≤ K * (h ^ (b + (1 + δ / 3) * a) + h ^ (C * a + τ)) →
    size ≤ m * d * h ^ (-((1 - δ) * a)) ∧ arity ≤ h ^ (b + (1 + δ) * a) := by
  intro τ large processors volume work key
  have ht : 0 ≤ τ := by unfold τ; positivity
  have hh' : 0 < h := zero_lt_one.trans_le hh
  have hd' : 0 ≤ d := (mul_nonneg hS (by positivity)).trans hd
  let z := m * d * h ^ (-a + τ)
  have hz : 0 ≤ z := by unfold z; positivity
  have ctrl : m * S * h ^ (C * a + τ) ≤ z := calc
    _ ≤ m * S * h ^ (b + (-a + τ)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hh (by linarith)) (by positivity)
    _ = m * (S * h ^ b) * h ^ (-a + τ) := by rw [Real.rpow_add hh']; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hm) (by positivity)
  have setup (r : ℝ) (hr : r ≤ M) : P * h ^ r ≤ z := calc
    _ ≤ (m * S * h ^ (C * a + τ) / h ^ M) * h ^ r := mul_le_mul_of_nonneg_right processors (by positivity)
    _ ≤ (m * S * h ^ (C * a + τ) / h ^ M) * h ^ M :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hh hr) (by positivity)
    _ ≤ _ := by rw [div_mul_cancel₀ _ (by positivity)]; exact ctrl
  have ext : m * d * h ^ (-(2 * a) + τ) ≤ z :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hh (by linarith)) (by positivity)
  have rem : m * d / h ≤ z := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hh (by linarith)) (by positivity)
  have hV : V ≤ 5 * z := by
    change V ≤ _ + _ + z + _ + _ at volume
    linarith [setup C₂ h₂]
  have hτ : 1 ≤ h ^ τ := Real.one_le_rpow hh ht
  constructor
  · calc
      _ ≤ K * (P * h ^ C₀ + V * h ^ τ + m * d / h) := work
      _ ≤ 7 * K * z * h ^ τ := by
        have hvol := mul_le_mul_of_nonneg_right hV (by positivity : 0 ≤ h ^ τ)
        have hx := le_mul_of_one_le_right hz hτ
        have := mul_le_mul_of_nonneg_left
          (show P * h ^ C₀ + V * h ^ τ + m * d / h ≤ 7 * z * h ^ τ by linarith [setup C₀ h₀]) hK
        linarith
      _ ≤ h ^ τ * z * h ^ τ := by gcongr
      _ = _ := by
        rw [show -((1 - δ) * a) = τ + (-a + τ) + τ by unfold τ; ring,
          Real.rpow_add hh', Real.rpow_add hh']
        unfold z; ring
  · let e := b + (1 + δ / 3) * a
    have hx : C * a + τ ≤ e := by unfold e τ; linarith
    have hinc : h ^ (C * a + τ) ≤ h ^ e := Real.rpow_le_rpow_of_exponent_le hh hx
    calc
      _ ≤ K * (h ^ e + h ^ (C * a + τ)) := key
      _ ≤ K * (h ^ e + h ^ e) := by gcongr
      _ = (2 * K) * h ^ e := by ring
      _ ≤ h ^ τ * h ^ e := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ _ := by
        rw [← Real.rpow_add hh']
        apply Real.rpow_le_rpow_of_exponent_le hh
        unfold e τ at *
        linarith

end OAI.LinearAlgebra.MatrixExponent.Shaving
end

section
/-!
# Dyadic parameters of one round

Write `D = 2^d`, `G = 2^g`, `q = 2^p`. Run exactly `2g` beats.
Any fixed power of the logarithm of `D` fits into both `G` and `q/G`.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Shaving
open Filter

private theorem absorbs_power (K : ℝ) (r : ℕ) :
    ∀ᶠ t : ℕ in atTop, K * (t : ℝ) ^ r ≤ (2 : ℝ) ^ t := by
  have h := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) r
    (by norm_num : (1 : ℝ) < 2)).const_mul_left K
  filter_upwards [h.eventuallyLE] with t ht
  exact (le_abs_self _).trans (by simpa using ht)

/-- The beat multiplier and all logarithmic losses are independent of
`D`. The lower cutoff on its logarithm is arbitrary. -/
theorem choose_round {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (B K : ℝ)
    (hK : 0 ≤ K) (r d₀ : ℕ) :
    ∃ d g p : ℕ, d₀ ≤ d ∧ 0 < g ∧ 100 * g ≤ d ∧
      B ^ (2 * g) ≤ ((2 : ℝ) ^ d) ^ (1 / 100 : ℝ) ∧
      (g : ℝ) * (1 + δ / 4) ≤ p ∧ (p : ℝ) ≤ g * (1 + δ / 3) ∧
      2 * K * (1 + d) ^ r ≤ (2 : ℝ) ^ g ∧ 2 * K * (1 + d) ^ r * (2 : ℝ) ^ g ≤ (2 : ℝ) ^ p := by
  let e := ⌈3 / δ⌉₊
  have he : 0 < e := Nat.ceil_pos.mpr (by positivity)
  have he₁ : 3 ≤ (e : ℝ) * δ := (div_le_iff₀ hδ).mp (Nat.le_ceil _)
  have he₂ : (e : ℝ) * δ ≤ 4 := by
    have := mul_le_mul_of_nonneg_right
      (Nat.ceil_lt_add_one (by positivity : 0 ≤ 3 / δ)).le hδ.le
    rw [add_mul, div_mul_cancel₀ _ hδ.ne', one_mul] at this
    exact this.trans (by linarith)
  obtain ⟨b, hb, hB⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually_ge_atTop (B ^ 2))).exists
  let f := 100 * b * e
  obtain ⟨t, ht, hpoly⟩ := ((eventually_gt_atTop d₀).and
    (absorbs_power (2 * K * (1 + f) ^ r) r)).exists
  let g := e * t
  let d := f * t
  let p := g + t
  have htg : t ≤ g := Nat.le_mul_of_pos_left _ he
  have hd : d = 100 * (b * g) := by simp [d, f, g, mul_assoc]
  have hgd : 100 * g ≤ d := by rw [hd]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hb)
  have hc : 2 * K * (1 + d) ^ r ≤ (2 : ℝ) ^ t := by
    refine le_trans ?_ hpoly
    rw [mul_assoc (2 * K), ← mul_pow]
    gcongr
    have : (1 : ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
    simp only [d, Nat.cast_mul]
    linarith
  refine ⟨d, g, p, by omega, by omega, hgd, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pow_mul]
    calc
      _ ≤ ((2 : ℝ) ^ b) ^ g := pow_le_pow_left₀ (sq_nonneg B) hB _
      _ = _ := by
        rw [← pow_mul, ← Real.rpow_natCast_mul (by norm_num), ← Real.rpow_natCast 2 (b * g), hd]
        congr 1
        push_cast
        ring
  · have := mul_le_mul_of_nonneg_right he₂ (Nat.cast_nonneg t)
    simp only [p, g, Nat.cast_add, Nat.cast_mul]
    linarith
  · have := mul_le_mul_of_nonneg_right he₁ (Nat.cast_nonneg t)
    simp only [p, g, Nat.cast_add, Nat.cast_mul]
    linarith
  · exact hc.trans (pow_le_pow_right₀ (by norm_num) htg)
  · rw [show p = t + g by simp [p, add_comm], pow_add]
    exact mul_le_mul_of_nonneg_right hc (by positivity)

end OAI.LinearAlgebra.MatrixExponent.Shaving
end

/-! unit 5: OAI.LinearAlgebra.MatrixExponent.Specialization -/
/-!
# Specializing a rank decomposition

A maximal ideal containing the kernel of polynomial evaluation at the
decomposition coefficients preserves all their equations. Over the integers
the residue field is finite. Over a base field it is a finite extension.
-/

universe u v

namespace OAI.LinearAlgebra.MatrixExponent

private theorem int_jacobson : IsJacobsonRing ℤ := by
  apply isJacobsonRing_iff_prime_eq.mpr
  intro P hP
  by_cases hp : P = ⊥
  · subst P
    apply bot_unique
    intro x hx
    change x = 0
    -- The only integer x for which 3x + 1 is a unit is zero.
    have hu := Int.isUnit_iff.mp (Ideal.mem_jacobson_bot.mp hx 3)
    omega
  · have : P.IsMaximal := Ring.HasFiniteQuotients.maximalOfPrime hp
    exact Ideal.jacobson_eq_self_of_isMaximal

/-- A field finitely generated as a ring is finite. -/
private theorem finite_field_of_finiteType (k : Type*) [Field k] [Algebra ℤ k]
    [Algebra.FiniteType ℤ k] : Finite k := by
  cases Subsingleton.elim (inferInstance : Algebra ℤ k) (Ring.toIntAlgebra k)
  have := int_jacobson
  have := finite_of_finite_type_of_isJacobsonRing ℤ k
  let p : Ideal ℤ := (⊥ : Ideal k).under ℤ
  have hp : p.IsMaximal := Ideal.IsMaximal.under ℤ (⊥ : Ideal k)
  have : Finite (ℤ ⧸ p) := Ring.HasFiniteQuotients.finiteQuotient
    (Ring.ne_bot_of_isMaximal_of_not_isField hp Int.not_isField)
  have : Module.Finite (ℤ ⧸ p) (k ⧸ (⊥ : Ideal k)) :=
    Module.Finite.of_restrictScalars_finite ℤ _ _
  have : Finite (k ⧸ (⊥ : Ideal k)) := Module.finite_of_finite (ℤ ⧸ p)
  exact Finite.of_equiv _ (RingEquiv.quotientBot k).toEquiv

namespace Rectangle

/-- Rank witnesses over a field can be realized over a field of finite type
over any base ring mapping into the given field. -/
theorem finiteTypeWeighted {R : Type u} {K : Type v} [CommRing R] [Field K]
    (φ : R →+* K) {i j k r : ℕ} (w : Fin i → Fin j → Fin k → R)
    (h : WeightedRankLE (fun a b c => φ (w a b c)) r) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra R L) (_ : Algebra.FiniteType R L),
      WeightedRankLE (fun a b c => algebraMap R L (w a b c)) r := by
  classical
  obtain ⟨a, b, c, habc⟩ := h
  let S := MvPolynomial (Fin r × (Pos i k ⊕ Pos k j ⊕ Pos i j)) R
  let X (l : Fin r) (x : Pos i k) : S := MvPolynomial.X (l, .inl x)
  let Y (l : Fin r) (y : Pos k j) : S := MvPolynomial.X (l, .inr (.inl y))
  let Z (l : Fin r) (z : Pos i j) : S := MvPolynomial.X (l, .inr (.inr z))
  let f : S →+* K := MvPolynomial.eval₂Hom φ
    (fun u ↦ Sum.elim (a u.1) (Sum.elim (b u.1) (c u.1)) u.2)
  obtain ⟨m, hm, hker⟩ := Ideal.exists_le_maximal (RingHom.ker f) (RingHom.ker_ne_top f)
  let : Field (S ⧸ m) := Ideal.Quotient.field m
  let g := Ideal.Quotient.mk m
  refine ⟨S ⧸ m, inferInstance, inferInstance, inferInstance,
    fun l x ↦ g (X l x), fun l y ↦ g (Y l y), fun l z ↦ g (Z l z), ?_⟩
  intro x y z
  let t : S := ∑ l : Fin r, X l x * Y l y * Z l z
  let d : S := if x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2 then MvPolynomial.C (w x.1 y.2 x.2) else 0
  have hf : f t = f d := by
    simpa [t, d, apply_ite f, f, X, Y, Z, S] using habc x y z
  have hg : g t = g d := Ideal.Quotient.eq.mpr (hker (by
    change f (t - d) = 0
    rw [map_sub, hf, sub_self]))
  have hc (a : R) : g (MvPolynomial.C a) = algebraMap R (S ⧸ m) a := rfl
  simpa only [t, d, map_sum, map_mul, apply_ite g, hc, map_zero] using hg

theorem finiteTypeRank {R : Type u} {K : Type v} [CommRing R] [Field K]
    (φ : R →+* K) {i j k r : ℕ} (h : RankLE K i j k r) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra R L) (_ : Algebra.FiniteType R L),
      RankLE L i j k r := by
  obtain ⟨L, _, _, _, hL⟩ := finiteTypeWeighted φ (fun _ _ _ => 1) (by
    simpa only [map_one, WeightedRankLE, RankLE] using h)
  exact ⟨L, inferInstance, inferInstance, inferInstance, by
    simpa only [map_one, WeightedRankLE, RankLE] using hL⟩

/-- Specialization preserves all three side lengths and the number of summands. -/
theorem specializeRank {F : Type*} [Field F] {i j k r : ℕ} (h : RankLE F i j k r) :
    ∃ (K : Type) (_ : Field K) (_ : Finite K), RankLE K i j k r := by
  obtain ⟨K, _, _, _, hK⟩ := finiteTypeRank (Int.castRingHom F) h
  exact ⟨K, inferInstance, finite_field_of_finiteType K, hK⟩

/-- A rank bound over an arbitrary extension holds over some finite extension. -/
theorem finiteExtensionRank {F : Type u} {K : Type v} [Field F] [Field K] [Algebra F K]
    {i j k r : ℕ} (h : RankLE K i j k r) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra F L) (_ : Module.Finite F L), RankLE L i j k r := by
  obtain ⟨L, _, _, _, hL⟩ := finiteTypeRank (algebraMap F K) h
  exact ⟨L, inferInstance, inferInstance, finite_of_finite_type_of_isJacobsonRing F L, hL⟩

end Rectangle

theorem finiteTypeRank {R : Type u} {K : Type v} [CommRing R] [Field K]
    (φ : R →+* K) {n r : ℕ} (h : RankLE K n r) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra R L) (_ : Algebra.FiniteType R L),
      RankLE L n r :=
  Rectangle.finiteTypeRank φ h

theorem specializeRank {F : Type*} [Field F] {n r : ℕ} (h : RankLE F n r) :
    ∃ (k : Type) (_ : Field k) (_ : Finite k), RankLE k n r :=
  Rectangle.specializeRank h

theorem finiteExtensionRank {F : Type u} {K : Type v} [Field F] [Field K] [Algebra F K]
    {n r : ℕ} (h : RankLE K n r) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra F L) (_ : Module.Finite F L), RankLE L n r :=
  Rectangle.finiteExtensionRank h

end OAI.LinearAlgebra.MatrixExponent


