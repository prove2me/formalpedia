-- Prove2me | solution 1 for SolvableHyperfinite.solvableOrbit_hyperfinite
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-14T04:52:28.853236+00:00
-- url     : https://prove2.me/submissions/04bc3957-98d6-476d-9afc-be9f4037141d

import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Logic.Relation
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Set.Card
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Option
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Int.DivMod
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Pointwise.Set.Finite
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.WellFounded
import Mathlib.Tactic.Ring
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.Solvable
import Mathlib.Order.Interval.Finset.Nat
import Definitions.hex_d4.hex_f8.Def_HellmanLevy_CBER_IsHyperfinite

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/- Source module MetabelianProof.CutCubes -/
section
namespace MetabelianHyperfinite.Cut

/-- A half-open integral cube enlarged in each direction. -/
def InCube {I : Type*} (side margin : ℕ) (c q : I → ℤ) : Prop :=
  ∀ i, (side : ℤ) * c i - (margin : ℤ) ≤ q i ∧
    q i < (side : ℤ) * (c i + 1) + (margin : ℤ)

/-- Pointwise distance in the maximum norm. This definition includes the empty
coordinate set without needing a separate convention for its maximum. -/
def Close {I : Type*} (r : ℕ) (x y : I → ℤ) : Prop :=
  ∀ i, |x i - y i| ≤ (r : ℤ)

/-- The cube coordinate at a positive mesh size. -/
def cubeOf {I : Type*} (side : ℕ) (q : I → ℤ) : I → ℤ :=
  fun i => q i / (side : ℤ)

/-- Two cubes have the same parity when their coordinate indices agree modulo two. -/
def SameParity {I : Type*} (c c' : I → ℤ) : Prop :=
  ∀ i, c i % 2 = c' i % 2

theorem inCube_cubeOf {I : Type*} {p : ℕ} (hp : 0 < p) (q : I → ℤ) :
    InCube p 0 (cubeOf p q) q := by
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  intro i
  have hmod := Int.emod_nonneg (q i) (ne_of_gt hp')
  have hlt := Int.emod_lt_of_pos (q i) hp'
  have he := Int.emod_add_mul_ediv (q i) (p : ℤ)
  change p * (q i / p) - 0 ≤ q i ∧ q i < p * (q i / p + 1) + 0
  rw [mul_add, mul_one]
  constructor <;> omega

theorem close_symm {I : Type*} {r : ℕ} {x y : I → ℤ} (h : Close r x y) :
    Close r y x := by
  intro i
  rw [abs_sub_comm]
  exact h i

theorem inCube_enlarge {I : Type*} {p e r : ℕ} {c x y : I → ℤ}
    (hx : InCube p e c x) (hxy : Close r x y) :
    InCube p (e + r) c y := by
  intro i
  have h := abs_le.mp (hxy i)
  have hc := hx i
  push_cast
  constructor <;> omega

theorem close_of_sameCube {I : Type*} {p e : ℕ} {c x y : I → ℤ}
    (hx : InCube p e c x) (hy : InCube p e c y) :
    Close (p + 2 * e) x y := by
  intro i
  have hx' := hx i
  have hy' := hy i
  apply abs_le.mpr
  push_cast
  rw [mul_add, mul_one] at hx' hy'
  constructor <;> omega

private theorem impossible_inCube_gap {p e r : ℕ} {c c' x y : ℤ}
    (hr : 2 * e + r < p)
    (hgap : c + 2 ≤ c')
    (hx : x < (p : ℤ) * (c + 1) + (e : ℤ))
    (hy : (p : ℤ) * c' - (e : ℤ) ≤ y)
    (hxy : |x - y| ≤ (r : ℤ)) : False := by
  have h := mul_le_mul_of_nonneg_left hgap (Int.natCast_nonneg p)
  have hr' : (2 : ℤ) * e + r < p := by exact_mod_cast hr
  have hh := (abs_le.mp hxy).1
  rw [mul_add, mul_one] at hx
  rw [mul_add] at h
  omega

/-- Points in distinct enlarged cubes of one parity are farther apart than
the margin between the cubes. -/
theorem cube_eq_of_close_of_sameParity {I : Type*} {p e r : ℕ} {c c' x y : I → ℤ}
    (hMargin : 2 * e + r < p) (hx : InCube p e c x) (hy : InCube p e c' y)
    (hParity : SameParity c c') (hxy : Close r x y) : c = c' := by
  funext i
  by_contra hNe
  have hi := hParity i
  rcases lt_or_gt_of_ne hNe with hlt | hgt
  · exact impossible_inCube_gap hMargin (by omega) (hx i).2 (hy i).1 (hxy i)
  · exact impossible_inCube_gap hMargin (by omega) (hy i).2 (hx i).1 ((close_symm hxy) i)

end MetabelianHyperfinite.Cut
end

/- Source module MetabelianProof.CutNear -/
section
namespace LocalHirschHyperfinite

open Set

/-- An integer-valued extended orbit metric, encoded by its closed balls.
The maps enumerate possible displacements. Uniform finiteness of each ball
is kept separate from this countable enumeration. -/
structure BorelNear (X : Type*) [MeasurableSpace X] where
  near : ℕ → X → X → Prop
  refl : ∀ r x, near r x x
  symm : ∀ r {x y}, near r x y → near r y x
  mono : ∀ {r s}, r ≤ s → ∀ {x y}, near r x y → near s x y
  triangle : ∀ {r s x y z}, near r x y → near s y z → near (r+s) x z
  zero : ∀ {x y}, near 0 x y → x = y
  borel : ∀ r, MeasurableSet {p : X × X | near r p.1 p.2}
  moves : ℕ → X → X
  measurable_moves : ∀ i, Measurable (moves i)
  moves_cover : ∀ {r x y}, near r x y → ∃ i, moves i x = y
  uniformly_finite : ∀ r, ∃ N : ℕ, ∀ x, ∃ t : Finset X, t.card ≤ N ∧
    ∀ y, near r x y → y ∈ t

namespace BorelNear

variable {X : Type*} [MeasurableSpace X] (D : BorelNear X)

def bounded (A : Set X) (r : ℕ) : Prop :=
  ∀ ⦃x y⦄, x ∈ A → y ∈ A → D.near r x y

def ball (x : X) (r : ℕ) : Set X := {y | D.near r x y}

def thicken (A : Set X) (r : ℕ) : Set X :=
  {x | ∃ y ∈ A, D.near r x y}

theorem subset_thicken (A : Set X) (r : ℕ) : A ⊆ D.thicken A r :=
  fun x hx => ⟨x,hx,D.refl r x⟩

theorem thicken_mono_set {A B : Set X} (h : A ⊆ B) (r : ℕ) :
    D.thicken A r ⊆ D.thicken B r :=
  fun _ ⟨y,hy,hxy⟩ => ⟨y,h hy,hxy⟩

theorem thicken_mono_radius (A : Set X) {r s : ℕ} (h : r ≤ s) :
    D.thicken A r ⊆ D.thicken A s :=
  fun _ ⟨y,hy,hxy⟩ => ⟨y,hy,D.mono h hxy⟩

theorem thicken_thicken (A : Set X) (r s : ℕ) :
    D.thicken (D.thicken A r) s ⊆ D.thicken A (s+r) := by
  rintro x ⟨y,⟨z,hz,hyz⟩,hxy⟩
  exact ⟨z,hz,D.triangle hxy hyz⟩

def edge (r : ℕ) (A : Set X) (x y : X) : Prop :=
  x ∈ A ∧ y ∈ A ∧ D.near r x y

/-- Reachability by finitely many radius-r steps internal to A. -/
def comp (r : ℕ) (A : Set X) (x y : X) : Prop :=
  x ∈ A ∧ Relation.ReflTransGen (D.edge r A) x y

theorem comp_start {r : ℕ} {A : Set X} {x y : X} (h : D.comp r A x y) : x ∈ A :=
  h.1

theorem comp_end {r : ℕ} {A : Set X} {x y : X} (h : D.comp r A x y) : y ∈ A := by
  rcases h with ⟨hx,h⟩
  cases h
  · exact hx
  · exact ‹D.edge r A _ _›.2.1

theorem comp_refl {r : ℕ} {A : Set X} {x : X} (h : x ∈ A) : D.comp r A x x :=
  ⟨h,.refl⟩

theorem comp_single {r : ℕ} {A : Set X} {x y : X}
    (hx : x ∈ A) (hy : y ∈ A) (h : D.near r x y) : D.comp r A x y :=
  ⟨hx,.single ⟨hx,hy,h⟩⟩

theorem comp_trans {r : ℕ} {A : Set X} {x y z : X}
    (h : D.comp r A x y) (h' : D.comp r A y z) : D.comp r A x z :=
  ⟨h.1,h.2.trans h'.2⟩

theorem comp_symm {r : ℕ} {A : Set X} {x y : X}
    (h : D.comp r A x y) : D.comp r A y x := by
  refine ⟨D.comp_end h,?_⟩
  rcases h with ⟨_,h⟩
  induction h with
  | refl => exact .refl
  | tail h e ih => exact (Relation.ReflTransGen.single ⟨e.2.1,e.1,D.symm r e.2.2⟩).trans ih

theorem comp_map {Y : Type*} [MeasurableSpace Y] {B : BorelNear Y}
    {A : Set X} {U : Set Y} {r s : ℕ} (f : X → Y) (hf : MapsTo f A U)
    (hstep : ∀ ⦃x y⦄, x ∈ A → y ∈ A → D.near r x y → B.near s (f x) (f y))
    {x y : X} (h : D.comp r A x y) : B.comp s U (f x) (f y) := by
  refine ⟨hf h.1,?_⟩
  rcases h with ⟨_,h⟩
  induction h with
  | refl => exact .refl
  | tail h e ih => exact ih.tail ⟨hf e.1,hf e.2.1,hstep e.1 e.2.1 e.2.2⟩

theorem comp_mono {A B : Set X} {r s : ℕ} (h : A ⊆ B) (hrs : r ≤ s)
    {x y : X} (hp : D.comp r A x y) : D.comp s B x y := by
  apply D.comp_map (id : X → X) h _ hp
  intro u v _ _ huv
  exact D.mono hrs huv

def boundComp (A : Set X) (r b : ℕ) : Prop :=
  ∀ ⦃x y⦄, D.comp r A x y → D.near b x y

theorem boundComp_mono {A B : Set X} {r s b c : ℕ}
    (hAB : A ⊆ B) (hrs : r ≤ s) (hbc : b ≤ c) (h : D.boundComp B s b) :
    D.boundComp A r c := by
  intro x y hxy
  exact D.mono hbc (h (D.comp_mono hAB hrs hxy))

theorem exists_near_of_comp {A : Set X} {r : ℕ} {x y : X} (h : D.comp r A x y) :
    ∃ n, D.near n x y := by
  rcases h with ⟨_,h⟩
  induction h with
  | refl => exact ⟨0,D.refl 0 x⟩
  | tail h e ih =>
    obtain ⟨k,hk⟩ := ih
    exact ⟨k+r,D.triangle hk e.2.2⟩

theorem ball_finite (r : ℕ) (x : X) : (D.ball x r).Finite := by
  obtain ⟨_,h⟩ := D.uniformly_finite r
  obtain ⟨t,_,ht⟩ := h x
  exact t.finite_toSet.subset (fun y hy => ht y hy)

theorem measurableSet_ball (r : ℕ) (x : X) : MeasurableSet (D.ball x r) :=
  (D.borel r).preimage (measurable_const.prodMk measurable_id)

theorem measurableSet_thicken {A : Set X} (hA : MeasurableSet A) (r : ℕ) :
    MeasurableSet (D.thicken A r) := by
  have heq : D.thicken A r = ⋃ i : ℕ,
      {x | D.moves i x ∈ A ∧ D.near r x (D.moves i x)} := by
    ext x
    simp only [thicken,mem_ofPred_eq,mem_iUnion]
    constructor
    · rintro ⟨y,hy,hxy⟩
      obtain ⟨i,rfl⟩ := D.moves_cover hxy
      exact ⟨i,hy,hxy⟩
    · rintro ⟨i,hi,hxy⟩
      exact ⟨D.moves i x,hi,hxy⟩
  rw [heq]
  apply MeasurableSet.iUnion
  intro i
  exact (hA.preimage (D.measurable_moves i)).inter
    ((D.borel r).preimage (measurable_id.prodMk (D.measurable_moves i)))

private def traceEnd (D : BorelNear X) : List ℕ → X → X
  | [], x => x
  | i :: w, x => traceEnd D w (D.moves i x)

private def traceGood (D : BorelNear X) (r : ℕ) (A : Set X) : List ℕ → X → Prop
  | [], x => x ∈ A
  | i :: w, x => x ∈ A ∧ D.near r x (D.moves i x) ∧ traceGood D r A w (D.moves i x)

private theorem measurable_traceEnd (w : List ℕ) : Measurable (D.traceEnd w) := by
  induction w with
  | nil => exact measurable_id
  | cons i w ih => exact ih.comp (D.measurable_moves i)

private theorem measurableSet_traceGood {A : Set X} (hA : MeasurableSet A)
    (r : ℕ) (w : List ℕ) : MeasurableSet {x | D.traceGood r A w x} := by
  induction w with
  | nil => exact hA
  | cons i w ih =>
    exact hA.inter (((D.borel r).preimage (measurable_id.prodMk (D.measurable_moves i))).inter
      (ih.preimage (D.measurable_moves i)))

private theorem traceGood_start {r : ℕ} {A : Set X} {w : List ℕ} {x : X}
    (h : D.traceGood r A w x) : x ∈ A := by
  cases w with
  | nil => exact h
  | cons => exact h.1

private theorem comp_of_traceGood {r : ℕ} {A : Set X} {w : List ℕ} {x : X}
    (h : D.traceGood r A w x) : D.comp r A x (D.traceEnd w x) := by
  induction w generalizing x with
  | nil => exact D.comp_refl h
  | cons i w ih =>
    exact D.comp_trans (D.comp_single h.1 (D.traceGood_start h.2.2) h.2.1) (ih h.2.2)

private theorem exists_trace_of_comp {r : ℕ} {A : Set X} {x y : X}
    (h : D.comp r A x y) :
    ∃ w : List ℕ, D.traceGood r A w x ∧ D.traceEnd w x = y := by
  rcases h with ⟨hx,h⟩
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[],hx,rfl⟩
  | head e h ih =>
    have hh : _ := e.2.1
    obtain ⟨w,hw,he⟩ := ih hh
    obtain ⟨i,hi⟩ := D.moves_cover e.2.2
    refine ⟨i::w,⟨e.1,?_,?_⟩,?_⟩
    · rw [hi]; exact e.2.2
    · rw [hi]; exact hw
    · simp only [traceEnd,hi]; exact he

theorem comp_iff_trace {r : ℕ} {A : Set X} {x y : X} :
    D.comp r A x y ↔ ∃ w : List ℕ, D.traceGood r A w x ∧ D.traceEnd w x = y := by
  refine ⟨D.exists_trace_of_comp,?_⟩
  rintro ⟨w,hw,rfl⟩
  exact D.comp_of_traceGood hw

theorem measurableSet_comp [MeasurableEq X]
    {A : Set X} (hA : MeasurableSet A) (r : ℕ) :
    MeasurableSet {p : X×X | D.comp r A p.1 p.2} := by
  have heq : {p : X×X | D.comp r A p.1 p.2} = ⋃ w : List ℕ,
      {p : X×X | D.traceGood r A w p.1 ∧ D.traceEnd w p.1 = p.2} := by
    ext p
    simp only [mem_ofPred_eq,mem_iUnion, D.comp_iff_trace]
  rw [heq]
  exact MeasurableSet.iUnion fun w =>
    ((D.measurableSet_traceGood hA r w).preimage measurable_fst).inter
      (measurableSet_eq_fun ((D.measurable_traceEnd w).comp measurable_fst) measurable_snd)

/-- The points whose component inside A meets U. -/
def saturate (r : ℕ) (A U : Set X) : Set X :=
  {x | ∃ y ∈ U, D.comp r A x y}

theorem measurableSet_saturate {A U : Set X} (hA : MeasurableSet A)
    (hU : MeasurableSet U) (r : ℕ) : MeasurableSet (D.saturate r A U) := by
  have heq : D.saturate r A U = ⋃ w : List ℕ,
      {x | D.traceGood r A w x ∧ D.traceEnd w x ∈ U} := by
    ext x
    simp only [saturate,mem_ofPred_eq,mem_iUnion,D.comp_iff_trace]
    constructor
    · rintro ⟨y,hy,w,hw,rfl⟩; exact ⟨w,hw,hy⟩
    · rintro ⟨w,hw,hy⟩; exact ⟨D.traceEnd w x,hy,w,hw,rfl⟩
  rw [heq]
  exact MeasurableSet.iUnion fun w =>
    (D.measurableSet_traceGood hA r w).inter (hU.preimage (D.measurable_traceEnd w))

end BorelNear

variable {X : Type*} [MeasurableSpace X]

/-- Finite Borel covers at every radius, with uniformly bounded components.
A measurable coloring is equivalent to such a cover by selecting its first set. -/
def BorelAsdimLE (D : BorelNear X) (b : ℕ) (A : Set X) : Prop :=
  ∀ r : ℕ, ∃ U : Fin (b+1) → Set X, ∃ R : ℕ,
    (∀ i, U i ⊆ A) ∧ (∀ i, MeasurableSet (U i)) ∧
    (∀ x ∈ A, ∃ i, x ∈ U i) ∧ ∀ i, D.boundComp (U i) r R

def HasCoreExhaustion (D : BorelNear X) : Prop :=
  ∃ b : ℕ, ∃ K : ℕ → Set X, Monotone K ∧ (∀ j, MeasurableSet (K j)) ∧
    (∀ x, ∃ j, x ∈ K j) ∧ ∀ j, BorelAsdimLE D b (K j)

end LocalHirschHyperfinite
end

/- Source module MetabelianProof.CutPaths -/
section
namespace LocalHirschHyperfinite.BorelNear

open Set

variable {X : Type*} [MeasurableSpace X] (D : BorelNear X)

/-- Enlarge a patch by the old components that meet its one-step neighborhood. -/
def absorb (a : ℕ) (old patch : Set X) : Set X :=
  patch ∪ D.saturate a old (D.thicken patch a)

theorem subset_absorb (a : ℕ) (old patch : Set X) :
    patch ⊆ D.absorb a old patch :=
  subset_union_left

theorem measurableSet_absorb {a : ℕ} {old patch : Set X}
    (ho : MeasurableSet old) (hp : MeasurableSet patch) :
    MeasurableSet (D.absorb a old patch) :=
  hp.union (D.measurableSet_saturate ho (D.measurableSet_thicken hp _) _)

theorem absorb_subset_thicken {a B : ℕ} {old patch : Set X}
    (hB : D.boundComp old a B) :
    D.absorb a old patch ⊆ D.thicken patch (B + a) := by
  rintro x (hx | ⟨y, ⟨z, hz, hyz⟩, hxy⟩)
  · exact ⟨x, hx, D.refl _ _⟩
  · exact ⟨z, hz, D.triangle (hB hxy) hyz⟩

theorem thicken_absorb_subset_thicken {a B : ℕ} {old patch : Set X}
    (hB : D.boundComp old a B) :
    D.thicken (D.absorb a old patch) a ⊆ D.thicken patch (B + 2 * a) := by
  have h := (D.thicken_mono_set (D.absorb_subset_thicken (patch := patch) hB) a).trans
    (D.thicken_thicken patch (B + a) a)
  exact h.trans (D.thicken_mono_radius patch (by omega))

/-- The exterior boundary of an enlarged patch avoids every old cell. -/
theorem disjoint_old_exterior {a : ℕ} {old patch : Set X} :
    Disjoint old (D.thicken (D.absorb a old patch) a \ D.absorb a old patch) := by
  rw [Set.disjoint_left]
  rintro x hx ⟨⟨y, hy, hxy⟩, hxa⟩
  apply hxa
  refine Or.inr ?_
  rcases hy with hy | ⟨z, hz, hyz⟩
  · exact ⟨x, ⟨y, hy, hxy⟩, D.comp_refl hx⟩
  · exact ⟨z, hz, D.comp_trans (D.comp_single hx (D.comp_start hyz) hxy) hyz⟩

private theorem near_after_last_visit {a B : ℕ} {old : Set X} {v y : X}
    (hBound : D.boundComp old a B)
    (hPast : y = v ∨ ∃ w ∈ old, D.near a v w ∧ D.comp a old w y) :
    D.near (a + B) v y := by
  rcases hPast with rfl | ⟨w, _, hvw, hwy⟩
  · exact D.refl _ _
  · exact D.triangle hvw (hBound hwy)

/-- Collapsing consecutive visits to the old set gives a path in the added
set at the larger radius. The initial and final old stretches are retained. -/
theorem comp_union_decompose {a B : ℕ} {old added : Set X}
    (hBound : D.boundComp old a B) {x y : X}
    (h : D.comp a (old ∪ added) x y) :
    D.comp a old x y ∨
      ∃ u v : X, D.near (a + B) x u ∧ D.comp (a + B + a) added u v ∧
        (y = v ∨ ∃ w ∈ old, D.near a v w ∧ D.comp a old w y) := by
  rcases h with ⟨hx, h⟩
  induction h with
  | refl =>
      rcases hx with hx | hx
      · exact Or.inl (D.comp_refl hx)
      · exact Or.inr ⟨x, x, D.refl _ _, D.comp_refl hx, Or.inl rfl⟩
  | @tail y z _ hyz ih =>
      rcases ih with hOld | ⟨u, v, hxu, huv, hy⟩
      · rcases hyz.2.1 with hz | hz
        · exact Or.inl <| D.comp_trans hOld (D.comp_single (D.comp_end hOld) hz hyz.2.2)
        · have hxz := D.triangle (hBound hOld) hyz.2.2
          rw [Nat.add_comm B a] at hxz
          exact Or.inr ⟨z, z, hxz, D.comp_refl hz, Or.inl rfl⟩
      · by_cases hz : z ∈ added
        · have hvz := D.triangle (D.near_after_last_visit hBound hy) hyz.2.2
          exact Or.inr ⟨u, z, hxu, D.comp_trans huv
            (D.comp_single (D.comp_end huv) hz hvz), Or.inl rfl⟩
        · have hz' : z ∈ old := hyz.2.1.resolve_right hz
          refine Or.inr ⟨u, v, hxu, huv, Or.inr ?_⟩
          rcases hy with rfl | ⟨w, hw, hvw, hwy⟩
          · exact ⟨z, hz', hyz.2.2, D.comp_refl hz'⟩
          · exact ⟨w, hw, hvw, D.comp_trans hwy
              (D.comp_single (D.comp_end hwy) hz' hyz.2.2)⟩

theorem boundComp_union_of_added {a B C : ℕ} {old added : Set X}
    (hOld : D.boundComp old a B)
    (hAdded : D.boundComp added (a + B + a) C) :
    D.boundComp (old ∪ added) a (max B (C + 2 * (a + B))) := by
  intro x y hxy
  rcases D.comp_union_decompose hOld hxy with h | ⟨u, v, hxu, huv, hvy⟩
  · exact D.mono (le_max_left _ _) (hOld h)
  · have hh := D.triangle (D.triangle hxu (hAdded huv)) (D.near_after_last_visit hOld hvy)
    exact D.mono (by omega) hh

/-- A path that starts in an enlarged patch stays there if the exterior
boundary is removed and each internal component fits in the inner patch. -/
theorem comp_residual_stays_in_patch (P : BorelNear X)
    {a N C : ℕ} {z : X} {A Y residual : Set X}
    (hResidual : residual ⊆ Y)
    (hAvoid : Disjoint residual ((D.thicken A a \ A) ∩ (P.ball z (2 * N) ∩ Y)))
    (hSmall : C + a ≤ N)
    (hCompare : ∀ ⦃x y⦄, D.near (C + a) x y → P.near (C + a) x y)
    (hBound : D.boundComp (A ∩ P.ball z (2 * N)) a C)
    {x y : X} (hxA : x ∈ A) (hxBall : x ∈ P.ball z N)
    (hPath : D.comp a residual x y) :
    D.comp a (A ∩ P.ball z (2 * N)) x y := by
  rcases hPath with ⟨_, h⟩
  induction h with
  | refl => exact D.comp_refl ⟨hxA, P.mono (by omega) hxBall⟩
  | @tail v w _ hvw ih =>
      have hDist := D.triangle (hBound ih) hvw.2.2
      have hPatch : w ∈ P.ball z (2 * N) :=
        P.mono (by omega) (P.triangle hxBall (hCompare hDist))
      have hwA : w ∈ A := by
        by_contra hNot
        have hwB : w ∈ (D.thicken A a \ A) ∩ (P.ball z (2 * N) ∩ Y) :=
          ⟨⟨⟨v, (D.comp_end ih).1, D.symm _ hvw.2.2⟩, hNot⟩,
            hPatch, hResidual hvw.2.1⟩
        exact Set.disjoint_left.mp hAvoid hvw.2.1 hwB
      exact D.comp_trans ih (D.comp_single (D.comp_end ih) ⟨hwA, hPatch⟩ hvw.2.2)

end LocalHirschHyperfinite.BorelNear
end

/- Source module MetabelianProof.CutLabels -/
section
namespace LocalHirschHyperfinite.BorelNear

open Set

variable {X : Type*} [MeasurableSpace X] (D : BorelNear X)

private def labelGraph {I : Type*} (c : X → I) (U : Set X) (r : ℕ) :
    SimpleGraph I where
  Adj i j := i ≠ j ∧ ∃ x ∈ U, ∃ y ∈ U, c x = i ∧ c y = j ∧ D.near r x y
  symm := ⟨by
    rintro i j ⟨hne, x, hx, y, hy, hix, hjy, hxy⟩
    exact ⟨hne.symm, y, hy, x, hx, hjy, hix, D.symm _ hxy⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem walk_labelGraph {I : Type*} (c : X → I) {U : Set X}
    {r : ℕ} {x y : X} (h : D.comp r U x y) :
    Nonempty ((D.labelGraph c U r).Walk (c x) (c y)) := by
  rcases h with ⟨_, h⟩
  induction h with
  | refl => exact ⟨.nil⟩
  | @tail a b _ e ih =>
      by_cases hEq : c a = c b
      · simpa only [hEq] using ih
      · obtain ⟨w⟩ := ih
        exact ⟨w.concat ⟨hEq, a, e.1, b, e.2.1, rfl, rfl, e.2.2⟩⟩

private theorem near_of_labelWalk {I : Type*} {c : X → I} {U : Set X} {r C : ℕ}
    (hClose : ∀ ⦃x y⦄, x ∈ U → y ∈ U → c x = c y → D.near C x y)
    {i j : I} (w : (D.labelGraph c U r).Walk i j) {x y : X}
    (hx : x ∈ U) (hy : y ∈ U) (hxi : c x = i) (hyj : c y = j) :
    D.near ((C + r) * w.length + C) x y := by
  induction w generalizing x with
  | nil => simpa using hClose hx hy (hxi.trans hyj.symm)
  | @cons i j k e w ih =>
      obtain ⟨_, a, ha, b, hb, hai, hbj, hab⟩ := e
      have hxa := hClose hx ha (hxi.trans hai.symm)
      have hby := ih hb hbj hyj
      have hxy := D.triangle (D.triangle hxa hab) hby
      change D.near ((C + r) * (w.length + 1) + C) x y
      rw [Nat.mul_succ]
      convert hxy using 1 <;> omega

/-- Measure the diameter of a component by walking only through the finite
set of labels. Each visit to one label costs at most its diameter. -/
theorem boundComp_of_label_diameters {I : Type*} [Fintype I]
    (c : X → I) {U : Set X} {r C : ℕ}
    (hClose : ∀ ⦃x y⦄, x ∈ U → y ∈ U → c x = c y → D.near C x y) :
    D.boundComp U r (Fintype.card I * (C + r)) := by
  classical
  intro x y hxy
  obtain ⟨w⟩ := D.walk_labelGraph c hxy
  have hLen : w.bypass.length + 1 ≤ Fintype.card I :=
    w.bypass_isPath.length_lt
  have hnear := D.near_of_labelWalk hClose w.bypass (D.comp_start hxy) (D.comp_end hxy) rfl rfl
  apply D.mono _ hnear
  calc
    (C + r) * w.bypass.length + C ≤ (C + r) * w.bypass.length + (C + r) := by omega
    _ = (C + r) * (w.bypass.length + 1) := (Nat.mul_succ ..).symm
    _ ≤ (C + r) * Fintype.card I := Nat.mul_le_mul_left _ hLen
    _ = Fintype.card I * (C + r) := Nat.mul_comm ..

/-- If same-label distances are small whenever the points are within
a threshold, a path cannot first escape the diameter bound. -/
theorem boundComp_of_local_label_diameters {I : Type*} [Fintype I]
    (c : X → I) {U : Set X} {r C N : ℕ}
    (hN : 2 * (Fintype.card I * (C + r) + r) ≤ N)
    (hClose : ∀ ⦃x y⦄, x ∈ U → y ∈ U → c x = c y → D.near N x y → D.near C x y) :
    D.boundComp U r (Fintype.card I * (C + r)) := by
  intro x y h
  let K := Fintype.card I * (C + r)
  let V := U ∩ D.ball x (K + r)
  have hBound : D.boundComp V r K := by
    apply D.boundComp_of_label_diameters c
    intro a b ha hb heq
    exact hClose ha.1 hb.1 heq <| D.mono (by omega)
      (D.triangle (D.symm _ ha.2) hb.2)
  have hV : D.comp r V x y := by
    rcases h with ⟨hx, h⟩
    induction h with
    | refl => exact D.comp_refl ⟨hx, D.refl _ _⟩
    | @tail a b _ e ih =>
        have hb : b ∈ V := ⟨e.2.1, D.triangle (hBound ih) e.2.2⟩
        exact D.comp_trans ih (D.comp_single (D.comp_end ih) hb e.2.2)
  exact hBound hV

end LocalHirschHyperfinite.BorelNear
end

/- Source module MetabelianProof.CutProjection -/
section
namespace MetabelianHyperfinite.Cut

open Set

/-- Finitely many subspaces, each of dimension at most `d`, admit a common
linear coordinate map into `d` coordinates that is injective on each. -/
theorem exists_common_coordinates {I k V : Type*} [Finite I] [Field k] [Infinite k]
    [AddCommGroup V] [Module k V] [Module.Finite k V]
    (P : I → Submodule k V) (d : ℕ) (hd : ∀ i, Module.finrank k (P i) ≤ d) :
    ∃ f : V →ₗ[k] (Fin d → k), ∀ i, Set.InjOn f (P i : Set V) := by
  classical
  induction d generalizing P with
  | zero =>
      refine ⟨0, ?_⟩
      intro i x hx y hy _
      have hi : P i = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero (hd i))
      have hzero : (P i : Set V) = {0} := by simp [hi]
      rw [hzero, Set.mem_singleton_iff] at hx hy
      exact hx.trans hy.symm
  | succ d ih =>
      let T := {i : I // P i ≠ ⊥}
      have hv (i : T) : ∃ v ∈ P i.val, v ≠ 0 := by
        by_contra! h
        apply i.property
        apply bot_unique
        intro x hx
        exact (Submodule.mem_bot k).mpr (h x hx)
      choose v hvm hvn using hv
      obtain ⟨ℓ, hℓ⟩ := Module.exists_dual_forall_apply_ne_zero (K := k) v hvn
      let Q (i : I) : Submodule k V := P i ⊓ LinearMap.ker ℓ
      have hQ (i : I) : Module.finrank k (Q i) ≤ d := by
        by_cases hi : P i = ⊥
        · change Module.finrank k ↥(P i ⊓ LinearMap.ker ℓ) ≤ d
          rw [hi, bot_inf_eq, finrank_bot]
          exact Nat.zero_le _
        · have hlt : Q i < P i := by
            apply lt_of_le_of_ne inf_le_left
            intro hEq
            let j : T := ⟨i, hi⟩
            have hmem : v j ∈ P i ⊓ LinearMap.ker ℓ := by
              rw [hEq]
              exact hvm j
            exact hℓ j (LinearMap.mem_ker.mp hmem.2)
          exact Nat.le_of_lt_succ ((Submodule.finrank_lt_finrank_of_lt hlt).trans_le (hd i))
      obtain ⟨g, hg⟩ := ih Q hQ
      let f : V →ₗ[k] (Fin (d + 1) → k) :=
        LinearMap.pi (Fin.cons ℓ (fun j => (LinearMap.proj j).comp g))
      refine ⟨f, ?_⟩
      intro i x hx y hy hf
      have hlxy : ℓ x = ℓ y := by simpa [f] using congrFun hf 0
      have hgxy : g x = g y := by
        funext j
        simpa [f] using congrFun hf j.succ
      have hxy : x - y ∈ Q i := ⟨(P i).sub_mem hx hy, LinearMap.mem_ker.mpr
        (by rw [map_sub, hlxy, sub_self])⟩
      have heq : g (x - y) = g 0 := by rw [map_sub, hgxy, sub_self, map_zero]
      exact sub_eq_zero.mp (hg i hxy ((Q i).zero_mem) heq)

end MetabelianHyperfinite.Cut
end

/- Source module MetabelianProof.CutRational -/
section
namespace MetabelianHyperfinite.Cut

open Set TensorProduct
open scoped BigOperators

/-- Rationalization of an abelian group. -/
abbrev Rationalized (A : Type*) [AddCommGroup A] :=
  ℚ ⊗[ℤ] A

/-- The natural additive map into the rationalization. -/
def rationalize (A : Type*) [AddCommGroup A] : A →+ Rationalized A :=
  (TensorProduct.mk ℤ ℚ A 1).toAddMonoidHom

/-- Vanishing in a rationalization is equivalent to an integer torsion
witness. This is the localization argument from the Local Hirsch project. -/
theorem rationalize_eq_zero_iff {A : Type*} [AddCommGroup A] (a : A) :
    rationalize A a = 0 ↔ ∃ n : ℕ, 0 < n ∧ n • a = 0 := by
  let t := TensorProduct.mk ℤ ℚ A 1
  let S := nonZeroDivisors ℤ
  haveI : IsLocalizedModule S t := IsLocalization.tensorProduct_isLocalizedModule S ℚ
  change t a = 0 ↔ _
  rw [IsLocalizedModule.eq_zero_iff S t]
  constructor
  · rintro ⟨s, hs⟩
    have hs' : (s : ℤ) ≠ 0 := nonZeroDivisors.ne_zero s.property
    change (s : ℤ) • a = 0 at hs
    refine ⟨(s : ℤ).natAbs, Nat.pos_of_ne_zero (fun h => hs' (Int.natAbs_eq_zero.mp h)), ?_⟩
    rcases Int.natAbs_eq (s : ℤ) with h | h
    · rw [h] at hs
      simpa only [natCast_zsmul] using hs
    · rw [h, neg_smul, natCast_zsmul, neg_eq_zero] at hs
      exact hs
  · rintro ⟨n, hn, ha⟩
    have hne : (n : ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
    refine ⟨⟨n, mem_nonZeroDivisors_of_ne_zero hne⟩, ?_⟩
    change (n : ℤ) • a = 0
    simpa only [natCast_zsmul] using ha

theorem baseChange_rationalize {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →ₗ[ℤ] B) (x : A) :
    f.baseChange ℚ (rationalize A x) = rationalize B (f x) := by
  exact f.baseChange_tmul 1 x

/-- A point of an integer group is in the rational span of a subgroup
exactly when a positive multiple lies in the subgroup. -/
theorem rationalize_mem_span_iff {A : Type*} [AddCommGroup A] (K : AddSubgroup A) (a : A) :
    rationalize A a ∈ Submodule.span ℚ (rationalize A '' (K : Set A)) ↔
      ∃ n : ℕ, 0 < n ∧ n • a ∈ K := by
  set Q := K.toIntSubmodule with hQ
  let f := Q.mkQ.baseChange ℚ
  constructor
  · intro h
    have hle : Submodule.span ℚ (rationalize A '' (K : Set A)) ≤ LinearMap.ker f := by
      rw [Submodule.span_le]
      rintro _ ⟨z, hz, rfl⟩
      have hz' : Q.mkQ z = 0 := (Submodule.Quotient.mk_eq_zero Q).mpr hz
      apply LinearMap.mem_ker.mpr
      change Q.mkQ.baseChange ℚ (rationalize A z) = 0
      rw [baseChange_rationalize, hz', map_zero]
    have hzero : rationalize (A ⧸ Q) (Q.mkQ a) = 0 := by
      rw [← baseChange_rationalize]
      exact LinearMap.mem_ker.mp (hle h)
    obtain ⟨n, hn, h⟩ := (rationalize_eq_zero_iff _).mp hzero
    refine ⟨n, hn, (Submodule.Quotient.mk_eq_zero Q).mp ?_⟩
    rw [← Q.mkQ_apply, map_nsmul]
    exact h
  · rintro ⟨n, hn, h⟩
    have hz : rationalize A (n • a) ∈ Submodule.span ℚ (rationalize A '' (K : Set A)) :=
      Submodule.subset_span ⟨n • a, h, rfl⟩
    rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ] at hz
    exact (Submodule.smul_mem_iff _ (by exact_mod_cast hn.ne')).mp hz

/-- A finitely generated abelian group has finite rationalization rank. -/
theorem finite_rationalized (A : Type*) [AddCommGroup A] [AddGroup.FG A] :
    Module.Finite ℚ (Rationalized A) := by
  haveI : Module.Finite ℤ A := Module.Finite.iff_addGroup_fg.mpr inferInstance
  infer_instance

/-- A homomorphism from a finitely generated abelian group into finitely many
rational coordinates becomes integral after one common scaling. -/
theorem exists_integral_scaling {A I : Type*} [AddCommGroup A] [AddGroup.FG A] [Fintype I]
    (f : A →+ (I → ℚ)) :
    ∃ (m : ℕ), 0 < m ∧ ∃ F : A →+ (I → ℤ),
      ∀ a i, (F a i : ℚ) = (m : ℚ) * f a i := by
  classical
  have fg : (⊤ : AddSubgroup A).FG := AddGroup.fg_def.mp inferInstance
  obtain ⟨T, hT⟩ := fg
  let m := ∏ q ∈ T ×ˢ (Finset.univ : Finset I), (f q.1 q.2).den
  have hm : 0 < m := Finset.prod_pos (by intro q _; exact (f q.1 q.2).den_pos)
  let K : AddSubgroup A := {
    carrier := {a | ∀ i, ∃ z : ℤ, (z : ℚ) = (m : ℚ) * f a i}
    add_mem' := by
      rintro a b ha hb i
      obtain ⟨u, hu⟩ := ha i
      obtain ⟨v, hv⟩ := hb i
      exact ⟨u + v, by simp only [Int.cast_add, hu, hv, map_add, Pi.add_apply, mul_add]⟩
    zero_mem' := by intro i; exact ⟨0, by simp⟩
    neg_mem' := by
      rintro a ha i
      obtain ⟨u, hu⟩ := ha i
      exact ⟨-u, by simp only [Int.cast_neg, hu, map_neg, Pi.neg_apply, mul_neg]⟩ }
  have hTK : (T : Set A) ⊆ K := by
    intro a ha i
    let q := f a i
    have hD : q.den ∣ m := by
      have hai : (a, i) ∈ T ×ˢ (Finset.univ : Finset I) :=
        Finset.mem_product.mpr ⟨ha, Finset.mem_univ _⟩
      exact Finset.dvd_prod_of_mem (fun e : A × I => (f e.1 e.2).den) hai
    obtain ⟨r, hr⟩ := hD
    have hden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    have hqd : q * (q.den : ℚ) = (q.num : ℚ) := (eq_div_iff hden).mp q.num_div_den.symm
    refine ⟨(r : ℤ) * q.num, ?_⟩
    change (((r : ℤ) * q.num : ℤ) : ℚ) = (m : ℚ) * q
    rw [Int.cast_mul, Int.cast_natCast, hr, Nat.cast_mul, ← hqd]
    calc
      (r : ℚ) * (q * (q.den : ℚ)) = q * ((r : ℚ) * (q.den : ℚ)) := mul_left_comm ..
      _ = q * ((q.den : ℚ) * (r : ℚ)) := by rw [mul_comm (r : ℚ) (q.den : ℚ)]
      _ = ((q.den : ℚ) * (r : ℚ)) * q := mul_comm ..
  have hK : (⊤ : AddSubgroup A) ≤ K := by
    rw [← hT, AddSubgroup.closure_le]
    exact hTK
  have ex (a : A) (i : I) : ∃ z : ℤ, (z : ℚ) = (m : ℚ) * f a i :=
    (hK (AddSubgroup.mem_top a)) i
  choose F hF using ex
  let g : A →+ (I → ℤ) := {
    toFun := F
    map_zero' := by
      funext i
      apply Int.cast_injective (α := ℚ)
      simpa only [hF, map_zero, Pi.zero_apply, mul_zero, Int.cast_zero]
    map_add' a b := by
      funext i
      apply Int.cast_injective (α := ℚ)
      simp only [Pi.add_apply, Int.cast_add, hF, map_add, mul_add] }
  exact ⟨m, hm, g, hF⟩

end MetabelianHyperfinite.Cut
end

/- Source module Definitions.Def_MetabelianCells -/
section
namespace MetabelianHyperfinite

/-- A move realized by one of the labels in `C`. -/
def moveRel {G X : Type*} [SMul G X] (C : Set G) (x y : X) : Prop :=
  ∃ g ∈ C, g • x = y

/-- A Borel finite-class equivalence relation on a Borel subset, with each
class contained in an orbit of the ambient action. -/
structure CellFamily (G X : Type*) [Group G] [MulAction G X] [MeasurableSpace X] where
  support : Set X
  rel : X → X → Prop
  measurable_support : MeasurableSet support
  measurable_rel : MeasurableSet {p : X × X | rel p.1 p.2}
  endpoints_mem : ∀ ⦃x y⦄, rel x y → x ∈ support ∧ y ∈ support
  refl : ∀ ⦃x⦄, x ∈ support → rel x x
  symm : ∀ ⦃x y⦄, rel x y → rel y x
  trans : ∀ ⦃x y z⦄, rel x y → rel y z → rel x z
  finite_class : ∀ x, {y | rel x y}.Finite
  within_orbit : ∀ ⦃x y⦄, rel x y → moveRel (Set.univ : Set G) x y

/-- No test pair joins distinct cells of this family. -/
def CellFamily.Separated {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
    (F : CellFamily G X) (T : X → X → Prop) : Prop :=
  ∀ ⦃x y⦄, x ∈ F.support → y ∈ F.support → T x y → F.rel x y

/-- A proper integer-valued group length with at most exponential ball growth. -/
structure ProperIntegerLength (G : Type*) [Group G] where
  len : G → ℕ
  len_one : len 1 = 0
  len_inv : ∀ g, len g⁻¹ = len g
  len_mul : ∀ g h, len (g * h) ≤ len g + len h
  finite_ball : ∀ r : ℕ, {g | len g ≤ r}.Finite
  exponential_ball : ∃ K : ℕ, 1 ≤ K ∧ ∀ r : ℕ, {g | len g ≤ r}.encard ≤ K ^ (r + 1)

/-- The closed ball about the identity. -/
def ProperIntegerLength.ball {G : Type*} [Group G] (L : ProperIntegerLength G)
    (r : ℕ) : Set G :=
  {g | L.len g ≤ r}

/-- The dimension over the rationals of the rationalized abelianization.
For the abelian groups in the cover lemmas this is their rational rank. -/
noncomputable def abelianRank (A : Type*) [Group A] : ℕ :=
  Module.finrank ℚ (TensorProduct ℤ ℚ (Additive (Abelianization A)))

end MetabelianHyperfinite
end

/- Source module MetabelianProof.CutIntegral -/
section
namespace MetabelianHyperfinite.Cut

open Set TensorProduct

theorem finrank_rationalized_eq_abelianRank (A : Type*) [CommGroup A] :
    Module.finrank ℚ (Rationalized (Additive A)) = MetabelianHyperfinite.abelianRank A :=
  ((Abelianization.equivOfComm (H := A)).toAdditive.toIntLinearEquiv.baseChange
    ℤ ℚ (Additive A) (Additive (Abelianization A))).finrank_eq

/-- Choose one integer coordinate system which kills the specified subgroup,
and whose only remaining kernels on the distinguished subgroups are torsion
modulo that subgroup. -/
theorem exists_integral_coordinates {A I : Type*} [AddCommGroup A] [AddGroup.FG A] [Finite I]
    (D : I → Type*) [∀ i, AddCommGroup (D i)] [∀ i, AddGroup.FG (D i)]
    (e : (i : I) → D i →+ A) (K : AddSubgroup A) (d : ℕ)
    (hRank : ∀ i, Module.finrank ℚ (Rationalized (D i)) ≤ d) :
    ∃ Φ : A →+ (Fin d → ℤ), (∀ a ∈ K, Φ a = 0) ∧
      ∀ i v, Φ (e i v) = 0 → ∃ n : ℕ, 0 < n ∧ n • e i v ∈ K := by
  classical
  let Q := K.toIntSubmodule
  let V := Rationalized (A ⧸ Q)
  haveI : AddGroup.FG (A ⧸ Q) :=
    AddGroup.fg_of_surjective (f := Q.mkQ.toAddMonoidHom) Q.mkQ_surjective
  haveI : Module.Finite ℚ V := finite_rationalized (A ⧸ Q)
  let g (i : I) : Rationalized (D i) →ₗ[ℚ] V :=
    (Q.mkQ.comp (e i).toIntLinearMap).baseChange ℚ
  obtain ⟨f, hf⟩ := exists_common_coordinates (fun i => LinearMap.range (g i)) d
    (fun i => by
      haveI : Module.Finite ℚ (Rationalized (D i)) := finite_rationalized (D i)
      exact (g i).finrank_range_le.trans (hRank i))
  let φ := f.toAddMonoidHom.comp ((rationalize (A ⧸ Q)).comp Q.mkQ.toAddMonoidHom)
  obtain ⟨m, hm, Φ, hΦ⟩ := exists_integral_scaling φ
  refine ⟨Φ, ?_, ?_⟩
  · intro a ha
    have ha' : Q.mkQ a = 0 := (Submodule.Quotient.mk_eq_zero Q).mpr ha
    funext j
    apply Int.cast_injective (α := ℚ)
    rw [hΦ]
    change (m : ℚ) * f (rationalize (A ⧸ Q) (Q.mkQ a)) j = 0
    simp [ha']
  · intro i v hv
    let q := rationalize (A ⧸ Q) (Q.mkQ (e i v))
    have hq : q ∈ LinearMap.range (g i) := by
      refine ⟨rationalize (D i) v, ?_⟩
      exact baseChange_rationalize (Q.mkQ.comp (e i).toIntLinearMap) v
    have hφ : f q = f 0 := by
      rw [map_zero]
      funext j
      have h := hΦ (e i v) j
      rw [hv] at h
      change (0 : ℚ) = (m : ℚ) * f q j at h
      exact (mul_eq_zero.mp h.symm).resolve_left (by exact_mod_cast hm.ne')
    have hzero : q = 0 := hf i hq (Submodule.zero_mem _) hφ
    obtain ⟨n, hn, hz⟩ := (rationalize_eq_zero_iff _).mp hzero
    refine ⟨n, hn, (Submodule.Quotient.mk_eq_zero Q).mp ?_⟩
    rw [← Q.mkQ_apply, map_nsmul]
    exact hz

private theorem finite_fiber_of_finite_ker {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →ₗ[ℤ] B) [Finite f.ker] (b : B) :
    {x | f x = b}.Finite := by
  rcases ({x | f x = b} : Set A).eq_empty_or_nonempty with hE | ⟨x, hx⟩
  · rw [hE]
    exact Set.finite_empty
  · refine (Set.finite_range (fun y : f.ker => x + (y : A))).subset ?_
    intro z hz
    have hK : z - x ∈ f.ker := by
      apply LinearMap.mem_ker.mpr
      rw [map_sub, hz, hx, sub_self]
    refine ⟨⟨z - x, hK⟩, ?_⟩
    change x + (z - x) = z
    abel

/-- When an integer coordinate map has torsion kernel modulo `H`, only
finitely many cosets modulo `H` meet each bounded coordinate box. -/
theorem exists_coordinate_box_representatives {A I : Type*} [AddCommGroup A]
    [AddGroup.FG A] [Finite I] (f : A →+ (I → ℤ)) (H : AddSubgroup A)
    (hKill : ∀ a ∈ H, f a = 0)
    (hTorsion : ∀ a, f a = 0 → ∃ n : ℕ, 0 < n ∧ n • a ∈ H)
    (M : ℕ) :
    ∃ V : Finset A, ∀ x, (∀ i, |f x i| ≤ (M : ℤ)) →
      ∃ y ∈ V, x - y ∈ H := by
  classical
  let Q := H.toIntSubmodule
  let g := Q.liftQ f.toIntLinearMap
    (fun _ h => LinearMap.mem_ker.mpr (hKill _ h))
  haveI : Module.Finite ℤ A := Module.Finite.iff_addGroup_fg.mpr inferInstance
  haveI : Module.Finite ℤ (A ⧸ Q) := Module.Finite.of_surjective Q.mkQ Q.mkQ_surjective
  haveI : Module.Finite ℤ g.ker := inferInstance
  haveI : Finite g.ker := Module.finite_of_fg_torsion g.ker (by
    intro s
    obtain ⟨x, hx⟩ := Q.mkQ_surjective s.val
    have hfx : f x = 0 := by
      have h := LinearMap.mem_ker.mp s.property
      rw [← hx] at h
      exact h
    obtain ⟨n, hn, hxn⟩ := hTorsion x hfx
    have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
    refine ⟨⟨n, mem_nonZeroDivisors_of_ne_zero hn'⟩, ?_⟩
    apply Subtype.ext
    have hzero : Q.mkQ (n • x) = 0 := (Submodule.Quotient.mk_eq_zero Q).mpr hxn
    rw [map_nsmul, hx] at hzero
    simpa [natCast_zsmul] using hzero)
  let B : Set (I → ℤ) := {v | ∀ i, v i ∈ Set.Icc (-(M : ℤ)) (M : ℤ)}
  have hB : B.Finite := Set.Finite.pi' (fun _ => Set.finite_Icc _ _)
  let S : Set (A ⧸ Q) := ⋃ b ∈ B, {x | g x = b}
  have hS : S.Finite := hB.biUnion (fun b _ => finite_fiber_of_finite_ker g b)
  choose c hc using Q.mkQ_surjective
  refine ⟨hS.toFinset.image c, ?_⟩
  intro x hx
  have hfB : g (Q.mkQ x) ∈ B := fun i => abs_le.mp (hx i)
  have hs : Q.mkQ x ∈ S :=
    Set.mem_iUnion.mpr ⟨g (Q.mkQ x), Set.mem_iUnion.mpr ⟨hfB, rfl⟩⟩
  refine ⟨c (Q.mkQ x), Finset.mem_image_of_mem c (hS.mem_toFinset.mpr hs), ?_⟩
  apply (Submodule.Quotient.mk_eq_zero Q).mp
  rw [← Q.mkQ_apply, map_sub, hc, sub_self]

end MetabelianHyperfinite.Cut
end

/- Source module Definitions.Def_MetabelianHorizontal -/
section
namespace MetabelianHyperfinite

/-- The power tower obtained by starting at one and repeatedly raising two to the previous power. -/
def binaryTower : ℕ → ℕ
  | 0 => 1
  | n + 1 => 2 ^ binaryTower n

/-- The number of base-two logarithms required to get to a number at most one. -/
noncomputable def logStar (n : ℕ) : ℕ :=
  sInf {t | n ≤ binaryTower t}

/-- The word ball for the generators of `A` of ambient length at most `R`. -/
def horizontalWordBall {G : Type*} [Group G] (A : Subgroup G)
    (L : ProperIntegerLength G) (R M : ℕ) : Set G :=
  {g | ∃ w : List G, w.length ≤ M ∧ (∀ a ∈ w, a ∈ A ∧ a ∈ L.ball R) ∧ w.prod = g}

end MetabelianHyperfinite
end

/- Source module MetabelianProof.PaletteWords -/
section
noncomputable section

namespace MetabelianHyperfinite.PaletteWord

open scoped Pointwise

variable {G : Type*} [Group G]

/-- Horizontal letters with a given ambient length bound. -/
def generators (A : Subgroup G) (L : ProperIntegerLength G) (R : ℕ) : Finset G :=
  ((L.finite_ball R).subset (Set.inter_subset_right (t := L.ball R))
    : ((A : Set G) ∩ L.ball R).Finite).toFinset

@[simp] theorem mem_generators (A : Subgroup G) (L : ProperIntegerLength G) (R : ℕ) (g : G) :
    g ∈ generators A L R ↔ g ∈ A ∧ L.len g ≤ R := by
  unfold generators
  exact Set.Finite.mem_toFinset _

theorem generators_one (A : Subgroup G) (L : ProperIntegerLength G) (R : ℕ) :
    1 ∈ generators A L R := by simp [L.len_one]

theorem generators_inv (A : Subgroup G) (L : ProperIntegerLength G) (R : ℕ)
    {g : G} (hg : g ∈ generators A L R) : g⁻¹ ∈ generators A L R := by
  obtain ⟨hgA,hgL⟩ := (mem_generators A L R g).mp hg
  simp [hgA,L.len_inv,hgL]

theorem generators_mono (A : Subgroup G) (L : ProperIntegerLength G) {R T : ℕ}
    (hRT : R ≤ T) : generators A L R ⊆ generators A L T := by
  intro g hg
  simp only [mem_generators] at hg ⊢
  exact ⟨hg.1,hg.2.trans hRT⟩

theorem generators_conj (A : Subgroup G) [A.Normal] (L : ProperIntegerLength G)
    (R : ℕ) (s : G) {g : G} (hg : g ∈ generators A L R) :
    s * g * s⁻¹ ∈ generators A L (R + 2 * L.len s) := by
  obtain ⟨hA,hL⟩ := (mem_generators A L R g).mp hg
  refine (mem_generators A L _ _).mpr ⟨Subgroup.Normal.conj_mem inferInstance _ hA s,?_⟩
  have h₁ := L.len_mul s g
  have h₂ := L.len_mul (s * g) s⁻¹
  rw [L.len_inv] at h₂
  omega

theorem generators_card (A : Subgroup G) (L : ProperIntegerLength G) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ R : ℕ, (generators A L R).card ≤ K ^ (R + 1) := by
  obtain ⟨K,hK,h⟩ := L.exponential_ball
  refine ⟨K,hK,fun R => ?_⟩
  have hsub : (generators A L R : Set G) ⊆ {g : G | L.len g ≤ R} :=
    fun g hg => ((mem_generators A L R g).mp hg).2
  have hle := (Set.encard_mono hsub).trans (h R)
  have hcast : ((generators A L R).card : ℕ∞) ≤ (K : ℕ∞) ^ (R + 1) := by simpa using hle
  exact_mod_cast hcast

/-- A list with letters from a finite generating set and bounded length. -/
def IsWord (B : Finset G) (r : ℕ) (g : G) : Prop :=
  ∃ w : List G, w.length ≤ r ∧ (∀ a ∈ w, a ∈ B) ∧ w.prod = g

/-- Finite ball for products of at most the specified number of letters. -/
def ball (B : Finset G) : ℕ → Finset G
  | 0 => {1}
  | r+1 => by
    classical
    exact insert 1 (B * ball B r)

@[simp] theorem mem_ball (B : Finset G) (r : ℕ) (g : G) :
    g ∈ ball B r ↔ IsWord B r g := by
  classical
  induction r generalizing g with
  | zero =>
    constructor
    · intro hg
      have h : g = 1 := by simpa [ball] using hg
      exact ⟨[],by simp,by simp,h.symm⟩
    · rintro ⟨w,hw,_,rfl⟩
      have hnil : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
      simp [hnil,ball]
  | succ r ih =>
    constructor
    · intro hg
      simp only [ball,Finset.mem_insert] at hg
      rcases hg with rfl | hg
      · exact ⟨[],by simp,by simp,rfl⟩
      · obtain ⟨b,hb,d,hd,rfl⟩ := Finset.mem_mul.mp hg
        obtain ⟨w,hw,hB,rfl⟩ := (ih d).mp hd
        exact ⟨b::w, by simpa using Nat.succ_le_succ hw,
          fun z hz => by rcases List.mem_cons.mp hz with rfl|hz; exacts [hb,hB z hz], rfl⟩
    · rintro ⟨w,hw,hB,rfl⟩
      cases w with
      | nil => simp [ball]
      | cons b w =>
        have hw' : w.length ≤ r := Nat.le_of_succ_le_succ hw
        refine Finset.mem_insert_of_mem (Finset.mem_mul.mpr ?_)
        exact ⟨b,hB _ List.mem_cons_self,w.prod,
          (ih _).mpr ⟨w,hw',fun a ha => hB a (List.mem_cons_of_mem b ha),rfl⟩,rfl⟩

theorem word_horizontal (A : Subgroup G) (L : ProperIntegerLength G) (R M : ℕ) (g : G) :
    IsWord (generators A L R) M g ↔ g ∈ horizontalWordBall A L R M := by
  simp only [IsWord,horizontalWordBall,Set.mem_ofPred_eq,mem_generators,ProperIntegerLength.ball]

theorem word_mono {B C : Finset G} {r s : ℕ} {g : G} (hBC : B ⊆ C) (hrs : r ≤ s) :
    IsWord B r g → IsWord C s g :=
  fun ⟨w,hw,hB,he⟩ => ⟨w,hw.trans hrs,fun a ha => hBC (hB a ha),he⟩

theorem word_one (B : Finset G) (r : ℕ) : IsWord B r 1 :=
  ⟨[],Nat.zero_le r,by simp,rfl⟩

theorem word_mul {B : Finset G} {r s : ℕ} {a b : G} :
    IsWord B r a → IsWord B s b → IsWord B (r+s) (a*b) := by
  rintro ⟨u,hu,hB,rfl⟩ ⟨v,hv,hC,rfl⟩
  refine ⟨u++v,by simpa using Nat.add_le_add hu hv,?_,List.prod_append⟩
  intro a ha
  rcases List.mem_append.mp ha with ha|ha
  · exact hB a ha
  · exact hC a ha

theorem word_inv {B : Finset G} (hB : ∀ ⦃x⦄, x ∈ B → x⁻¹ ∈ B) {n : ℕ} {a : G} :
    IsWord B n a → IsWord B n a⁻¹ := by
  rintro ⟨w,hw,h,rfl⟩
  refine ⟨(w.map Inv.inv).reverse,by simpa using hw,?_,(List.prod_inv_reverse w).symm⟩
  intro a ha
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ha)
  exact hB (h x hx)

theorem word_map {H : Type*} [Group H] (f : G →* H) {B : Finset G} {C : Finset H}
    (hf : ∀ g ∈ B, f g ∈ C) {n : ℕ} {a : G} :
    IsWord B n a → IsWord C n (f a) := by
  rintro ⟨w,hw,h,rfl⟩
  refine ⟨w.map f,by simpa using hw,?_,(map_list_prod f w).symm⟩
  intro a ha
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  exact hf _ (h _ hx)

theorem word_mem_subgroup {B : Finset G} (A : Subgroup G) (hA : ∀ x ∈ B, x ∈ A)
    {n : ℕ} {a : G} : IsWord B n a → a ∈ A := by
  rintro ⟨w,_,h,rfl⟩
  exact A.list_prod_mem (fun x hx => hA x (h x hx))

theorem word_conj {A : Subgroup G} [A.Normal] (L : ProperIntegerLength G)
    {R T n : ℕ} (s : G) (hRT : R + 2 * L.len s ≤ T) {a : G} :
    IsWord (generators A L R) n a → IsWord (generators A L T) n (s*a*s⁻¹) := by
  let f := (MulAut.conj s).toMonoidHom
  exact word_map f fun g hg => generators_mono A L hRT (generators_conj A L R s hg)

theorem ball_card (B : Finset G) (n : ℕ) : (ball B n).card ≤ (B.card+1)^n := by
  classical
  induction n with
  | zero => simp [ball]
  | succ n ih =>
    rw [ball,pow_succ]
    have hmul := Finset.card_mul_le (s := B) (t := ball B n)
    have hi := Finset.card_insert_le (a := 1) (s := B * ball B n)
    have hpos : 1 ≤ (B.card+1)^n := Nat.one_le_pow _ _ (by omega)
    calc
      _ ≤ B.card * (ball B n).card + 1 := hi.trans (Nat.add_le_add_right hmul 1)
      _ ≤ B.card * ((B.card+1)^n) + (B.card+1)^n :=
        Nat.add_le_add (Nat.mul_le_mul_left _ ih) hpos
      _ = _ := by ring

end MetabelianHyperfinite.PaletteWord
end
end

/- Source module MetabelianProof.CutWord -/
section
namespace MetabelianHyperfinite

open LocalHirschHyperfinite PaletteWord

variable {G X : Type*} [Group G] [MulAction G X]

theorem isWord_single {B : Finset G} {g : G} (hg : g ∈ B) : IsWord B 1 g :=
  ⟨[g], by simp, by simpa using hg, by simp⟩

theorem isWord_zero {B : Finset G} {g : G} (h : IsWord B 0 g) : g = 1 := by
  obtain ⟨w, hw, _, rfl⟩ := h
  have hnil := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
  simp [hnil]

theorem exists_isWord_iff_mem_closure {B : Finset G}
    (hInv : ∀ ⦃g⦄, g ∈ B → g⁻¹ ∈ B) (g : G) :
    (∃ r, IsWord B r g) ↔ g ∈ Subgroup.closure (B : Set G) := by
  constructor
  · rintro ⟨r, hr⟩
    exact word_mem_subgroup _ (fun _ hg => Subgroup.subset_closure hg) hr
  · intro hg
    induction hg using Subgroup.closure_induction with
    | mem g hg => exact ⟨1, isWord_single hg⟩
    | one => exact ⟨0, word_one B 0⟩
    | mul a b ha hb h₁ h₂ =>
      obtain ⟨r, hr⟩ := h₁
      obtain ⟨s, hs⟩ := h₂
      exact ⟨r + s, word_mul hr hs⟩
    | inv a ha h =>
      obtain ⟨r, hr⟩ := h
      exact ⟨r, word_inv hInv hr⟩

variable [Countable G] [MeasurableSpace X] [MeasurableEq X] [MeasurableConstSMul G X]

open Set in
theorem moveRel_measurable (C : Set G) : MeasurableSet {p : X × X | moveRel C p.1 p.2} := by
  have he : {p : X × X | moveRel C p.1 p.2} =
      ⋃ g : C, {p : X × X | (g : G) • p.1 = p.2} := by
    ext p
    simp only [mem_ofPred_eq, mem_iUnion, moveRel]
    exact ⟨fun ⟨g, hg, hgp⟩ => ⟨⟨g, hg⟩, hgp⟩, fun ⟨g, hgp⟩ => ⟨g, g.property, hgp⟩⟩
  change MeasurableSet {p : X × X | moveRel C p.1 p.2}
  rw [he]
  exact MeasurableSet.iUnion fun g => measurableSet_eq_fun
    ((measurable_const_smul (g : G)).comp measurable_fst) measurable_snd

/-- The extended word metric in an arbitrary action, allowing stabilizers. -/
noncomputable def wordNear (B : Finset G) (hInv : ∀ ⦃g⦄, g ∈ B → g⁻¹ ∈ B) :
    BorelNear X where
  near r x y := moveRel (ball B r : Set G) x y
  refl r x := ⟨1, (mem_ball _ _ _).mpr (word_one B r), one_smul G x⟩
  symm r := by
    rintro x y ⟨g, hg, rfl⟩
    exact ⟨g⁻¹, (mem_ball _ _ _).mpr (word_inv hInv ((mem_ball _ _ _).mp hg)),
      inv_smul_smul g x⟩
  mono hrs := by
    rintro x y ⟨g, hg, rfl⟩
    exact ⟨g, (mem_ball _ _ _).mpr (word_mono (fun _ h => h) hrs
      ((mem_ball _ _ _).mp hg)), rfl⟩
  triangle := by
    rintro r s x y z ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
    have hWord := word_mul ((mem_ball _ _ _).mp hh) ((mem_ball _ _ _).mp hg)
    rw [Nat.add_comm] at hWord
    exact ⟨h * g, (mem_ball _ _ _).mpr hWord, mul_smul h g x⟩
  zero := by
    rintro x y ⟨g, hg, rfl⟩
    rw [isWord_zero ((mem_ball _ _ _).mp hg), one_smul]
  borel r := moveRel_measurable _
  moves i x := Classical.choose (exists_surjective_nat G) i • x
  measurable_moves i := measurable_const_smul _
  moves_cover := by
    rintro r x y ⟨g, hg, rfl⟩
    obtain ⟨i, hi⟩ := Classical.choose_spec (exists_surjective_nat G) g
    exact ⟨i, by rw [hi]⟩
  uniformly_finite := by
    classical
    intro r
    refine ⟨(ball B r).card, fun x => ⟨(ball B r).image (· • x), Finset.card_image_le, ?_⟩⟩
    rintro y ⟨g, hg, rfl⟩
    exact Finset.mem_image.mpr ⟨g, hg, rfl⟩

@[simp] theorem wordNear_near_iff {B : Finset G} {hInv : ∀ ⦃g⦄, g ∈ B → g⁻¹ ∈ B}
    {r : ℕ} {x y : X} :
    (wordNear B hInv).near r x y ↔ ∃ g, IsWord B r g ∧ g • x = y := by
  simp only [wordNear, moveRel, Finset.mem_coe, mem_ball]

theorem wordNear_mono_generators {B C : Finset G} {hB : ∀ ⦃g⦄, g ∈ B → g⁻¹ ∈ B}
    {hC : ∀ ⦃g⦄, g ∈ C → g⁻¹ ∈ C} (hBC : B ⊆ C) {r : ℕ} {x y : X} :
    (wordNear B hB).near r x y → (wordNear C hC).near r x y := by
  simp only [wordNear_near_iff]
  exact fun ⟨g, hg, hxy⟩ => ⟨g, word_mono hBC le_rfl hg, hxy⟩

end MetabelianHyperfinite
end

/- Source module SolvableProof.GridAlgebra -/
section
set_option maxHeartbeats 1200000
noncomputable section
namespace SolvableHyperfinite.Grid

open MetabelianHyperfinite Cut PaletteWord Set Filter
open scoped Classical

variable {D H J : Type*} [CommGroup D] [CommGroup H]

def spanQ (P : Subgroup D) : Submodule ℚ (Rationalized (Additive D)) :=
  Submodule.span ℚ (rationalize (Additive D) '' (P.toAddSubgroup : Set (Additive D)))

theorem spanQ_mem {P : Subgroup D} {g : D} :
    rationalize (Additive D) (Additive.ofMul g) ∈ spanQ P ↔
    ∃ n : ℕ, 0 < n ∧ g ^ n ∈ P :=
  rationalize_mem_span_iff P.toAddSubgroup (Additive.ofMul g)

theorem spanQ_le {P K : Subgroup D} :
    spanQ K ≤ spanQ P ↔ ∀ g ∈ K, ∃ n : ℕ, 0 < n ∧ g ^ n ∈ P := by
  constructor
  · intro h g hg
    exact spanQ_mem.mp (h (Submodule.subset_span ⟨Additive.ofMul g,hg,rfl⟩))
  · intro h
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,rfl⟩
    exact spanQ_mem.mpr (h a.toMul ha)

theorem spanQ_mono {P K : Subgroup D} (h : K ≤ P) : spanQ K ≤ spanQ P :=
  spanQ_le.mpr (fun g hg => ⟨1,by decide,by simpa using h hg⟩)

def dim (P : Subgroup D) := Module.finrank ℚ (spanQ P)

variable [Group.FG D]

theorem dim_le (P : Subgroup D) : dim P ≤ abelianRank D := by
  haveI := finite_rationalized (Additive D)
  rw [← finrank_rationalized_eq_abelianRank]
  exact Submodule.finrank_le _

theorem dim_mono {P K : Subgroup D} (h : spanQ K ≤ spanQ P) : dim K ≤ dim P := by
  haveI := finite_rationalized (Additive D)
  exact Submodule.finrank_mono h

theorem spanQ_eq {P K : Subgroup D} (h : spanQ K ≤ spanQ P) (he : dim P ≤ dim K) :
    spanQ K = spanQ P := by
  haveI := finite_rationalized (Additive D)
  by_contra hn
  exact (Nat.not_lt_of_ge he) (Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne h hn))

theorem subgroup_wf (D : Type*) [CommGroup D] [Group.FG D] :
    WellFounded ((· > ·) : Subgroup D → Subgroup D → Prop) := by
  haveI := Module.Finite.iff_addGroup_fg.mpr (inferInstance : AddGroup.FG (Additive D))
  have h : WellFoundedGT (Submodule ℤ (Additive D)) := isNoetherian_iff'.mp inferInstance
  exact InvImage.wf (fun K : Subgroup D => K.toAddSubgroup.toIntSubmodule) h.wf

theorem subgroup_fg (K : Subgroup D) : K.FG := by
  haveI := Module.Finite.iff_addGroup_fg.mpr (inferInstance : AddGroup.FG (Additive D))
  exact K.fg_iff_add_fg.mpr
    (Submodule.fg_toAddSubgroup (IsNoetherian.noetherian K.toAddSubgroup.toIntSubmodule))

theorem finite_word_bound (B : Finset D) (hi : ∀ ⦃g⦄, g ∈ B → g⁻¹ ∈ B)
    (hgen : Subgroup.closure (B : Set D) = ⊤) (U : Finset D) :
    ∃ r : ℕ, ∀ g ∈ U, IsWord B r g := by
  have hx (g : D) : ∃ r, IsWord B r g :=
    (exists_isWord_iff_mem_closure hi _).mpr (hgen ▸ Subgroup.mem_top _)
  exact ⟨U.sup (fun g => (hx g).choose),fun g hg => word_mono (fun _ h => h)
    (Finset.le_sup (f := fun g => (hx g).choose) hg) (hx g).choose_spec⟩

theorem inverse_bound {I : Type*} [Finite I] {B : Finset D}
    (hB : ∀ ⦃g⦄, g ∈ B → g⁻¹ ∈ B)
    (hGen : Subgroup.closure (B : Set D) = ⊤)
    (ψ : D →* Multiplicative (I → ℤ)) (P : Subgroup D)
    (hKill : ∀ g ∈ P, ψ g = 1)
    (hTorsion : ∀ g, ψ g = 1 → ∃ n : ℕ, 0 < n ∧ g ^ n ∈ P)
    (M : ℕ) :
    ∃ C : ℕ, ∀ g : D, (∀ i, |(ψ g).toAdd i| ≤ (M : ℤ)) →
      ∃ w, IsWord B C w ∧ g / w ∈ P := by
  classical
  let ψ' : Additive D →+ (I → ℤ) := {
    toFun := fun a => (ψ a.toMul).toAdd
    map_zero' := by change (ψ 1).toAdd = 0; rw [map_one]; rfl
    map_add' := fun a b => by change (ψ (a.toMul * b.toMul)).toAdd = _; rw [map_mul]; rfl }
  have hKill' : ∀ g ∈ P.toAddSubgroup, ψ' g = 0 := by
    intro g hg
    change (ψ g.toMul).toAdd = 0
    rw [hKill g.toMul hg]
    rfl
  have hTorsion' : ∀ g, ψ' g = 0 → ∃ n : ℕ, 0 < n ∧ n • g ∈ P.toAddSubgroup := by
    intro g hg
    have he : ψ g.toMul = 1 := congrArg Multiplicative.ofAdd hg
    exact hTorsion _ he
  obtain ⟨V, hV⟩ := exists_coordinate_box_representatives ψ' P.toAddSubgroup hKill' hTorsion' M
  obtain ⟨C,hC⟩ := finite_word_bound B hB hGen (V.image Additive.toMul)
  refine ⟨C, fun g hg => ?_⟩
  obtain ⟨u,hu,hdiff⟩ := hV (Additive.ofMul g) hg
  exact ⟨u.toMul,hC _ (Finset.mem_image_of_mem _ hu),hdiff⟩

variable [Group.FG H] [Fintype J]

theorem exists_multiplicative_coordinates (e : J → D →* H) (K : Subgroup H) :
    ∃ φ : H →* Multiplicative (Fin (abelianRank D) → ℤ),
      (∀ h ∈ K, φ h = 1) ∧ ∀ j g, φ (e j g) = 1 →
        ∃ n : ℕ, 0 < n ∧ (e j g) ^ n ∈ K := by
  let e' (j : J) : Additive D →+ Additive H := {
    toFun := fun g => Additive.ofMul (e j g.toMul)
    map_zero' := by change Additive.ofMul (e j 1) = 0; rw [map_one]; rfl
    map_add' := fun a b => by
      change Additive.ofMul (e j (a.toMul * b.toMul)) = _
      rw [map_mul]
      rfl }
  have hRank (j : J) : Module.finrank ℚ (Rationalized (Additive D)) ≤ abelianRank D :=
    le_of_eq (finrank_rationalized_eq_abelianRank D)
  obtain ⟨φ', hk, ht⟩ := exists_integral_coordinates (fun _ : J => Additive D) e'
    K.toAddSubgroup (abelianRank D) hRank
  let φ : H →* Multiplicative (Fin (abelianRank D) → ℤ) := {
    toFun := fun h => Multiplicative.ofAdd (φ' (Additive.ofMul h))
    map_one' := by change Multiplicative.ofAdd (φ' 0) = 1; rw [map_zero]; rfl
    map_mul' := fun x y => by
      change Multiplicative.ofAdd (φ' (Additive.ofMul x + Additive.ofMul y)) = _
      rw [map_add]; rfl }
  refine ⟨φ, ?_, ?_⟩
  · intro g hg
    change Multiplicative.ofAdd (φ' (Additive.ofMul g)) = 1
    have hzero := hk (Additive.ofMul g) hg
    rw [hzero]
    rfl
  · intro j g hg
    have hz := congrArg Multiplicative.toAdd hg
    exact ht j (Additive.ofMul g) hz


theorem uniformize (I : Type*) [Finite I] {p : I → ℕ → Prop}
    (h : ∀ i, ∃ k, ∀ l ≥ k, p i l) :
    ∃ k, ∀ i l, k ≤ l → p i l := by
  letI := Fintype.ofFinite I
  choose k hk using h
  exact ⟨Finset.univ.sup k,fun i l hl =>
    hk i _ ((Finset.le_sup (f := k) (Finset.mem_univ i)).trans hl)⟩

/-- A prescribed finite list of possibilities at each depth gives a uniform
stopping depth, even when the list at the next depth grows very quickly. -/
theorem chain_stop (T : ℕ → Finset (Subgroup D)) :
    ∃ n : ℕ, ∀ P : ℕ → Subgroup D, (∀ i, P i ∈ T i) → ∃ i < n, ¬ P i < P (i+1) := by
  let stops (K : Subgroup D) (k n : ℕ) :=
    ∀ P : ℕ → Subgroup D, (∀ i, P i ∈ T i) → P k = K → ∃ i < n, ¬ P i < P (i+1)
  have h (K : Subgroup D) (k : ℕ) : ∃ n, ∀ l ≥ n, stops K k l := by
    induction K using (subgroup_wf D).induction generalizing k with
    | h K ih =>
      have hn (z : T (k+1)) : ∃ n, ∀ l ≥ n, K < z.val → stops z.val (k+1) l := by
        by_cases hz : K < z.val
        · obtain ⟨n,hn⟩ := ih z.val hz (k+1)
          exact ⟨n,fun l hl _ => hn l hl⟩
        · exact ⟨0,fun _ _ hlt => (hz hlt).elim⟩
      obtain ⟨n,hN⟩ := uniformize _ hn
      refine ⟨max n (k+1),fun l hl P hp hk => ?_⟩
      by_cases he : P k < P (k+1)
      · exact hN ⟨_,hp (k+1)⟩ l (by omega) (hk ▸ he) P hp rfl
      · exact ⟨k,by omega,he⟩
  obtain ⟨n,hN⟩ := uniformize (T 0) (fun z => h z.val 0)
  exact ⟨n,fun P hp => hN ⟨_,hp 0⟩ n le_rfl P hp rfl⟩

end SolvableHyperfinite.Grid
end
end

/- Source module MetabelianProof.PaletteGraph -/
section
/- Adapted from the checked local Hirsch hyperfiniteness development. -/






open Set

namespace LocalHirschHyperfinite
namespace FiniteNeighborColoring

variable {X : Type*} {d : ℕ}

/-- The finite maps list the oriented neighbors. Fixed points are ignored. -/
def Proper {C : Type*} (edge : Fin d → X → X) (c : X → C) : Prop :=
  ∀ i x, edge i x ≠ x → c x ≠ c (edge i x)

def Symmetric (edge : Fin d → X → X) : Prop :=
  ∀ i x, edge i x ≠ x → ∃ j, edge j (edge i x) = x

private theorem exists_freshColor (colors : Fin d → Fin (d+1)) :
    ∃ i : Fin (d+1), ∀ j, i ≠ colors j := by
  classical
  let used := Finset.univ.image colors
  have h : ∃ i : Fin (d+1), i ∉ used := by
    by_contra! hc
    have hsub : Finset.univ ⊆ used := fun i _ => hc i
    have hcard : (Finset.univ : Finset (Fin (d+1))).card ≤
        (Finset.univ : Finset (Fin d)).card :=
      (Finset.card_le_card hsub).trans Finset.card_image_le
    simp at hcard
  obtain ⟨i,hi⟩ := h
  exact ⟨i,fun j hEq => hi (hEq.symm ▸ Finset.mem_image_of_mem colors (Finset.mem_univ j))⟩

noncomputable def freshColor (colors : Fin d → Fin (d+1)) : Fin (d+1) :=
  (exists_freshColor colors).choose

theorem freshColor_ne (colors : Fin d → Fin (d+1)) (j : Fin d) :
    freshColor colors ≠ colors j := by
  exact (exists_freshColor colors).choose_spec j

/-- Give a vertex its permanent color when its seed color is reached. -/
noncomputable def greedyState (edge : Fin d → X → X) (seed : X → ℕ) :
    ℕ → X → Fin (d+1)
  | 0, _ => 0
  | n+1, x => if seed x = n then
      freshColor (fun i => greedyState edge seed n (edge i x))
    else greedyState edge seed n x

noncomputable def greedyColor (edge : Fin d → X → X) (seed : X → ℕ) (x : X) : Fin (d+1) :=
  greedyState edge seed (seed x + 1) x

theorem greedyState_stabilizes (edge : Fin d → X → X) (seed : X → ℕ)
    (x : X) {n : ℕ} (h : seed x < n) :
    greedyState edge seed n x = greedyColor edge seed x := by
  change greedyState edge seed n x = greedyState edge seed (seed x+1) x
  refine Nat.le_induction rfl (fun k hk ih => ?_) n (Nat.succ_le_of_lt h)
  rw [greedyState,if_neg (by omega)]
  exact ih

theorem greedyColor_proper (edge : Fin d → X → X) (hSym : Symmetric edge)
    {seed : X → ℕ} (hseed : Proper edge seed) : Proper edge (greedyColor edge seed) := by
  have low (x : X) (i : Fin d) (hle : seed (edge i x) < seed x) :
      greedyColor edge seed x ≠ greedyColor edge seed (edge i x) := by
    change greedyState edge seed (seed x+1) x ≠ greedyColor edge seed (edge i x)
    rw [greedyState,if_pos rfl]
    have h := greedyState_stabilizes edge seed (edge i x) hle
    rw [← h]
    exact freshColor_ne _ i
  intro i x hne
  cases lt_or_gt_of_ne (hseed i x hne) with
  | inl h =>
    obtain ⟨j,hj⟩ := hSym i x hne
    have hh := low (edge i x) j (by simpa only [hj] using h)
    rw [hj] at hh
    exact hh.symm
  | inr h => exact low x i h

section Measurable
variable [MeasurableSpace X]

theorem greedyColor_measurable (edge : Fin d → X → X) (he : ∀ i, Measurable (edge i))
    {seed : X → ℕ} (hseed : Measurable seed) : Measurable (greedyColor edge seed) := by
  classical
  have hstate (n : ℕ) : Measurable (greedyState edge seed n) := by
    induction n with
    | zero => exact measurable_const
    | succ n ih =>
      have htuple : Measurable (fun x i => greedyState edge seed n (edge i x)) :=
        measurable_pi_lambda _ (fun i => ih.comp (he i))
      have htest : MeasurableSet {x | seed x = n} :=
        hseed (measurableSet_singleton n)
      exact ((measurable_of_countable freshColor).comp htuple).piecewise htest ih
  have hprod : Measurable (fun p : ℕ × X => greedyState edge seed (p.1+1) p.2) :=
    measurable_from_prod_countable_right (fun n => hstate (n+1))
  exact hprod.comp (hseed.prodMk measurable_id)

theorem exists_countable_seed [MeasurableSpace.CountablySeparated X]
    (edge : Fin d → X → X) (he : ∀ i, Measurable (edge i)) :
    ∃ c : X → ℕ, Measurable c ∧ Proper edge c := by
  classical
  obtain ⟨b,hb,hbInj⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated (α := X)
  let test (n : ℕ) (x : X) : Prop :=
    ∀ i : Fin d, edge i x = x ∨ ∃ k : Fin n, b x k.val ≠ b (edge i x) k.val
  have hex (x : X) : ∃ n, test n x := by
    have hw (i : Fin d) : ∃ k, edge i x ≠ x → b x k ≠ b (edge i x) k := by
      by_cases h : edge i x = x
      · exact ⟨0,fun hn => (hn h).elim⟩
      · have hneq : b x ≠ b (edge i x) := fun hh => h (hbInj hh.symm)
        have he : ∃ k, b x k ≠ b (edge i x) k := by
          by_contra! hn
          exact hneq (funext hn)
        obtain ⟨k,hk⟩ := he
        exact ⟨k,fun _ => hk⟩
    choose k hk using hw
    let n := (Finset.univ : Finset (Fin d)).sup k + 1
    refine ⟨n,fun i => ?_⟩
    by_cases hi : edge i x = x
    · exact Or.inl hi
    · have hlt : k i < n := Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))
      exact Or.inr ⟨⟨k i,hlt⟩,hk i hi⟩
  have hm (n : ℕ) : MeasurableSet {x | test n x} := by
    have heq : {x | test n x} =
        ⋂ i : Fin d, {x | edge i x = x} ∪
          ⋃ k : Fin n, {x | b x k.val ≠ b (edge i x) k.val} := by
      ext x
      simp [test]
    rw [heq]
    apply MeasurableSet.iInter
    intro i
    have hE : {x | edge i x = x} = {x | b (edge i x) = b x} := by
      ext x
      simp [hbInj.eq_iff]
    rw [hE]
    refine (measurableSet_eq_fun (hb.comp (he i)) hb).union (MeasurableSet.iUnion fun k => ?_)
    exact (measurableSet_eq_fun ((measurable_pi_apply k.val).comp hb)
      ((measurable_pi_apply k.val).comp (hb.comp (he i)))).compl
  let Code := Σ n : ℕ, Fin n → Bool
  obtain ⟨enc,henc⟩ := exists_injective_nat Code
  let code (n : ℕ) (x : X) := enc ⟨n,fun i => b x i.val⟩
  have hcode (n : ℕ) : Measurable (code n) := by
    let f (u : Fin n → Bool) := enc ⟨n,u⟩
    exact (measurable_of_countable f).comp
      (measurable_pi_lambda _ (fun i => (measurable_pi_apply i.val).comp hb))
  let depth (x : X) := Nat.find (hex x)
  let seed (x : X) := code (depth x) x
  refine ⟨seed,Measurable.find hcode hm hex,?_⟩
  intro i x hi heq
  have hEq : (⟨depth x,fun j => b x j.val⟩ : Code) =
      ⟨depth (edge i x),fun j => b (edge i x) j.val⟩ := henc heq
  have hDepth : depth x = depth (edge i x) := congrArg Sigma.fst hEq
  have hx := (Nat.find_spec (hex x) i).resolve_left hi
  obtain ⟨j,hj⟩ := hx
  let read (s : Code) := if h : j.val < s.1 then s.2 ⟨j.val,h⟩ else false
  have hbit := congrArg read hEq
  have hi₁ : j.val < depth x := j.isLt
  have hi₂ : j.val < depth (edge i x) := hDepth ▸ hi₁
  exact hj (by simpa only [read,dif_pos hi₁,dif_pos hi₂] using hbit)

/-- A symmetric finite enumeration of Borel neighbors admits a proper Borel coloring. -/
theorem exists_borel_greedy_coloring [StandardBorelSpace X]
    (edge : Fin d → X → X) (he : ∀ i, Measurable (edge i)) (hs : Symmetric edge) :
    ∃ c : X → Fin (d+1), Measurable c ∧ Proper edge c := by
  obtain ⟨seed,hm,hproper⟩ := exists_countable_seed edge he
  exact ⟨greedyColor edge seed,greedyColor_measurable edge he hm,greedyColor_proper edge hs hproper⟩

end Measurable
end FiniteNeighborColoring
end LocalHirschHyperfinite
end

/- Source module MetabelianProof.PaletteCompression -/
section
/- Adapted from the checked local Hirsch hyperfiniteness development. -/





namespace LocalHirschHyperfinite.FiniteNeighborColoring

variable {X Y : Type*} {d : ℕ}

def follow (edge : Fin d → X → X) : List (Fin d) → X → X
  | [], x => x
  | a :: w, x => follow edge w (edge a x)

theorem follow_append (edge : Fin d → X → X) (a b : List (Fin d)) (x : X) :
    follow edge (a ++ b) x = follow edge b (follow edge a x) := by
  induction a generalizing x with
  | nil => rfl
  | cons i w ih => exact ih (edge i x)

def AgreeOnBall {C : Type*} (edge : Fin d → X → X) (edge' : Fin d → Y → Y)
    (f : X → C) (f' : Y → C) (x : X) (y : Y) (r : ℕ) : Prop :=
  ∀ w : List (Fin d), w.length ≤ r → f (follow edge w x) = f' (follow edge' w y)

theorem AgreeOnBall.center {C : Type*} {edge : Fin d → X → X} {edge' : Fin d → Y → Y}
    {f : X → C} {f' : Y → C} {x : X} {y : Y} {r : ℕ}
    (h : AgreeOnBall edge edge' f f' x y r) : f x = f' y :=
  h [] (Nat.zero_le _)

theorem AgreeOnBall.mono {C : Type*} {edge : Fin d → X → X} {edge' : Fin d → Y → Y}
    {f : X → C} {f' : Y → C} {x : X} {y : Y} {r s : ℕ}
    (h : AgreeOnBall edge edge' f f' x y s) (hrs : r ≤ s) :
    AgreeOnBall edge edge' f f' x y r := fun w hw => h w (hw.trans hrs)

theorem AgreeOnBall.follow {C : Type*} {edge : Fin d → X → X} {edge' : Fin d → Y → Y}
    {f : X → C} {f' : Y → C} {x : X} {y : Y} {r s : ℕ}
    (h : AgreeOnBall edge edge' f f' x y s) (w : List (Fin d))
    (hw : w.length + r ≤ s) :
    AgreeOnBall edge edge' f f' (follow edge w x) (follow edge' w y) r := by
  intro v hv
  rw [← follow_append, ← follow_append]
  exact h (w ++ v) (by simpa using (Nat.add_le_add_left hv _).trans hw)

theorem greedyState_local (edge : Fin d → X → X) (edge' : Fin d → Y → Y)
    (f : X → ℕ) (f' : Y → ℕ) (n : ℕ) (x : X) (y : Y)
    (h : AgreeOnBall edge edge' f f' x y n) :
    greedyState edge f n x = greedyState edge' f' n y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    simp only [greedyState, h.center]
    split
    · apply congrArg freshColor
      funext i
      apply ih
      exact h.follow [i] (by simp [Nat.add_comm])
    · exact ih _ _ (h.mono (Nat.le_succ _))

theorem greedyColor_local (edge : Fin d → X → X) (edge' : Fin d → Y → Y)
    (f : X → ℕ) (f' : Y → ℕ) (M : ℕ) (x : X) (y : Y)
    (hx : f x < M) (h : AgreeOnBall edge edge' f f' x y M) :
    greedyColor edge f x = greedyColor edge' f' y := by
  unfold greedyColor
  rw [← h.center]
  exact greedyState_local edge edge' f f' (f x+1) x y (h.mono hx)

def binaryWidth (m : ℕ) := Nat.clog 2 m + 1

def bitPalette (d m : ℕ) := (binaryWidth m * 2)^d

private theorem distinguish_bit {m : ℕ} {a b : Fin m} (hn : a ≠ b) :
    ∃ j : Fin (binaryWidth m), a.val.testBit j.val ≠ b.val.testBit j.val := by
  by_contra! he
  apply hn
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < binaryWidth m
  · exact he ⟨j,hj⟩
  · have hM : m ≤ 2^j := (Nat.clog_le_iff_le_pow Nat.one_lt_two).mp
      (by unfold binaryWidth at hj; omega)
    rw [Nat.testBit_lt_two_pow (a.isLt.trans_le hM),
      Nat.testBit_lt_two_pow (b.isLt.trans_le hM)]

noncomputable def bitPosition {m : ℕ} (a b : Fin m) : Fin (binaryWidth m) := by
  classical
  exact if hn : a ≠ b then (distinguish_bit hn).choose else ⟨0,Nat.succ_pos _⟩

theorem bitPosition_works {m : ℕ} {a b : Fin m} (hn : a ≠ b) :
    a.val.testBit (bitPosition a b).val ≠ b.val.testBit (bitPosition a b).val := by
  classical
  unfold bitPosition
  rw [dif_pos hn]
  exact (distinguish_bit hn).choose_spec

noncomputable def tupleCode (d m : ℕ) :
    (Fin d → Fin (binaryWidth m) × Bool) ≃ Fin (bitPalette d m) :=
  (Fintype.equivFin _).trans (finCongr (by simp [bitPalette,Fintype.card_prod]))

/-- A single recoloring step stores one distinguishing bit and its position per neighbor. -/
noncomputable def bitCompress {m : ℕ} (edge : Fin d → X → X) (q : X → Fin m)
    (x : X) : Fin (bitPalette d m) :=
  tupleCode d m (fun i =>
    let k := bitPosition (q x) (q (edge i x))
    (k,(q x).val.testBit k.val))

theorem bitCompress_proper {m : ℕ} (edge : Fin d → X → X)
    {q : X → Fin m} (h : Proper edge q) : Proper edge (bitCompress edge q) := by
  intro i x he heq
  have htuple := (tupleCode d m).injective heq
  have hi := congrFun htuple i
  have hIdx := congrArg Prod.fst hi
  have hVal := congrArg Prod.snd hi
  have hb := bitPosition_works (h i x he)
  change bitPosition (q x) (q (edge i x)) =
    bitPosition (q (edge i x)) (q (edge i (edge i x))) at hIdx
  change (q x).val.testBit (bitPosition (q x) (q (edge i x))).val =
    (q (edge i x)).val.testBit (bitPosition (q (edge i x)) (q (edge i (edge i x)))).val at hVal
  rw [← hIdx] at hVal
  exact hb hVal

theorem bitCompress_local {m : ℕ} (edge : Fin d → X → X) (edge' : Fin d → Y → Y)
    (q : X → Fin m) (q' : Y → Fin m) (x : X) (y : Y)
    (h : AgreeOnBall edge edge' q q' x y 1) :
    bitCompress edge q x = bitCompress edge' q' y := by
  apply congrArg (tupleCode d m)
  funext i
  have hn := h [i] (by simp)
  change q (edge i x) = q' (edge' i y) at hn
  simp only [h.center,hn]

theorem agree_bitCompress {m r : ℕ} {edge : Fin d → X → X} {edge' : Fin d → Y → Y}
    {q : X → Fin m} {q' : Y → Fin m} {x : X} {y : Y}
    (h : AgreeOnBall edge edge' q q' x y (r+1)) :
    AgreeOnBall edge edge' (bitCompress edge q) (bitCompress edge' q') x y r :=
  fun w hw => bitCompress_local edge edge' q q' _ _
    (h.follow w (Nat.add_le_add_right hw 1))

def compressedRadius (d m : ℕ) := bitPalette d (bitPalette d (bitPalette d m)) + 3

/-- Three bit rounds followed by the finite greedy rule. -/
noncomputable def compress {m : ℕ} (edge : Fin d → X → X) (q : X → Fin m) :
    X → Fin (d+1) :=
  greedyColor edge fun x => (bitCompress edge (bitCompress edge (bitCompress edge q)) x).val

theorem compress_proper {m : ℕ} (edge : Fin d → X → X) (hs : Symmetric edge)
    {q : X → Fin m} (hq : Proper edge q) : Proper edge (compress edge q) := by
  apply greedyColor_proper edge hs
  intro i x hx he
  exact bitCompress_proper _ (bitCompress_proper _ (bitCompress_proper _ hq)) i x hx (Fin.ext he)

theorem compress_local {m : ℕ} (edge : Fin d → X → X) (edge' : Fin d → Y → Y)
    (q : X → Fin m) (q' : Y → Fin m) (x : X) (y : Y)
    (h : AgreeOnBall edge edge' q q' x y (compressedRadius d m)) :
    compress edge q x = compress edge' q' y := by
  let q₃ := bitCompress edge (bitCompress edge (bitCompress edge q))
  let q₃' := bitCompress edge' (bitCompress edge' (bitCompress edge' q'))
  let M := bitPalette d (bitPalette d (bitPalette d m))
  have he : AgreeOnBall edge edge' q₃ q₃' x y M :=
    agree_bitCompress (agree_bitCompress (agree_bitCompress h))
  exact greedyColor_local edge edge' (fun z => (q₃ z).val) (fun z => (q₃' z).val) M x y
    (q₃ x).isLt (fun w hw => congrArg Fin.val (he w hw))

section MeasurableFamilies

variable {A : Type*} [MeasurableSpace A]

theorem bitCompress_measurable_family {m : ℕ} (edge : Fin d → X → X)
    {q : A → X → Fin m} (hq : ∀ x, Measurable (fun a => q a x)) (x : X) :
    Measurable (fun a => bitCompress edge (q a) x) := by
  let f (p : Fin m × Fin m) := (bitPosition p.1 p.2,p.1.val.testBit (bitPosition p.1 p.2).val)
  have hf (i : Fin d) : Measurable (fun a => f (q a x,q a (edge i x))) :=
    (measurable_of_countable f).comp ((hq x).prodMk (hq (edge i x)))
  exact (measurable_of_countable (tupleCode d m)).comp (measurable_pi_lambda _ hf)

theorem greedyColor_measurable_family (edge : Fin d → X → X)
    {q : A → X → ℕ} (hq : ∀ x, Measurable (fun a => q a x)) (x : X) :
    Measurable (fun a => greedyColor edge (q a) x) := by
  classical
  have hs (n : ℕ) (v : X) : Measurable (fun a => greedyState edge (q a) n v) := by
    induction n generalizing v with
    | zero => exact measurable_const
    | succ n ih =>
      have ht : Measurable (fun a i => greedyState edge (q a) n (edge i v)) :=
        measurable_pi_lambda _ (fun i => ih (edge i v))
      exact ((measurable_of_countable freshColor).comp ht).piecewise
        ((hq v) (measurableSet_singleton n)) (ih v)
  have hprod : Measurable (fun p : ℕ × A => greedyState edge (q p.2) (p.1+1) x) :=
    measurable_from_prod_countable_right (fun n => hs (n+1) x)
  exact hprod.comp ((hq x).prodMk measurable_id)

theorem compress_measurable_family {m : ℕ} (edge : Fin d → X → X)
    {q : A → X → Fin m} (hq : ∀ x, Measurable (fun a => q a x)) (x : X) :
    Measurable (fun a => compress edge (q a) x) := by
  apply greedyColor_measurable_family edge _ x
  intro y
  exact (measurable_of_countable Fin.val).comp (bitCompress_measurable_family edge
    (bitCompress_measurable_family edge (bitCompress_measurable_family edge hq)) y)

end MeasurableFamilies

end LocalHirschHyperfinite.FiniteNeighborColoring
end

/- Source module MetabelianProof.PaletteDistinct -/
section
set_option maxHeartbeats 1000000
noncomputable section

namespace LocalHirschHyperfinite.FiniteNeighborColoring

variable {X : Type*} {d m : ℕ}

/-- Distinct colors visible from a vertex, excluding its own color. -/
def seenColors (q : Fin m) (other : Fin d → Fin m) : Finset (Fin m) :=
  (Finset.univ.image other).erase q

def paletteBound (B m : ℕ) : ℕ :=
  (1 + 2 * binaryWidth m)^B

private def feature (a b : Fin m) : Fin (binaryWidth m) × Bool :=
  let i := bitPosition a b
  (i,a.val.testBit i.val)

/-- Sort the distinct colors before filling in the bounded list of features. -/
private def packed (B : ℕ) (a : Fin m) (S : Finset (Fin m)) (i : Fin B) :
    Option (Fin (binaryWidth m) × Bool) :=
  if h : i.val < S.card then
    some (feature a (S.orderEmbOfFin rfl ⟨i.val,h⟩))
  else none

private def packedEquiv (B m : ℕ) :
    (Fin B → Option (Fin (binaryWidth m) × Bool)) ≃ Fin (paletteBound B m) :=
  Fintype.equivFinOfCardEq (by simp [paletteBound,mul_comm,add_comm])

private theorem packed_of_mem (B : ℕ) (a : Fin m) (S : Finset (Fin m)) (hS : S.card ≤ B)
    (b : Fin m) (hb : b ∈ S) : ∃ i, packed B a S i = some (feature a b) := by
  have hr : b ∈ Set.range (S.orderEmbOfFin rfl) := (S.range_orderEmbOfFin rfl).symm ▸ hb
  obtain ⟨i,hi⟩ := hr
  let j : Fin B := ⟨i.val,i.isLt.trans_le hS⟩
  refine ⟨j,?_⟩
  simp only [packed,j,dif_pos i.isLt]
  have hji : (⟨i.val,i.isLt⟩ : Fin S.card) = i := rfl
  rw [hji,hi]

private theorem packed_bit (B : ℕ) (a : Fin m) (S : Finset (Fin m)) (i : Fin B)
    (r : Fin (binaryWidth m) × Bool) (h : packed B a S i = some r) :
    r.2 = a.val.testBit r.1.val := by
  unfold packed at h
  split at h
  · have he := Option.some.inj h
    rw [← he]
    rfl
  · cases h

/-- One Borel recoloring step, with a palette controlled by the number of
distinct neighboring colors at each vertex. -/
def reduceDistinct (B : ℕ) (edge : Fin d → X → X) (q : X → Fin m) (x : X) :
    Fin (paletteBound B m) :=
  packedEquiv B m (packed B (q x) (seenColors (q x) (fun i => q (edge i x))))

theorem reduceDistinct_preserves (B : ℕ) (edge : Fin d → X → X) {q : X → Fin m}
    (hB : ∀ x, (seenColors (q x) (fun i => q (edge i x))).card ≤ B) :
    ∀ i x, q x ≠ q (edge i x) → reduceDistinct B edge q x ≠ reduceDistinct B edge q (edge i x) := by
  intro i x hn he
  let y := edge i x
  have hmem : q y ∈ seenColors (q x) (fun j => q (edge j x)) := by
    refine Finset.mem_erase.mpr ⟨hn.symm,?_⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  obtain ⟨j,hj⟩ := packed_of_mem B (q x)
    (seenColors (q x) (fun i => q (edge i x))) (hB x) (q y) hmem
  have h' := congrFun ((packedEquiv B m).injective he) j
  change packed B (q x) _ j = packed B (q y) _ j at h'
  have hbit := packed_bit B (q y) _ j _ (h'.symm.trans hj)
  exact bitPosition_works hn (by simpa only [feature] using hbit)

theorem reduceDistinct_proper (B : ℕ) (edge : Fin d → X → X) {q : X → Fin m}
    (hProper : Proper edge q)
    (hB : ∀ x, (seenColors (q x) (fun i => q (edge i x))).card ≤ B) :
    Proper edge (reduceDistinct B edge q) :=
  fun i x hi => reduceDistinct_preserves B edge hB i x (hProper i x hi)

theorem reduceDistinct_congr (B : ℕ) (edge : Fin d → X → X) (q : X → Fin m)
    {x y : X} (h : q x = q y) (hn : ∀ i, q (edge i x) = q (edge i y)) :
    reduceDistinct B edge q x = reduceDistinct B edge q y := by
  unfold reduceDistinct
  rw [h,funext hn]

theorem reduceDistinct_measurable [MeasurableSpace X] (B : ℕ) (edge : Fin d → X → X)
    (he : ∀ i, Measurable (edge i)) {q : X → Fin m} (hq : Measurable q) :
    Measurable (reduceDistinct B edge q) := by
  let f (u : Fin m × (Fin d → Fin m)) :=
    packedEquiv B m (packed B u.1 (seenColors u.1 u.2))
  have hu : Measurable (fun x i => q (edge i x)) :=
    measurable_pi_lambda _ (fun i => hq.comp (he i))
  change Measurable (fun x => f (q x,fun i => q (edge i x)))
  have hf : Measurable f := measurable_of_countable f
  exact hf.comp (hq.prodMk hu)

end LocalHirschHyperfinite.FiniteNeighborColoring
end
end

/- Source module SolvableProof.Local -/
section
noncomputable section
namespace SolvableHyperfinite

open scoped Pointwise
open LocalHirschHyperfinite.FiniteNeighborColoring

variable {G X A B C I : Type*} [Group G] [MulAction G X]

/-- A finite list of queries to translates of the original observation suffices. -/
def Reads (G : Type*) [Group G] [MulAction G X] (f : X → A) (q : X → B) : Prop :=
  ∃ V : Finset G, ∀ x y : X, (∀ g ∈ V, f (g • x) = f (g • y)) → q x = q y

variable {f : X → A} {q : X → B} {r : X → C}

theorem reads_id (G : Type*) [Group G] [MulAction G X] (f : X → A) : Reads G f f := by
  classical
  exact ⟨{1},fun x y h => by simpa using h 1 (by simp)⟩

theorem reads_const (G : Type*) [Group G] [MulAction G X] (f : X → A) (b : B) :
    Reads G f (fun _ => b) := ⟨∅,fun _ _ _ => rfl⟩

theorem Reads.comp (hq : Reads G f q) (u : B → C) :
    Reads G f (fun x => u (q x)) := by
  obtain ⟨V,hV⟩ := hq
  exact ⟨V,fun x y h => congrArg u (hV x y h)⟩

theorem Reads.pair (hq : Reads G f q) (hr : Reads G f r) :
    Reads G f (fun x => (q x,r x)) := by
  classical
  obtain ⟨V,hV⟩ := hq
  obtain ⟨W,hW⟩ := hr
  exact ⟨V ∪ W,fun x y h => Prod.ext
    (hV x y (fun g hg => h g (Finset.mem_union_left _ hg)))
    (hW x y (fun g hg => h g (Finset.mem_union_right _ hg)))⟩

theorem Reads.move (hq : Reads G f q) (g : G) :
    Reads G f (fun x => q (g • x)) := by
  classical
  obtain ⟨V,hV⟩ := hq
  refine ⟨V.image (· * g),fun x y h => hV _ _ (fun a ha => ?_)⟩
  simpa only [mul_smul] using h (a*g) (Finset.mem_image_of_mem _ ha)

theorem Reads.trans (hq : Reads G f q) (hr : Reads G q r) : Reads G f r := by
  classical
  obtain ⟨W,hW⟩ := hr
  obtain ⟨V,hV⟩ := hq
  refine ⟨V * W, fun x y h => hW _ _ (fun w hw => hV _ _ (fun v hv => ?_))⟩
  simpa only [mul_smul] using h (v*w) (Finset.mul_mem_mul hv hw)

theorem reads_pi [Finite I] {u : X → I → B} (h : ∀ i, Reads G f (fun x => u x i)) :
    Reads G f u := by
  classical
  letI := Fintype.ofFinite I
  unfold Reads at h
  choose V hV using h
  refine ⟨Finset.univ.biUnion V,fun x y e => funext (fun i => hV i x y ?_)⟩
  exact fun g hg => e _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hg⟩)

theorem Reads.by_cases {p : X → Prop} {r : X → B} [DecidablePred p]
    (hp : Reads G f p) (hq : Reads G f q) (hr : Reads G f r) :
    Reads G f (fun x => if p x then q x else r x) := by
  classical
  obtain ⟨V,hV⟩ := hp.pair (hq.pair hr)
  refine ⟨V,fun x y h => ?_⟩
  obtain ⟨e,d,c⟩ := Prod.mk.inj (hV x y h) |>.imp_right Prod.mk.inj
  by_cases he : p x
  · simp only [if_pos he, if_pos (e.mp he),d]
  · simp only [if_neg he, if_neg (show ¬ p y by rwa [← e]),c]

theorem Reads.prop {p t : X → Prop} (hp : Reads G f p) (ht : Reads G f t)
    (op : Prop → Prop → Prop) : Reads G f (fun x => op (p x) (t x)) :=
  (hp.pair ht).comp (fun v => op v.1 v.2)

theorem reads_ex [Finite I] {u : X → I → Prop} (h : ∀ i, Reads G f (fun x => u x i)) :
    Reads G f (fun x => ∃ i, u x i) := (reads_pi h).comp (fun t => ∃ i, t i)

theorem reads_lift {u : X → B} {r : X → C} (hu : Reads G f u)
    (h : ∀ x y, u x = u y → r x = r y) : Reads G f r := by
  obtain ⟨V,hV⟩ := hu
  exact ⟨V,fun x y he => h x y (hV x y he)⟩

theorem reads_choose [Finite I] {p : X → I → Prop}
    (hp : ∀ i, Reads G f (fun x => p x i)) (h : ∀ x, ∃ i, p x i) :
    ∃ u : X → I, Reads G f u ∧ ∀ x, p x (u x) := by
  classical
  let u (x : X) := (h x).choose
  refine ⟨u,reads_lift (reads_pi hp) ?_,fun x => (h x).choose_spec⟩
  intro x y e
  unfold u
  have congrChoose (s t : I → Prop) (hu : ∃ i,s i) (hv : ∃ i,t i) (e' : s = t) :
      hu.choose = hv.choose := by subst t; rfl
  exact congrChoose _ _ _ _ e

theorem reads_shift [Finite I] {g : I → G} {u : X → I} (hu : Reads G f u)
    (hq : Reads G f q) : Reads G f (fun x => q (g (u x) • x)) :=
  (hu.pair (reads_pi (u := fun x i => q (g i • x)) (fun i => hq.move _))).comp
    (fun z => z.2 z.1)

theorem Reads.finite_range [Finite A] (h : Reads G f q) : (Set.range q).Finite := by
  classical
  obtain ⟨V,hV⟩ := h
  let row (x : X) := fun a : V => f (a.val • x)
  have e (x y : X) (hxy : row x = row y) : q x = q y :=
    hV x y (fun g hg => congrFun hxy ⟨g,hg⟩)
  let code (u : Set.range q) := row u.property.choose
  have hI : Function.Injective code := by
    intro x y hxy
    exact Subtype.ext ((x.property.choose_spec.symm.trans (e _ _ hxy)).trans y.property.choose_spec)
  exact Finite.of_injective code hI

section Greedy

variable {d m : ℕ} (s : Fin d → G)

theorem greedy_preserves (edge : Fin d → X → X) (hs : Symmetric edge) (seed : X → ℕ) :
    ∀ i x, seed x ≠ seed (edge i x) → greedyColor edge seed x ≠ greedyColor edge seed (edge i x) := by
  have low (x : X) (i : Fin d) (hle : seed (edge i x) < seed x) :
      greedyColor edge seed x ≠ greedyColor edge seed (edge i x) := by
    change greedyState edge seed (seed x+1) x ≠ greedyState edge seed (seed (edge i x)+1) (edge i x)
    rw [greedyState,if_pos rfl]
    have h := greedyState_stabilizes edge seed (edge i x) hle
    unfold greedyColor at h
    rw [← h]
    exact freshColor_ne _ i
  intro i x hn
  cases lt_or_gt_of_ne hn with
  | inl h =>
    obtain ⟨j,hj⟩ := hs i x (fun he => hn (congrArg seed he.symm))
    have ha := low (edge i x) j (by rwa [hj])
    rw [hj] at ha
    exact ha.symm
  | inr h => exact low x i h

theorem reads_greedy_state {seed : X → ℕ} (h : Reads G f seed) (n : ℕ) :
    Reads G f (greedyState (fun i x => s i • x) seed n) := by
  induction n with
  | zero => exact reads_const _ _ _
  | succ n ih =>
    let u := greedyState (fun i x => s i • x) seed n
    have hr := (h.pair ih).pair (reads_pi (u := fun x i => u (s i • x)) (fun i => ih.move _))
    refine reads_lift hr ?_
    intro x y he
    rcases Prod.mk.inj he with ⟨h₁,h₂⟩
    obtain ⟨ha,hb⟩ := Prod.mk.inj h₁
    change u x = u y at hb
    simp only [greedyState,ha]
    split
    · exact congrArg freshColor h₂
    · exact hb

theorem reads_greedy {seed : X → ℕ} (h : Reads G f seed) (hb : ∀ x, seed x < m) :
    Reads G f (greedyColor (fun i x => s i • x) seed) := by
  refine reads_lift (h.pair (reads_pi
    (u := fun x (i : Fin m) => greedyState (fun j y => s j • y) seed (i.val+1) x)
    (fun i => reads_greedy_state s h _))) ?_
  intro x y e
  obtain ⟨ex,ev⟩ := Prod.mk.inj e
  simpa only [greedyColor,ex] using congrFun ev ⟨seed x,hb x⟩

theorem reads_reduction (B : ℕ) {u : X → Fin m} (h : Reads G f u) :
    Reads G f (reduceDistinct B (fun i x => s i • x) u) := by
  refine reads_lift (h.pair (reads_pi (u := fun x i => u (s i • x)) (fun i => h.move _))) ?_
  intro x y e
  obtain ⟨ex,ev⟩ := Prod.mk.inj e
  exact reduceDistinct_congr B _ _ ex (congrFun ev)

end Greedy

end SolvableHyperfinite
end
end

/- Source module MetabelianProof.PaletteBox -/
section
noncomputable section

namespace MetabelianHyperfinite.PaletteBox

open scoped BigOperators

variable {I J H K : Type*} [Fintype I] [Fintype J] [CommGroup H] [CommGroup K]

def eval (a : I → H) (v : I → ℤ) : H := ∏ i, a i ^ v i

theorem eval_zero (a : I → H) : eval a 0 = 1 := by
  simp [eval]

theorem eval_add (a : I → H) (v w : I → ℤ) : eval a (v+w) = eval a v * eval a w := by
  simp only [eval,Pi.add_apply,zpow_add,Finset.prod_mul_distrib]

theorem eval_neg (a : I → H) (v : I → ℤ) : eval a (-v) = (eval a v)⁻¹ := by
  simp only [eval,Pi.neg_apply,zpow_neg,Finset.prod_inv_distrib]

theorem eval_single [DecidableEq I] (a : I → H) (i : I) : eval a (Pi.single i 1) = a i := by
  rw [eval,Finset.prod_eq_single_of_mem i (Finset.mem_univ i)]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]

theorem eval_extend (a : I → H) (b : J → K) (e : I ↪ J) (f : H →* K)
    (h : ∀ i, b (e i) = f (a i)) (v : I → ℤ) :
    eval b (Function.extend e v 0) = f (eval a v) := by
  classical
  let fext := Function.extend e v 0
  change ∏ j : J, b j ^ fext j = f (∏ i : I, a i ^ v i)
  rw [map_prod]
  calc
    (∏ j : J, b j ^ fext j) = ∏ j ∈ Finset.univ.map e, b j ^ fext j := by
      symm
      refine Finset.prod_subset (Finset.subset_univ _) (fun j _ hj => ?_)
      have hnot : ¬∃ i : I, e i = j := by
        rintro ⟨i,rfl⟩
        exact hj (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
      rw [show fext j = 0 from Function.extend_apply' v (0 : J → ℤ) j hnot, zpow_zero]
    _ = _ := by
      rw [Finset.prod_map]
      apply Finset.prod_congr rfl
      intro i _
      simp only [h, map_zpow]
      rw [show fext (e i) = v i from e.injective.extend_apply v 0 i]

def coords (I : Type*) [Fintype I] (r : ℕ) : Finset (I → ℤ) := by
  classical
  exact Fintype.piFinset fun _ : I => Finset.Icc (-(r : ℤ)) (r : ℤ)

@[simp] theorem mem_coords {r : ℕ} {v : I → ℤ} :
    v ∈ coords I r ↔ ∀ i, -(r : ℤ) ≤ v i ∧ v i ≤ (r : ℤ) := by
  classical
  simp only [coords,Fintype.mem_piFinset,Finset.mem_Icc]

def box (a : I → H) (r : ℕ) : Finset H := by
  classical
  exact (coords I r).image (eval a)

@[simp] theorem mem_box {a : I → H} {r : ℕ} {h : H} :
    h ∈ box a r ↔ ∃ v : I → ℤ, (∀ i, -(r : ℤ) ≤ v i ∧ v i ≤ (r : ℤ)) ∧ eval a v = h := by
  classical
  simp only [box,Finset.mem_image,mem_coords]

theorem box_card (a : I → H) (r : ℕ) : (box a r).card ≤ (2*r+1) ^ Fintype.card I := by
  classical
  refine (Finset.card_image_le (s := coords I r)).trans ?_
  apply le_of_eq
  have hc : (Finset.Icc (-(r : ℤ)) (r : ℤ)).card = 2*r+1 := by
    rw [Int.card_Icc]
    omega
  simp [coords,Fintype.card_piFinset,hc]

theorem box_one (a : I → H) (r : ℕ) : 1 ∈ box a r :=
  mem_box.mpr ⟨0,fun _ => by simp,eval_zero a⟩

theorem box_inv (a : I → H) {r : ℕ} {h : H} (hh : h ∈ box a r) : h⁻¹ ∈ box a r := by
  obtain ⟨v,hv,rfl⟩ := mem_box.mp hh
  refine mem_box.mpr ⟨-v,fun i => ?_,eval_neg a v⟩
  have hi := hv i
  change -(r : ℤ) ≤ -(v i) ∧ -(v i) ≤ (r : ℤ)
  omega

theorem box_mul (a : I → H) {r s : ℕ} {h k : H}
    (hh : h ∈ box a r) (hk : k ∈ box a s) : h*k ∈ box a (r+s) := by
  obtain ⟨v,hv,rfl⟩ := mem_box.mp hh
  obtain ⟨w,hw,rfl⟩ := mem_box.mp hk
  refine mem_box.mpr ⟨v+w,fun i => ?_,eval_add a v w⟩
  have hvi := hv i
  have hwi := hw i
  change -((r+s : ℕ) : ℤ) ≤ v i + w i ∧ v i + w i ≤ ((r+s : ℕ) : ℤ)
  omega

theorem box_mono (a : I → H) {r s : ℕ} (hrs : r ≤ s) : box a r ⊆ box a s := by
  intro h hh
  obtain ⟨v,hv,he⟩ := mem_box.mp hh
  exact mem_box.mpr ⟨v,fun i => by have hi := hv i; omega,he⟩

theorem box_single (a : I → H) (i : I) : a i ∈ box a 1 := by
  classical
  exact mem_box.mpr ⟨Pi.single i 1,fun j => by
    by_cases h : j = i
    · subst j; simp
    · simp [Pi.single_eq_of_ne h],eval_single a i⟩

theorem box_map {a : I → H} {b : J → K} (e : I ↪ J) (f : H →* K)
    (h : ∀ i, b (e i) = f (a i)) {r : ℕ} {g : H} (hg : g ∈ box a r) :
    f g ∈ box b r := by
  obtain ⟨v,hv,rfl⟩ := mem_box.mp hg
  refine mem_box.mpr ⟨Function.extend e v 0,fun j => ?_,eval_extend a b e f h v⟩
  by_cases hi : ∃ i : I, e i = j
  · obtain ⟨i,rfl⟩ := hi
    rw [e.injective.extend_apply]
    exact hv i
  · rw [Function.extend_apply' _ _ _ hi]
    simp

end MetabelianHyperfinite.PaletteBox
end
end

/- Source module MetabelianProof.PaletteLattice -/
section
set_option maxHeartbeats 1000000
noncomputable section

namespace MetabelianHyperfinite.PaletteBox

open PaletteWord
open scoped IsMulCommutative

variable {G : Type*} [Group G] (A : Subgroup G) [IsMulCommutative A]
  (L : ProperIntegerLength G)

abbrev Index (R : ℕ) := ↥(generators A L R)

def letter (R : ℕ) (i : Index A L R) : A :=
  ⟨i.val,((mem_generators A L R i.val).mp i.property).1⟩

/-- The image in the ambient group of an integer coordinate box on the
horizontal generators. The map need not be injective. -/
def ambient (R r : ℕ) : Finset G :=
  (box (letter A L R) r).map ⟨Subtype.val,Subtype.val_injective⟩

theorem mem_ambient {R r : ℕ} {g : G} :
    g ∈ ambient A L R r ↔ ∃ a : A, a ∈ box (letter A L R) r ∧ (a : G) = g :=
  Finset.mem_map

theorem ambient_one (R r : ℕ) : 1 ∈ ambient A L R r :=
  (mem_ambient A L).mpr ⟨1,box_one _ _,rfl⟩

theorem ambient_inv {R r : ℕ} {g : G} (hg : g ∈ ambient A L R r) :
    g⁻¹ ∈ ambient A L R r := by
  obtain ⟨a,ha,rfl⟩ := (mem_ambient A L).mp hg
  exact (mem_ambient A L).mpr ⟨a⁻¹,box_inv _ ha,rfl⟩

theorem ambient_mul {R r s : ℕ} {g h : G} (hg : g ∈ ambient A L R r)
    (hh : h ∈ ambient A L R s) : g*h ∈ ambient A L R (r+s) := by
  obtain ⟨a,ha,rfl⟩ := (mem_ambient A L).mp hg
  obtain ⟨b,hb,rfl⟩ := (mem_ambient A L).mp hh
  exact (mem_ambient A L).mpr ⟨a*b,box_mul _ ha hb,rfl⟩

theorem ambient_mono {R r s : ℕ} (hrs : r ≤ s) :
    ambient A L R r ⊆ ambient A L R s := by
  intro g hg
  obtain ⟨a,ha,hg⟩ := (mem_ambient A L).mp hg
  exact (mem_ambient A L).mpr ⟨a,box_mono _ hrs ha,hg⟩

theorem ambient_mem_subgroup {R r : ℕ} {g : G} (hg : g ∈ ambient A L R r) : g ∈ A := by
  obtain ⟨a,_,rfl⟩ := (mem_ambient A L).mp hg
  exact a.property

theorem ambient_card (R r : ℕ) : (ambient A L R r).card ≤ (2*r+1) ^ (generators A L R).card := by
  rw [ambient, Finset.card_map]
  simpa only [Index,Fintype.card_coe] using box_card (letter A L R) r

theorem word_into_ambient {R r : ℕ} {g : G} (hg : IsWord (generators A L R) r g) :
    g ∈ ambient A L R r := by
  obtain ⟨w,hw,hA,rfl⟩ := hg
  apply ambient_mono A L hw
  clear hw
  induction w with
  | nil => exact ambient_one A L R 0
  | cons a w ih =>
    let i : Index A L R := ⟨a,hA a List.mem_cons_self⟩
    have ha : a ∈ ambient A L R 1 :=
      (mem_ambient A L).mpr ⟨letter A L R i,box_single _ i,rfl⟩
    simpa only [List.prod_cons,List.length_cons, Nat.add_comm 1 w.length] using
      ambient_mul A L ha (ih fun b hb => hA b (List.mem_cons_of_mem a hb))

theorem ambient_generators_mono {R T r : ℕ} (hRT : R ≤ T) {g : G}
    (hg : g ∈ ambient A L R r) : g ∈ ambient A L T r := by
  let e : Index A L R ↪ Index A L T :=
    ⟨fun i => ⟨i.val,generators_mono A L hRT i.property⟩,
      fun _ _ h => Subtype.ext (congrArg (fun j : Index A L T => j.val) h)⟩
  obtain ⟨a,ha,rfl⟩ := (mem_ambient A L).mp hg
  exact (mem_ambient A L).mpr ⟨a,box_map e (MonoidHom.id A) (fun i => Subtype.ext rfl) ha,rfl⟩

theorem ambient_conj [A.Normal] {R T r : ℕ} (s : G)
    (hRT : R + 2 * L.len s ≤ T) {g : G} (hg : g ∈ ambient A L R r) :
    s*g*s⁻¹ ∈ ambient A L T r := by
  let e : Index A L R ↪ Index A L T :=
    ⟨fun i => ⟨s*i.val*s⁻¹,generators_mono A L hRT (generators_conj A L R s i.property)⟩,
      fun _ _ h => Subtype.ext ((MulAut.conj s).injective (congrArg Subtype.val h))⟩
  let f : A →* A := (MulAut.conjNormal s).toMonoidHom
  obtain ⟨a,ha,rfl⟩ := (mem_ambient A L).mp hg
  have hfe (i : Index A L R) : letter A L T (e i) = f (letter A L R i) := by
    apply Subtype.ext
    exact (MulAut.conjNormal_apply (H := A) s (letter A L R i)).symm
  exact (mem_ambient A L).mpr ⟨f a,box_map e f hfe ha,MulAut.conjNormal_apply (H := A) s a⟩

private def code (u : ℕ) (z : ℤ) : ℤ :=
  (z + 4*(u : ℤ)) / (2*(u : ℤ)+1)

private theorem code_bounds (u : ℕ) {z : ℤ} (h₁ : -(4*u : ℕ) ≤ z)
    (h₂ : z ≤ (4*u : ℕ)) : 0 ≤ code u z ∧ code u z < 4 := by
  have h₀ : 0 < 2*(u : ℤ)+1 := by omega
  refine ⟨Int.ediv_nonneg (by omega) h₀.le,(Int.ediv_lt_iff_lt_mul h₀).2 (by omega)⟩

private theorem code_eq_diff (u : ℕ) {z w : ℤ} (h : code u z = code u w) :
    -((2*u : ℕ) : ℤ) ≤ z-w ∧ z-w ≤ ((2*u : ℕ) : ℤ) := by
  let a := z + 4*(u : ℤ)
  let b := w + 4*(u : ℤ)
  let m := 2*(u : ℤ)+1
  have hm : 0 < m := by dsimp [m]; omega
  change a / m = b / m at h
  have ha := Int.emod_add_mul_ediv a m
  have hb := Int.emod_add_mul_ediv b m
  rw [h] at ha
  have hab : a - b = a % m - b % m := by omega
  have ha0 := Int.emod_nonneg a hm.ne.symm
  have hb0 := Int.emod_nonneg b hm.ne.symm
  have ha1 := Int.emod_lt_of_pos a hm
  have hb1 := Int.emod_lt_of_pos b hm
  dsimp only [m,a,b] at hab ha0 hb0 ha1 hb1
  omega

variable {X : Type*} [MulAction G X]

/-- Separated points in a fourfold horizontal box inject into independently
chosen integer bins. The proof works on every action, including nonfree ones. -/
theorem card_of_separated (R u : ℕ) (x : X) (D : Finset X)
    (hD : ∀ y ∈ D, moveRel (ambient A L R (4*u) : Set G) x y)
    (hSep : ∀ y ∈ D, ∀ z ∈ D, moveRel (ambient A L R (2*u) : Set G) y z → y = z) :
    D.card ≤ 4 ^ (generators A L R).card := by
  classical
  have hlift (y : D) : ∃ v : Index A L R → ℤ,
      (∀ i, -((4*u : ℕ) : ℤ) ≤ v i ∧ v i ≤ ((4*u : ℕ) : ℤ)) ∧
      ((eval (letter A L R) v : A) : G) • x = y.val := by
    obtain ⟨g,hg,he⟩ := hD y.val y.property
    obtain ⟨a,ha,rfl⟩ := (mem_ambient A L).mp hg
    obtain ⟨v,hv,rfl⟩ := mem_box.mp ha
    exact ⟨v,hv,he⟩
  choose v hv hEq using hlift
  let bin (y : D) (i : Index A L R) : Fin 4 :=
    ⟨(code u (v y i)).toNat, by
      have hc := code_bounds u (hv y i).1 (hv y i).2
      omega⟩
  have hinj : Function.Injective bin := by
    intro y z h
    have hd (i : Index A L R) :
        -((2*u : ℕ) : ℤ) ≤ v z i - v y i ∧ v z i - v y i ≤ ((2*u : ℕ) : ℤ) := by
      have hnat : (code u (v y i)).toNat = (code u (v z i)).toNat :=
        congrArg Fin.val (congrFun h i)
      have h₁ := (code_bounds u (hv y i).1 (hv y i).2).1
      have h₂ := (code_bounds u (hv z i).1 (hv z i).2).1
      have heq : code u (v z i) = code u (v y i) := by omega
      exact code_eq_diff u heq
    apply Subtype.ext
    apply hSep y.val y.property z.val z.property
    let a := eval (letter A L R) (v z - v y)
    have ha : a ∈ box (letter A L R) (2*u) := mem_box.mpr ⟨_,hd,rfl⟩
    refine ⟨a,(mem_ambient A L).mpr ⟨a,ha,rfl⟩,?_⟩
    rw [←hEq y,←mul_smul,←hEq z]
    have he : a * eval (letter A L R) (v y) = eval (letter A L R) (v z) := by
      unfold a
      rw [sub_eq_add_neg, eval_add, eval_neg, inv_mul_cancel_right]
    exact congrArg (fun t : A => (t : G) • x) he
  have hcard := Fintype.card_le_of_injective bin hinj
  simpa only [Index,Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] using hcard

end MetabelianHyperfinite.PaletteBox
end
end

/- Source module SolvableProof.Centers -/
section
noncomputable section
namespace SolvableHyperfinite

open MetabelianHyperfinite LocalHirschHyperfinite.FiniteNeighborColoring

variable {G X Y : Type*} [Group G] [MulAction G X] {f : X → Y}
  {p : ℕ} (B : Finset G) (q : X → Fin p)

/-- Simultaneously keep all ties when selecting centers of a given priority. -/
private def keep : ℕ → X → Prop
  | 0 => fun _ => False
  | n+1 => fun x => keep n x ∨ ((q x).val = n ∧ ¬ ∃ g : B, keep n (g.val • x))

theorem select_centers (h₁ : 1 ∈ B) (hi : ∀ g ∈ B, g⁻¹ ∈ B) (hq : Reads G f q) :
    ∃ v : X → B, Reads G f v ∧
      ∀ x y, moveRel (B : Set G) ((v x).val • x) ((v y).val • y) →
        q ((v x).val • x) = q ((v y).val • y) := by
  classical
  have hread (n : ℕ) : Reads G f (keep B q n) := by
    induction n with
    | zero => exact reads_const _ _ _
    | succ n ih =>
      have hx := reads_ex (u := fun x (g : B) => keep B q n (g.val • x))
        (fun g => ih.move g.val)
      exact ih.prop ((hq.comp (fun z => z.val = n)).prop (hx.comp Not) And) Or
  have cover (n : ℕ) (x : X) (h : (q x).val < n) : ∃ g : B, keep B q n (g.val • x) := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases hx : ∃ g : B, keep B q n (g.val • x)
      · obtain ⟨g,hg⟩ := hx
        exact ⟨g,Or.inl hg⟩
      · have he : (q x).val = n := by
          by_contra hn
          exact hx (ih (by omega))
        refine ⟨⟨1,h₁⟩,Or.inr ?_⟩
        simp only [one_smul]
        exact ⟨he,hx⟩
  have sep (n : ℕ) (x y : X) (hx : keep B q n x) (hy : keep B q n y)
      (hxy : moveRel (B : Set G) x y) : q x = q y := by
    induction n with
    | zero => exact False.elim hx
    | succ n ih =>
      obtain ⟨g,hg,he⟩ := hxy
      rcases hx with hx | ⟨hx,hn⟩ <;> rcases hy with hy | ⟨hy,hm⟩
      · exact ih hx hy
      · exact (hm ⟨⟨g⁻¹,hi g hg⟩,by simpa [← he] using hx⟩).elim
      · exact (hn ⟨⟨g,hg⟩,by simpa [he] using hy⟩).elim
      · exact Fin.ext (hx.trans hy.symm)
  obtain ⟨v,hv,hk⟩ := reads_choose (p := fun x (g : B) => keep B q p (g.val • x))
    (fun g => (hread p).move g.val) (fun x => cover p x (q x).isLt)
  exact ⟨v,hv,fun x y => sep p _ _ (hk x) (hk y)⟩

theorem reads_greedy_colors (B : Finset G) (hi : ∀ g ∈ B, g⁻¹ ∈ B)
    {u : X → Y} {Z : Type*} [Finite Z] {w : X → Z} (hw : Reads G u w) :
    ∃ q : X → Fin (B.card+1), Reads G u q ∧
      ∀ x : X, ∀ g ∈ B, q x = q (g • x) → w x = w (g • x) := by
  classical
  let s := (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm
  let e := fun (i : Fin B.card) (x : X) => (s i).val • x
  have sym : Symmetric e := by
    intro i x _
    obtain ⟨j,hj⟩ := s.surjective ⟨(s i).val⁻¹,hi _ (s i).property⟩
    exact ⟨j,by simp [e,hj]⟩
  letI := Fintype.ofFinite Z
  let k := Fintype.equivFin Z
  let seed := fun x => (k (w x)).val
  refine ⟨greedyColor e seed,reads_greedy (fun i => (s i).val)
    (hw.comp (fun z => (k z).val)) (fun x => (k (w x)).isLt),?_⟩
  intro x g hg he
  obtain ⟨i,hi'⟩ := s.surjective ⟨g,hg⟩
  have he' : e i x = g • x := by simp [e,hi']
  rw [← he'] at he ⊢
  exact k.injective (Fin.ext (by_contra fun hn => greedy_preserves e sym seed i x hn he))

/-- Pass from packing points to packing values, even when the centers are not unique. -/
theorem image_card_of_sep {Z : Type*} [DecidableEq Z] (u : X → Z) (U : Finset X) (n : ℕ)
    (h : ∀ D : Finset X, D ⊆ U → Set.InjOn u D → D.card ≤ n) : (U.image u).card ≤ n := by
  classical
  let T := U.image u
  have hs (z : T) : ∃ x, x ∈ U ∧ u x = z.val := Finset.mem_image.mp z.property
  choose v hv hu using hs
  let D := Finset.univ.image v
  have hi : Function.Injective v := by
    intro a b he
    exact Subtype.ext ((hu a).symm.trans ((congrArg u he).trans (hu b)))
  have hd : D.card = T.card := by
    simp only [D,Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_coe]
  change T.card ≤ n
  rw [← hd]
  apply h
  · intro x hx
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hx
    exact hv z
  · intro x hx y hy he
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hy
    exact congrArg v (Subtype.ext ((hu a).symm.trans (he.trans (hu b))))

end SolvableHyperfinite
end
end

/- Source module MetabelianProof.CutPacking -/
section
namespace MetabelianHyperfinite.Cut

open Set PaletteWord PaletteBox LocalHirschHyperfinite

variable {H X : Type*} [CommGroup H] [MulAction H X] {B : Finset H}

private theorem word_pow (h : ∀ ⦃g⦄, g ∈ B → g⁻¹ ∈ B) {g : H} (hg : g ∈ B)
    (n : ℤ) : IsWord B n.natAbs (g ^ n) := by
  have hNat (m : ℕ) : IsWord B m (g ^ m) := by
    induction m with
    | zero => simpa using word_one B 0
    | succ m ih => rw [pow_succ]; exact word_mul ih (isWord_single hg)
  cases n with
  | ofNat n => simpa using hNat n
  | negSucc n =>
    have hh := word_inv h (hNat (n + 1))
    simpa only [Int.natAbs_negSucc, zpow_negSucc] using hh

theorem word_eval (h : ∀ ⦃g⦄, g ∈ B → g⁻¹ ∈ B) (v : B → ℤ) (q : ℕ)
    (hv : ∀ i, (v i).natAbs ≤ q) :
    IsWord B (B.card * q) (eval (fun i : B => (i : H)) v) := by
  classical
  have hProd (K : Finset B) : IsWord B (K.card * q) (∏ i ∈ K, (i : H) ^ (v i)) := by
    induction K using Finset.induction_on with
    | empty => simpa using word_one B 0
    | @insert i K hi ih =>
      rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      exact word_mul (word_mono (fun _ h => h) (hv i) (word_pow h i.property (v i))) ih
  simpa only [eval, Finset.card_univ, Fintype.card_coe] using hProd Finset.univ

theorem word_has_coefficients {r : ℕ} {g : H} (hg : IsWord B r g) :
    ∃ v : B → ℤ, (∀ i, (v i).natAbs ≤ r) ∧ eval (fun i : B => (i : H)) v = g := by
  classical
  obtain ⟨w, hw, hLetters, rfl⟩ := hg
  suffices h : ∃ v : B → ℤ, (∀ i, (v i).natAbs ≤ w.length) ∧
      eval (fun i : B => (i : H)) v = w.prod by
    obtain ⟨v, hv, he⟩ := h
    exact ⟨v, fun i => (hv i).trans hw, he⟩
  clear hw
  induction w with
  | nil => exact ⟨0, by simp, by simp [eval_zero]⟩
  | cons b w ih =>
    obtain ⟨v, hv, he⟩ := ih (fun g hg => hLetters g (List.mem_cons_of_mem _ hg))
    let i : B := ⟨b, hLetters b List.mem_cons_self⟩
    refine ⟨Pi.single i 1 + v, ?_, ?_⟩
    · intro j
      rw [Pi.add_apply, List.length_cons]
      have h1 : (Pi.single (M := fun _ : B => ℤ) i (1 : ℤ) j).natAbs ≤ 1 := by
        by_cases h : j = i
        · subst j; simp
        · simp [Pi.single_eq_of_ne h]
      have hj := hv j
      exact (Int.natAbs_add_le _ _).trans (by omega)
    · rw [eval_add, eval_single, he, List.prod_cons]

/-- A word-metric net has uniformly bounded degree at six times its
separation radius. The bound is independent of the radius and stabilizers. -/
theorem word_packing (hInv : ∀ ⦃g⦄, g ∈ B → g⁻¹ ∈ B) (N : ℕ)
    (x : X) (Z : Finset X)
    (hZ : ∀ y ∈ Z, ∃ g, IsWord B (6 * N) g ∧ g • x = y)
    (hSep : ∀ y ∈ Z, ∀ z ∈ Z, (∃ g, IsWord B N g ∧ g • y = z) → y = z) :
    Z.card ≤ (12 * max 1 B.card + 1) ^ B.card := by
  classical
  let m := max 1 B.card
  let q := N / m
  have hm : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hmq : q * m ≤ N := Nat.div_mul_le_self _ _
  have hN : N < (q + 1) * m :=
    (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self _)
  have hBudget : B.card * q ≤ N := by
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_left q (le_max_right 1 B.card)).trans hmq
  have hRep (y : Z) : ∃ v : B → ℤ, (∀ i, (v i).natAbs ≤ 6 * N) ∧
      eval (fun i : B => (i : H)) v • x = y.val := by
    obtain ⟨g, hg, hgy⟩ := hZ y y.property
    obtain ⟨v, hv, he⟩ := word_has_coefficients hg
    exact ⟨v, hv, he ▸ hgy⟩
  choose v hv hEq using hRep
  let raw (y : Z) (i : B) := (v y i + (6 * N : ℕ)) / ((q + 1 : ℕ) : ℤ)
  have hraw (y : Z) (i : B) : 0 ≤ raw y i ∧ raw y i ≤ (12 * m : ℕ) := by
    have hpos : (0 : ℤ) < ((q + 1 : ℕ) : ℤ) := by positivity
    have hbox : -((6 * N : ℕ) : ℤ) ≤ v y i ∧ v y i ≤ (6 * N : ℕ) := by
      apply abs_le.mp
      rw [← Int.natCast_natAbs]
      exact_mod_cast hv y i
    have hmain : (12 * N : ℕ) < (q + 1) * (12 * m) := by
      have ht := Nat.mul_lt_mul_of_pos_left hN (by decide : 0 < 12)
      simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using ht
    constructor
    · exact Int.ediv_nonneg (by omega) hpos.le
    · have hcmp : v y i + (6 * N : ℕ) < ((12 * m : ℕ) : ℤ) * ((q + 1 : ℕ) : ℤ) := by
        have hlo : v y i + (6 * N : ℕ) ≤ ((12 * N : ℕ) : ℤ) := by omega
        have hup : ((12 * N : ℕ) : ℤ) < ((12 * m : ℕ) : ℤ) * ((q + 1 : ℕ) : ℤ) := by
          exact_mod_cast (Nat.mul_comm (q+1) (12*m) ▸ hmain)
        exact hlo.trans_lt hup
      exact le_of_lt ((Int.ediv_lt_iff_lt_mul hpos).mpr hcmp)
  let bin (y : Z) (i : B) : Fin (12 * m + 1) := ⟨(raw y i).toNat, by
    have h : ((raw y i).toNat : ℤ) ≤ ((12 * m : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg (hraw y i).1]
      exact (hraw y i).2
    exact Nat.lt_succ_of_le (by exact_mod_cast h)⟩
  have hinj : Function.Injective bin := by
    intro y z hEqBin
    have hdiff (i : B) : (v z i - v y i).natAbs ≤ q := by
      have hNat := congrArg Fin.val (congrFun hEqBin i)
      change (raw y i).toNat = (raw z i).toNat at hNat
      have hcode : raw y i = raw z i := by
        have hy := (hraw y i).1
        have hz := (hraw z i).1
        omega
      have hpos : (0 : ℤ) < ((q+1 : ℕ) : ℤ) := by positivity
      have heY := Int.emod_add_mul_ediv (v y i + (6 * N : ℕ)) ((q + 1 : ℕ) : ℤ)
      have heZ := Int.emod_add_mul_ediv (v z i + (6 * N : ℕ)) ((q + 1 : ℕ) : ℤ)
      change _ + ((q + 1 : ℕ) : ℤ) * raw y i = _ at heY
      change _ + ((q + 1 : ℕ) : ℤ) * raw z i = _ at heZ
      rw [hcode] at heY
      have hY0 := Int.emod_nonneg (v y i + (6 * N : ℕ)) hpos.ne'
      have hY1 := Int.emod_lt_of_pos (v y i + (6 * N : ℕ)) hpos
      have hZ0 := Int.emod_nonneg (v z i + (6 * N : ℕ)) hpos.ne'
      have hZ1 := Int.emod_lt_of_pos (v z i + (6 * N : ℕ)) hpos
      omega
    let g := eval (fun i : B => (i : H)) (v z - v y)
    have hg : IsWord B N g :=
      word_mono (fun _ h => h) hBudget (word_eval hInv (v z - v y) q hdiff)
    apply Subtype.ext
    apply hSep y y.property z z.property
    refine ⟨g, hg, ?_⟩
    rw [← hEq y, ← mul_smul, ← hEq z]
    have he : g * eval (fun i : B => (i : H)) (v y) = eval (fun i : B => (i : H)) (v z) := by
      dsimp only [g]
      rw [sub_eq_add_neg, eval_add, eval_neg, inv_mul_cancel_right]
    rw [he]
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_injective bin hinj

end MetabelianHyperfinite.Cut
end

/- Source module SolvableProof.LocalNet -/
section
set_option maxHeartbeats 800000
noncomputable section
namespace SolvableHyperfinite

open MetabelianHyperfinite LocalHirschHyperfinite

variable {G X Y Z : Type*} [Group G] [MulAction G X] {f : X → Y}

theorem Reads.of_subgroup {D : Subgroup G} {q : X → Z} (h : Reads D f q) :
    Reads G f q := by
  classical
  obtain ⟨V,hV⟩ := h
  exact ⟨V.image D.subtype,fun x y h => hV x y
    (fun g hg => h _ (Finset.mem_image_of_mem _ hg))⟩

/-- The image is recognizable from the translated decisions, without testing
equality of points. Distinct selected points may have identical names. -/
theorem local_net [Finite Z] (B : Finset G) (h₁ : 1 ∈ B) (hi : ∀ g ∈ B, g⁻¹ ∈ B)
    {q : X → Z} (hq : Reads G f q) :
    ∃ P : X → Prop, Reads G f P ∧ (∀ x, ∃ g ∈ B, P (g • x)) ∧
      ∀ x y, P x → P y → moveRel (B : Set G) x y → q x = q y := by
  classical
  letI := Fintype.ofFinite Z
  let e := Fintype.equivFin Z
  obtain ⟨v,hv,hc⟩ := select_centers B _ h₁ hi (hq.comp e)
  let P (x : X) := ∃ g : B, v (g.val⁻¹ • x) = g
  have hp (x : X) (h : P x) : ∃ y, (v y).val • y = x := by
    obtain ⟨g,hg⟩ := h
    exact ⟨g.val⁻¹ • x,by rw [hg,smul_inv_smul]⟩
  refine ⟨P,reads_ex (u := fun x (g : B) => v (g.val⁻¹ • x) = g)
    (fun g => (hv.move _).comp (· = g)),?_,?_⟩
  · intro x
    exact ⟨(v x).val,(v x).property,v x,by rw [inv_smul_smul]⟩
  · intro x y hx hy h
    obtain ⟨u,rfl⟩ := hp x hx
    obtain ⟨w,rfl⟩ := hp y hy
    exact e.injective (hc _ _ h)

private theorem pick_spec (U : Finset ℕ) : ∃ k, k ≤ U.card ∧ k ∉ U := by
  by_contra! he
  have h : Finset.range (U.card+1) ⊆ U :=
    fun k hk => he k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have h' := Finset.card_le_card h
  rw [Finset.card_range] at h'
  omega

section
open scoped Classical

variable (B : Finset G) (P : X → Prop) (k : X → ℕ)

private def used (n : ℕ) (v : X → ℕ) (x : X) :=
  (B.filter (fun g => P (g • x) ∧ k (g • x) < n)).image (fun g => v (g • x))

private def gc : ℕ → X → ℕ
  | 0 => fun _ => 0
  | n+1 => fun x => if k x = n then
    (pick_spec (used B P k n (gc n) x)).choose else gc n x

private theorem gc_stable (x : X) {n : ℕ} (h : k x < n) :
    gc B P k n x = gc B P k (k x+1) x := by
  refine Nat.le_induction rfl (fun n hn ih => ?_) n h
  rw [gc]
  exact (if_neg (by omega : k x ≠ n)).trans ih

private theorem gc_reads (hp : Reads G f P) (hk : Reads G f k) (n : ℕ) :
    Reads G f (gc B P k n) := by
  induction n with
  | zero => exact reads_const G _ 0
  | succ n ih =>
    have h := reads_pi (u := fun x (g : B) =>
      (P (g.val • x),k (g.val • x),gc B P k n (g.val • x)))
      (fun g => ((hp.pair (hk.pair ih)).move g.val))
    refine reads_lift ((hk.pair ih).pair h) ?_
    intro x y he
    obtain ⟨ha,hb⟩ := Prod.mk.inj he
    obtain ⟨hx,hg⟩ := Prod.mk.inj ha
    have aux (g : G) (h : g ∈ B) := Prod.mk.inj (congrFun hb ⟨g,h⟩)
    have hu : used B P k n (gc B P k n) x = used B P k n (gc B P k n) y := by
      unfold used
      have eq : B.filter (fun g => P (g • x) ∧ k (g • x) < n) =
          B.filter (fun g => P (g • y) ∧ k (g • y) < n) := by
        apply Finset.filter_congr
        intro g h
        obtain ⟨h₁,h₂⟩ := aux g h
        exact and_congr (iff_of_eq h₁) (by simpa only [(show k (g • x) = k (g • y) from (Prod.mk.inj h₂).1)])
      rw [eq]
      apply Finset.image_congr
      intro g h
      exact (Prod.mk.inj (aux g (Finset.mem_filter.mp h).1).2).2
    simp only [gc,hx,hu,hg]

/-- Greedy coloring of an induced graph with a bound in terms of the number
of different colors already assigned at neighbors of a vertex. -/
theorem local_greedy (hi : ∀ g ∈ B, g⁻¹ ∈ B) (hp : Reads G f P)
    [Finite Z] {q : X → Z} (hq : Reads G f q) :
    ∃ v : X → ℕ, Reads G f v ∧
      (∀ x y, P x → P y → moveRel (B : Set G) x y → v x = v y → q x = q y) ∧
      ∀ x, v x ≤ (((B.image (fun g => g • x)).filter P).image v).card := by
  letI := Fintype.ofFinite Z
  let e := Fintype.equivFin Z
  let k (x : X) := (e (q x)).val
  let v (x : X) := gc B P k (k x+1) x
  have hs (x : X) : v x ≤ (used B P k (k x) v x).card ∧ v x ∉ used B P k (k x) v x := by
    have he : v x = (pick_spec (used B P k (k x) v x)).choose := by
      have hu : used B P k (k x) (gc B P k (k x)) x = used B P k (k x) v x := by
        unfold used
        apply Finset.image_congr
        intro g hg
        exact gc_stable B P k _ (Finset.mem_filter.mp hg).2.2
      change gc B P k (k x+1) x = _
      simp only [gc,ite_true,hu]
    exact he.symm ▸ (pick_spec _).choose_spec
  have low (x y : X) (hy : P y) (h : moveRel (B : Set G) x y) (hl : k y < k x) :
      v x ≠ v y := by
    obtain ⟨g,hg,rfl⟩ := h
    intro heq
    exact (hs x).2 (heq.symm ▸ Finset.mem_image_of_mem
      (fun g : G => v (g • x)) (Finset.mem_filter.mpr ⟨hg,hy,hl⟩))
  refine ⟨v,?_,?_,?_⟩
  · have ht := gc_reads B P k hp (hq.comp (fun z => (e z).val)) (Fintype.card Z)
    exact reads_lift ht (fun x y h => (gc_stable B P k x (e (q x)).isLt).symm.trans
      (h.trans (gc_stable B P k y (e (q y)).isLt)))
  · intro x y hx hy hm he
    apply e.injective
    apply Fin.ext
    change k x = k y
    by_contra hn
    rcases lt_or_gt_of_ne hn with h|h
    · obtain ⟨g,hg,rfl⟩ := hm
      exact low (g • x) x hx ⟨g⁻¹,hi _ hg,inv_smul_smul g x⟩ h he.symm
    · exact low _ _ hy hm h he
  · intro x
    apply (hs x).1.trans
    apply Finset.card_le_card
    intro a ha
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hg,hp',_⟩ := Finset.mem_filter.mp hg
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem (fun g : G => g • x) hg,hp'⟩)

end
end SolvableHyperfinite
end
end

/- Source module SolvableProof.Periods -/
section
set_option maxHeartbeats 800000
noncomputable section

namespace SolvableHyperfinite
open Filter
open scoped Classical Pointwise

variable {G X Y Z : Type*} [Group G] [MulAction G X]

def Agree (f : X → Y) (W : Finset G) (x y : X) : Prop :=
  ∀ g ∈ W, f (g • x) = f (g • y)

def pattern (f : X → Y) (W : Finset G) (x : X) : W → Y := fun g => f (g.val • x)

variable {f : X → Y} {W V : Finset G} {x y z : X}

theorem pattern_eq : pattern f W x = pattern f W y ↔ Agree f W x y :=
  ⟨fun h a ha => congrFun h ⟨a,ha⟩,fun h => funext fun a => h _ a.property⟩

theorem reads_pattern (f : X → Y) (W : Finset G) : Reads G f (pattern f W) :=
  ⟨W,fun _ _ => pattern_eq.mpr⟩

theorem Agree.refl (f : X → Y) (W : Finset G) (x : X) : Agree f W x x := fun _ _ => rfl

theorem Agree.symm (h : Agree f W x y) : Agree f W y x := fun a ha => (h a ha).symm

theorem Agree.trans (h : Agree f W x y) (h' : Agree f W y z) : Agree f W x z :=
  fun a ha => (h a ha).trans (h' a ha)

theorem Agree.mono (h : Agree f V x y) (hv : W ⊆ V) : Agree f W x y := fun a ha => h a (hv ha)

theorem Agree.eq (h : Agree f V x y) (h1 : 1 ∈ V) : f x = f y := by simpa using h 1 h1

theorem Reads.controls {q : X → Z} (h : Reads G f q) :
    ∀ᶠ V : Finset G in atTop, ∀ x y, Agree f V x y → q x = q y := by
  obtain ⟨W,hW⟩ := h
  filter_upwards [eventually_ge_atTop W] with V hV x y he
  exact hW x y (he.mono hV)

theorem agree_move (f : X → Y) (W : Finset G) (g : G) :
    ∀ᶠ V : Finset G in atTop, ∀ x y, Agree f V x y → Agree f W (g • x) (g • y) := by
  filter_upwards [eventually_ge_atTop (W.image (· * g))] with V hV x y h a ha
  simpa only [mul_smul] using h _ (hV (Finset.mem_image_of_mem _ ha))

theorem agree_moves (f : X → Y) (W T : Finset G) :
    ∀ᶠ V : Finset G in atTop, ∀ g ∈ T, ∀ x y, Agree f V x y → Agree f W (g • x) (g • y) :=
  (eventually_all_finset _).mpr (fun g _ => agree_move f W g)

theorem reads_agree (f : X → Y) (W : Finset G) (a b : G) :
    Reads G f (fun x => Agree f W (a • x) (b • x)) := by
  have h := (reads_pattern f W)
  simpa only [pattern_eq] using
    ((h.move a).pair (h.move b)).comp (fun z => z.1 = z.2)

variable {H : Type*} [Group H] (j : H →* G)

def periods (f : X → Y) (T : Finset H) (U : Finset G) (x : X) : Finset H :=
  T.filter (fun d => Agree f U (j d • x) x)

theorem mem_periods {T : Finset H} {d : H} :
    d ∈ periods j f T W x ↔ d ∈ T ∧ Agree f W (j d • x) x :=
  Finset.mem_filter

theorem reads_periods (f : X → Y) (T : Finset H) (W : Finset G) :
    Reads G f (periods j f T W) := by
  have h := reads_pi (u := fun x (d : T) => Agree f W (j d.val • x) x) (fun d => by
    simpa only [one_smul] using reads_agree f W (j d.val) 1)
  refine reads_lift h ?_
  intro x y e
  ext d
  simp only [mem_periods]
  exact and_congr_right (fun hd => iff_of_eq (congrFun e ⟨d,hd⟩))

/-- A fixed element of the generated subgroup can be tested by finite observations. -/
theorem controls_generated (f : X → Y) (W : Finset G) (T : Finset H)
    {d : H} (hd : d ∈ Subgroup.closure (T : Set H)) :
    ∀ᶠ V : Finset G in atTop, ∀ x, (∀ t ∈ T, Agree f V (j t • x) x) →
      Agree f W (j d • x) x := by
  induction hd using Subgroup.closure_induction generalizing W with
  | mem d hd =>
    filter_upwards [eventually_ge_atTop W] with V hV x h
    exact (h d hd).mono hV
  | one => exact Eventually.of_forall (fun V x _ => by rw [map_one,one_smul]; exact .refl _ _ _)
  | mul a b ha hb ia ib =>
    obtain ⟨U,hU⟩ := (agree_move f W (j a)).exists
    filter_upwards [ia W,ib U] with V hV hV' x ht
    rw [map_mul,mul_smul]
    exact (hU _ _ (hV' x ht)).trans (hV x ht)
  | inv a ha ia =>
    obtain ⟨U,hU⟩ := (agree_move f W (j a)⁻¹).exists
    filter_upwards [ia U] with V hV x ht
    rw [map_inv]
    simpa only [inv_smul_smul] using (hU _ _ (hV x ht)).symm

theorem controls_sublist (f : X → Y) (W : Finset G) (T L : Finset H) :
    ∀ᶠ V : Finset G in atTop, ∀ d ∈ L, ∀ x,
      d ∈ Subgroup.closure (periods j f T V x : Set H) → Agree f W (j d • x) x := by
  have h : ∀ᶠ V : Finset G in atTop, ∀ d ∈ L, ∀ S ∈ T.powerset,
      d ∈ Subgroup.closure (S : Set H) → ∀ x,
      (∀ t ∈ S, Agree f V (j t • x) x) → Agree f W (j d • x) x := by
    apply (eventually_all_finset L).mpr
    intro d _
    apply (eventually_all_finset _).mpr
    intro S _
    by_cases hd : d ∈ Subgroup.closure (S : Set H)
    · exact (controls_generated j f W S hd).mono (fun V h _ => h)
    · exact Eventually.of_forall fun _ he => (hd he).elim
  filter_upwards [h] with V hv d hd x hx
  exact hv d hd (periods j f T V x) (Finset.mem_powerset.mpr (Finset.filter_subset _ _))
    hx x (fun t ht => ((mem_periods _).mp ht).2)

theorem reads_of_tests {I : Type*} [Finite I] {p : X → I → Prop}
    {r : X → Z} (h : ∀ i, Reads G f (fun x => p x i))
    (hr : ∀ x y, (∀ i, p x i ↔ p y i) → r x = r y) : Reads G f r :=
  reads_lift (reads_pi h) (fun x y e => hr x y (fun i => iff_of_eq (congrFun e i)))


end SolvableHyperfinite
end
end

/- Source module SolvableProof.GridPaths -/
section
set_option maxHeartbeats 1000000
noncomputable section

namespace SolvableHyperfinite.Grid
open MetabelianHyperfinite PaletteWord LocalHirschHyperfinite Set Filter
open scoped Classical Pointwise

/-- A bounded search through the interior vertices of a set. The zero
step returns precisely the targets lying in that set. -/
def Search {X : Type*} (R : X → X → Prop) (A : X → Prop) (U : X → Prop) : ℕ → X → Prop
  | 0 => fun x => A x ∧ U x
  | n+1 => fun x => A x ∧ (U x ∨ ∃ y, R x y ∧ Search R A U n y)

variable {X : Type*} {R : X → X → Prop} {A U : X → Prop} {n m : ℕ} {x y : X}

theorem Search.init (ha : A x) (hu : U x) : Search R A U n x := by
  cases n
  · exact ⟨ha,hu⟩
  · exact ⟨ha,Or.inl hu⟩

theorem Search.inside (h : Search R A U n x) : A x := by cases n <;> exact h.1

theorem Search.more (ha : A x) (hr : R x y) (h : Search R A U n y) :
    Search R A U (n+1) x := ⟨ha,Or.inr ⟨y,hr,h⟩⟩

theorem Search.mono (hm : n ≤ m) (h : Search R A U n x) : Search R A U m x := by
  induction n generalizing m x with
  | zero => exact .init h.1 h.2
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rcases h.2 with hx|⟨z,hz,h⟩
      · exact .init h.1 hx
      · exact .more ‹Search R A U (n+1) x›.1 hz (ih (by omega) h)

section Metric
variable [MeasurableSpace X] (M : BorelNear X)

theorem search_connected (A U : Set X) {n : ℕ} {x : X}
    (h : Search (M.near 1) (· ∈ A) (· ∈ U) n x) :
    ∃ y ∈ U, M.comp 1 A x y := by
  induction n generalizing x with
  | zero => exact ⟨x,h.2,M.comp_refl h.1⟩
  | succ n ih =>
    rcases h.2 with hu|⟨z,hz,hs⟩
    · exact ⟨x,hu,M.comp_refl h.1⟩
    · obtain ⟨y,hy,hzy⟩ := ih hs
      exact ⟨y,hy,M.comp_trans (M.comp_single h.1 hs.inside hz) hzy⟩

/-- A decreasing search distance witnesses a different vertex at each step. -/
theorem search_short {A U : Set X} {x y : X} (h : M.comp 1 A x y) (hy : y ∈ U)
    {V : Finset X} (hv : ∀ z, M.comp 1 A x z → z ∈ V) {m : ℕ} (hm : V.card ≤ m) :
    Search (M.near 1) (· ∈ A) (· ∈ U) m x := by
  let T (n : ℕ) := V.filter (fun z => M.comp 1 A x z ∧ Search (M.near 1) (· ∈ A) (· ∈ U) n z)
  have grow (n : ℕ) (hn : ¬ Search (M.near 1) (· ∈ A) (· ∈ U) (n+1) x) :
      (T n).card < (T (n+1)).card := by
    have sub : T n ⊆ T (n+1) := by
      intro z hz
      obtain ⟨h₁,h₂,h₃⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨h₁,h₂,h₃.mono (by omega)⟩
    refine Finset.card_lt_card ⟨sub,?_⟩
    intro bad
    have hx (z : X) (hz : M.comp 1 A x z) : z ∉ T n := by
      rcases hz with ⟨ha,hz⟩
      induction hz with
      | refl => exact fun hx => hn (Finset.mem_filter.mp (sub hx)).2.2
      | @tail u v h e ih =>
        intro hv'
        have hh := (Finset.mem_filter.mp hv').2.2
        exact ih (bad (Finset.mem_filter.mpr ⟨hv u ⟨ha,h⟩,⟨ha,h⟩,
          Search.more e.1 e.2.2 hh⟩))
    exact hx y h (Finset.mem_filter.mpr ⟨hv y h,h,Search.init (M.comp_end h) hy⟩)
  by_contra bad
  have hlen (k : ℕ) (hk : k ≤ m) : k < (T k).card := by
    induction k with
    | zero =>
      exact Finset.card_pos.mpr ⟨y,Finset.mem_filter.mpr
        ⟨hv y h,h,Search.init (M.comp_end h) hy⟩⟩
    | succ k ih =>
      have h' := grow k (fun he => bad (he.mono hk))
      exact Nat.lt_of_le_of_lt (ih (by omega)) h'
  exact (Nat.not_lt_of_ge ((Finset.card_le_card (Finset.filter_subset _ _)).trans hm))
    (hlen _ le_rfl)

end Metric

variable {D : Type*} [CommGroup D] [Countable D]

/-- A symmetric alphabet for a finitely generated abelian group. -/
structure Alphabet (D : Type*) [CommGroup D] where
  letters : Finset D
  inv : ∀ ⦃g⦄, g ∈ letters → g⁻¹ ∈ letters
  gen : Subgroup.closure (letters : Set D) = ⊤

namespace Alphabet

variable (B : Alphabet D) {P : Subgroup D}

abbrev W (r : ℕ) (d : D) := IsWord B.letters r d
abbrev F (r : ℕ) := ball B.letters r
abbrev count (r : ℕ) := (B.F r).card

theorem mono {r s : ℕ} {g : D} (h : r ≤ s) : B.W r g → B.W s g :=
  word_mono (fun _ hx => hx) h

theorem inverse {r : ℕ} {g : D} (h : B.W r g) : B.W r g⁻¹ := word_inv B.inv h

theorem mem {r : ℕ} {d : D} : d ∈ B.F r ↔ B.W r d := mem_ball _ _ _

abbrev proj (P : Subgroup D) : D →* D ⧸ P := QuotientGroup.mk' P

scoped instance qCountable (P : Subgroup D) : Countable (D ⧸ P) :=
  Function.Surjective.countable (QuotientGroup.mk'_surjective P)

scoped instance qMeasurableSpace (P : Subgroup D) : MeasurableSpace (D ⧸ P) := ⊤

def meter (B : Alphabet D) (P : Subgroup D) : BorelNear (D ⧸ P) := by
  haveI : MeasurableSingletonClass (D ⧸ P) := ⟨fun _ => trivial⟩
  haveI : MeasurableConstSMul D (D ⧸ P) := ⟨fun _ => measurable_of_countable _⟩
  exact wordNear B.letters B.inv

theorem near_iff {u v : D ⧸ P} {r : ℕ} :
    (B.meter P).near r u v ↔ ∃ d, B.W r d ∧ proj P d * u = v := by
  simp only [meter,wordNear_near_iff]
  rfl

theorem radius {v : D ⧸ P} {r : ℕ} :
    v ∈ (B.meter P).ball 1 r ↔ ∃ d, B.W r d ∧ proj P d = v := by
  change (B.meter P).near r 1 v ↔ _
  simp only [near_iff,mul_one]

theorem short {A U : Set (D ⧸ P)} {u v : D ⧸ P} {b k : ℕ}
    (h : (B.meter P).comp 1 A u v) (hu : v ∈ U)
    (hb : ∀ z, (B.meter P).comp 1 A u z → (B.meter P).near b u z)
    (hk : B.count b ≤ k) : Search ((B.meter P).near 1) (· ∈ A) (· ∈ U) k u := by
  refine search_short _ h hu (V := (B.F b).image (fun d => proj P d * u)) ?_
    (Finset.card_image_le.trans hk)
  intro z hz
  obtain ⟨d,hd,he⟩ := B.near_iff.mp (hb z hz)
  exact Finset.mem_image.mpr ⟨d,B.mem.mpr hd,he⟩

end Alphabet

end SolvableHyperfinite.Grid
end
end

/- Source module SolvableProof.GridRoute -/
section
set_option maxHeartbeats 1000000
noncomputable section
namespace SolvableHyperfinite.Grid

open MetabelianHyperfinite PaletteWord Filter LocalHirschHyperfinite Alphabet
open scoped Classical Pointwise IsMulCommutative

variable {X D : Type*} [CommGroup D] [MulAction D X] (B : Alphabet D)

/-- A word of at most n steps in A, retaining the actual group displacement. -/
def Route (A : X → Prop) : ℕ → X → D → Prop
  | 0 => fun x d => A x ∧ d = 1
  | n+1 => fun x d => A x ∧ (d = 1 ∨
      ∃ a : D, B.W 1 a ∧ ∃ b : D, Route A n (a • x) b ∧ b*a = d)

namespace Route

variable {B} {A : X → Prop} {n : ℕ} {x y : X} {d a : D}

theorem start (h : Route B A n x d) : A x := by cases n <;> exact h.1

theorem refl (h : A x) : Route B A n x 1 := by
  cases n
  · exact ⟨h,rfl⟩
  · exact ⟨h,Or.inl rfl⟩

theorem extend (hx : A x) (ha : B.W 1 a) (h : Route B A n (a • x) d) :
    Route B A (n+1) x (d*a) := ⟨hx,Or.inr ⟨a,ha,d,h,rfl⟩⟩

theorem word (h : Route B A n x d) : B.W n d := by
  induction n generalizing x d with
  | zero => rw [h.2]; exact word_one _ _
  | succ n ih =>
    rcases h.2 with e|⟨a,ha,b,hb,rfl⟩
    · rw [e]; exact word_one _ _
    · exact word_mul (ih hb) ha

theorem last (h : Route B A n x d) : A (d • x) := by
  induction n generalizing x d with
  | zero => rw [h.2,one_smul]; exact h.1
  | succ n ih =>
    rcases h.2 with e|⟨a,ha,b,hb,rfl⟩
    · rw [e,one_smul]; exact h.1
    · rw [mul_smul]; exact ih hb

theorem restrict (h : Route B A n x d) {A' : X → Prop}
    (he : ∀ a, B.W n a → A (a • x) → A' (a • y)) : Route B A' n y d := by
  induction n generalizing x y d with
  | zero => exact ⟨by simpa using he 1 (word_one _ _) (by simpa using h.1),h.2⟩
  | succ n ih =>
    refine ⟨by simpa using he 1 (word_one _ _) (by simpa using h.1),?_⟩
    rcases h.2 with e|⟨a,ha,b,hb,rfl⟩
    · exact Or.inl e
    · refine Or.inr ⟨a,ha,b,ih hb ?_,rfl⟩
      intro v hv
      simpa only [mul_smul] using he (v*a) (word_mul hv ha)

variable [Countable D] {P : Subgroup D} {u v : D ⧸ P} {E : Set (D ⧸ P)}

theorem project (h : Route B A n x d)
    (he : ∀ a, B.W n a → A (a • x) → proj P a * u ∈ E) :
    (B.meter P).comp 1 E u (proj P d * u) := by
  let M := B.meter P
  induction n generalizing x d u with
  | zero =>
    rw [h.2,map_one,one_mul]
    exact M.comp_refl (by simpa using he 1 (word_one _ _) (by simpa using h.1))
  | succ n ih =>
    have hu : u ∈ E := by simpa using he 1 (word_one _ _) (by simpa using h.1)
    rcases h.2 with e|⟨a,ha,b,hb,rfl⟩
    · rw [e,map_one,one_mul]; exact M.comp_refl hu
    · have ht : M.comp 1 E (proj P a * u) (proj P b * (proj P a * u)) := by
        apply ih hb
        intro w hw
        simpa only [map_mul,mul_assoc,mul_smul] using he (w*a) (word_mul hw ha)
      rw [map_mul,mul_assoc]
      exact M.comp_trans (M.comp_single hu (M.comp_start ht)
        (B.near_iff.mpr ⟨a,ha,rfl⟩)) ht

theorem lift {U : Set (D ⧸ P)} (h : Search ((B.meter P).near 1) (· ∈ E) (· ∈ U) n u)
    (he : ∀ a, B.W n a → proj P a * u ∈ E → A (a • x)) :
    ∃ d, Route B A n x d ∧ proj P d * u ∈ U := by
  induction n generalizing u x with
  | zero =>
    have hx : A x := by simpa using he 1 (word_one _ _) (by simpa using h.1)
    exact ⟨1,refl hx,by simpa using h.2⟩
  | succ n ih =>
    have hx : A x := by simpa using he 1 (word_one _ _) (by simpa using h.1)
    rcases h.2 with hu|⟨z,hz,hs⟩
    · exact ⟨1,refl hx,by simpa using hu⟩
    · obtain ⟨a,ha,rfl⟩ := B.near_iff.mp hz
      obtain ⟨b,hb,hu⟩ := ih (x := a • x) hs (fun w hw => by
        simpa only [map_mul,mul_assoc,mul_smul] using he (w*a) (word_mul hw ha))
      exact ⟨b*a,extend hx ha hb,by simpa only [map_mul,mul_assoc] using hu⟩

/-- Collapse a path whenever all vertices of its component have bounded
displacements modulo the period subgroup. -/
theorem shorten {b k : ℕ} (h : Route B A n x d)
    (he : ∀ a, B.W n a → A (a • x) → proj P a * u ∈ E)
    (he' : ∀ a, B.W k a → proj P a * u ∈ E → A (a • x))
    (hb : ∀ z, (B.meter P).comp 1 E u z → (B.meter P).near b u z)
    (hk : B.count b ≤ k) :
    ∃ e, Route B A k x e ∧ proj P e = proj P d := by
  have hs := B.short (U := {proj P d * u}) (project h he) (by simp) hb hk
  obtain ⟨e,he,heq⟩ := lift hs he'
  exact ⟨e,he,mul_right_cancel (show proj P e * u = proj P d * u from heq)⟩
end Route

variable {G Y : Type*} [Group G] [MulAction G X] {D' : Subgroup G} [IsMulCommutative D']
  {f : X → Y}

theorem reads_route [Countable G] (B : Alphabet D') {A : X → Prop} (ha : Reads G f A) (n : ℕ) :
    Reads G f (Route B A n) := by
  have h := reads_pi (u := fun x (g : B.F n) => A (g.val.val • x))
    (fun g => ha.move _)
  refine reads_lift h ?_
  intro x y he
  have hxy (a : D') (hw : B.W n a) : A (a • x) = A (a • y) := congrFun he ⟨a,B.mem.mpr hw⟩
  exact funext fun d => propext ⟨fun hx => hx.restrict (fun a hw => (hxy a hw).mp),
    fun hy => hy.restrict (fun a hw => (hxy a hw).mpr)⟩

end SolvableHyperfinite.Grid
end
end

/- Source module SolvableProof.GridWindow -/
section
set_option maxHeartbeats 1000000
noncomputable section
namespace SolvableHyperfinite.Grid

open MetabelianHyperfinite PaletteWord Filter LocalHirschHyperfinite Alphabet
open scoped Classical Pointwise IsMulCommutative

variable {G X Y Z : Type*} [Group G] [Countable G] [MulAction G X]
  {D : Subgroup G} [IsMulCommutative D]

namespace Alphabet

variable (B : Alphabet D)

def small (f : X → Y) (t : ℕ) (V : Finset G) (x : X) := periods D.subtype f (B.F t) V x
def K (f : X → Y) (t : ℕ) (V : Finset G) (x : X) := Subgroup.closure (B.small f t V x : Set D)

theorem small_mem {f : X → Y} {t : ℕ} {V : Finset G} {x : X} {g : D} :
    g ∈ B.small f t V x ↔ B.W t g ∧ Agree f V (g.val • x) x := by
  simp only [small,mem_periods,mem]
  rfl

theorem k_reads (f : X → Y) (t : ℕ) (V : Finset G) : Reads G f (B.K f t V) :=
  (reads_periods D.subtype f (B.F t) V).comp (fun S => Subgroup.closure (S : Set D))

theorem k_mono {f : X → Y} {t t' : ℕ} {V W : Finset G} {x : X}
    (ht : t ≤ t') (h : W ⊆ V) : B.K f t V x ≤ B.K f t' W x := by
  apply Subgroup.closure_mono
  intro g hg
  obtain ⟨hw,ha⟩ := B.small_mem.mp hg
  exact B.small_mem.mpr ⟨B.mono ht hw,ha.mono h⟩

def possibilities (t : ℕ) : Finset (Subgroup D) :=
  (B.F t).powerset.image (fun U : Finset D => Subgroup.closure (U : Set D))

theorem k_mem (f : X → Y) (t : ℕ) (V : Finset G) (x : X) :
    B.K f t V x ∈ B.possibilities t :=
  Finset.mem_image.mpr ⟨_,Finset.mem_powerset.mpr (Finset.filter_subset _ _),rfl⟩

/-- Agreement on every bounded label modulo the high periods, for any given
finite decision procedure. -/
def Flat (P : Subgroup D) (r : ℕ) (x : X) (q : X → Z) : Prop :=
  ∀ a b, B.W r a → B.W r b → proj P a = proj P b → q (a • x) = q (b • x)

theorem flat {f : X → Y} {q : X → Z} (hq : Reads G f q) (t r : ℕ) :
    ∀ᶠ V : Finset G in atTop, ∀ x, B.Flat (B.K f t V x) r x q := by
  obtain ⟨L,hL⟩ := hq.controls.exists
  obtain ⟨W,hW⟩ := (agree_moves f L ((B.F r).image D.subtype)).exists
  filter_upwards [controls_sublist D.subtype f W (B.F t) (B.F (r+r))]
    with V hV x a b ha hb he
  have hg : a*b⁻¹ ∈ B.K f t V x := (QuotientGroup.eq_one_iff _).mp (by
    change proj (B.K f t V x) (a*b⁻¹) = 1
    rw [map_mul,map_inv,he,mul_inv_cancel])
  have ht := hV (a*b⁻¹) (B.mem.mpr (word_mul ha (B.inverse hb))) x hg
  have he' := hW _ (Finset.mem_image_of_mem D.subtype (B.mem.mpr hb)) _ _ ht
  rw [← mul_smul,← map_mul,mul_left_comm,mul_inv_cancel, mul_one] at he'
  exact hL _ _ he'

/-- The trace of a local predicate in a finite window of the quotient. -/
def window (P : Subgroup D) (r : ℕ) (x : X) (A : X → Prop) : Set (D ⧸ P) :=
  {u | ∃ a, B.W r a ∧ proj P a = u ∧ A (a • x)}

variable {B} {P : Subgroup D} {r : ℕ} {x : X} {A : X → Prop} {u : D ⧸ P} {a : D}

theorem window_mem (ha : B.W r a) (he : proj P a = u) (hx : A (a • x)) :
    u ∈ B.window P r x A := ⟨a,ha,he,hx⟩

theorem window_radius (hu : u ∈ B.window P r x A) : u ∈ (B.meter P).ball 1 r := by
  obtain ⟨a,ha,he,_⟩ := hu
  exact B.radius.mpr ⟨a,ha,he⟩

theorem Flat.test {s : ℕ} (h : B.Flat P s x A) (hr : r ≤ s) (ha : B.W s a)
    (he : proj P a = u) (hu : u ∈ B.window P r x A) : A (a • x) := by
  obtain ⟨b,hb,hb',hx⟩ := hu
  exact (h b a (B.mono hr hb) ha (hb'.trans he.symm)).mp hx

theorem window_mono {r' : ℕ} {A' : X → Prop} (hr : r ≤ r') (h : ∀ y, A y → A' y) :
    B.window P r x A ⊆ B.window P r' x A' := by
  rintro u ⟨a,ha,e,hx⟩
  exact ⟨a,B.mono hr ha,e,h _ hx⟩

theorem window_bound {b k n : ℕ} {d : D} (h : Route B A n (a • x) d)
    (ha : B.W k a) (hr : n + k ≤ r)
    (hb : (B.meter P).boundComp (B.window P r x A) 1 b) :
    (B.meter P).near b (proj P a) (proj P d * proj P a) := by
  apply hb
  apply h.project
  intro w hw hx
  exact ⟨w*a,B.mono hr (word_mul hw ha),map_mul _ _ _,by rwa [mul_smul]⟩

theorem window_shorten {b k n : ℕ} {d : D} (h : Route B A n (a • x) d)
    {i : ℕ} (ha : B.W i a) (hr : n+i ≤ r) {r' : ℕ} (hrr : r ≤ r') (hk' : k+i ≤ r')
    (hf : B.Flat P r' x A)
    (hb : (B.meter P).boundComp (B.window P r x A) 1 b) (hk : B.count b ≤ k) :
    ∃ e, Route B A k (a • x) e ∧ proj P e = proj P d := by
  refine h.shorten (E := B.window P r x A) (u := proj P a) ?_ ?_ (fun _ => @hb _ _) hk
  · intro w hw hx
    exact ⟨w*a,B.mono hr (word_mul hw ha),map_mul _ _ _,by rwa [mul_smul]⟩
  · intro w hw hx
    rw [← mul_smul]
    exact hf.test hrr (B.mono hk' (word_mul hw ha)) (map_mul _ _ _) hx

end Alphabet

end SolvableHyperfinite.Grid
end
end

/- Source module SolvableProof.GridWall -/
section
set_option maxHeartbeats 1000000
noncomputable section
namespace SolvableHyperfinite.Grid

open MetabelianHyperfinite Cut PaletteWord Filter LocalHirschHyperfinite Alphabet
open scoped Classical Pointwise IsMulCommutative

abbrev Coord (I : Type*) := I → ℤ
abbrev MCoord (I : Type*) := Multiplicative (I → ℤ)

variable {D X I : Type*} [CommGroup D] [MulAction D X]
  (B : Alphabet D) (A : X → Prop) (k p : ℕ) (ψ : D →* MCoord I)

/-- At a fixed displaced point, the chart can be expressed by its coordinate
and the homomorphism on horizontal steps. -/
def Plus (c w : Coord I) (x : X) : Prop :=
  InCube p 0 c w ∨ ∃ d, Route B A k x d ∧
    ∃ b, B.W 1 b ∧ InCube p 0 c ((ψ (b*d)).toAdd + w)

def Wall (c w : Coord I) (x : X) : Prop :=
  ¬ A x ∧ ¬ Plus B A k p ψ c w x ∧
    ∃ d, B.W 1 d ∧ Plus B A k p ψ c ((ψ d).toAdd + w) (d • x)

theorem mcoord_mul {H : Type*} [Group H] (φ : H →* MCoord I) (a b : H) :
    (φ (a*b)).toAdd = (φ a).toAdd + (φ b).toAdd := by rw [map_mul]; rfl

theorem mcoord_inv {H : Type*} [Group H] (φ : H →* MCoord I) (a : H) :
    (φ a⁻¹).toAdd = -(φ a).toAdd := by rw [map_inv]; rfl

variable {B A k p ψ} {c w : Coord I} {x : X} [Countable D]

theorem Plus.near (h : Plus B A k p ψ c w x) :
    ∃ d, B.W (k+1) d ∧ InCube p 0 c ((ψ d).toAdd + w) := by
  rcases h with h|⟨d,hd,b,hb,hc⟩
  · exact ⟨1,word_one _ _,by simpa using h⟩
  · exact ⟨b*d,B.mono (by omega) (word_mul hb hd.word),hc⟩

theorem Wall.near (h : Wall B A k p ψ c w x) :
    ∃ d, B.W (k+2) d ∧ InCube p 0 c ((ψ d).toAdd + w) := by
  obtain ⟨b,hb,hp⟩ := h.2.2
  obtain ⟨d,hd,hc⟩ := hp.near
  exact ⟨d*b,B.mono (by omega : (k+1)+1 ≤ k+2) (word_mul hd hb),by rwa [mcoord_mul,add_assoc]⟩

theorem cube_extend {e : ℕ}
    (h : ∃ d, B.W (k+2) d ∧ InCube p 0 c ((ψ d).toAdd + w))
    (he : ∀ d, B.W (k+2) d → ∀ i, |(ψ d).toAdd i| ≤ (e : ℤ)) :
    InCube p e c w := by
  obtain ⟨d,hd,hc⟩ := h
  rw [← Nat.zero_add e]
  apply inCube_enlarge hc
  intro i
  simpa only [Pi.add_apply,add_sub_cancel_right] using he _ hd i

/-- A first exit through the forbidden set can be shortened backwards. -/
theorem plus_back {d : D} {P : Subgroup D}
    (ha : A x) (hd : B.W 1 d)
    (h : Plus B A k p ψ c ((ψ d).toAdd + w) (d • x))
    (hshort : ∀ a, Route B A (k+1) x a → ∃ e, Route B A k x e ∧ proj P e = proj P a)
    (hψ : ∀ a ∈ P, ψ a = 1) :
    Plus B A k p ψ c w x := by
  right
  rcases h with hu|⟨a,hrt,v,hv,hc⟩
  · exact ⟨1,Route.refl ha,d,hd,by simpa using hu⟩
  obtain ⟨e,he,heq⟩ := hshort _ (Route.extend ha hd hrt)
  have hker : e / (a*d) ∈ P := (QuotientGroup.eq_one_iff _).mp (by
    change proj P _ = _
    rw [map_div,heq,div_eq_one])
  have he' := hψ _ hker
  rw [map_div,div_eq_one] at he'
  refine ⟨e,he,v,hv,?_⟩
  rw [map_mul,he',← map_mul,← mul_assoc,mcoord_mul ψ (v*a) d,add_assoc]
  exact hc

section Local
variable {G Y : Type*} [Group G] [Countable G] [MulAction G X]
  {D' : Subgroup G} [IsMulCommutative D'] (B' : Alphabet D')
  {f : X → Y} (k p : ℕ) (ψ' : D' →* MCoord I)

theorem reads_plus (ha : Reads G f A) :
    Reads G f (fun x => fun c w => Plus B' A k p ψ' c w x) := by
  refine reads_lift (reads_route B' ha k) ?_
  intro x y he
  simp only [Plus,he]

theorem reads_wall (ha : Reads G f A) :
    Reads G f (fun x => fun c w => Wall B' A k p ψ' c w x) := by
  have h := reads_plus B' k p ψ' ha
  have hm := reads_pi (u := fun x (d : B'.F 1) => fun c w => Plus B' A k p ψ' c w (d.val • x))
    (fun d => h.move d.val.val)
  refine reads_lift ((ha.pair h).pair hm) ?_
  intro x y he
  obtain ⟨he',ht⟩ := Prod.mk.inj he
  obtain ⟨he₁,he₂⟩ := Prod.mk.inj he'
  funext c w
  have eq := congrFun (congrFun he₂ c) w
  change Plus B' A k p ψ' c w x = Plus B' A k p ψ' c w y at eq
  have em (d : D') (hd : B'.W 1 d) :
      Plus B' A k p ψ' c ((ψ' d).toAdd + w) (d • x) =
      Plus B' A k p ψ' c ((ψ' d).toAdd + w) (d • y) :=
    congrFun (congrFun (congrFun ht ⟨d,B'.mem.mpr hd⟩) c) _
  simp only [Wall,he₁,eq]
  exact propext (and_congr_right (fun _ => and_congr_right (fun _ =>
    exists_congr (fun d => and_congr_right (fun hd => iff_of_eq (em d hd))))))

end Local
end SolvableHyperfinite.Grid
end
end

/- Source module SolvableProof.GridTrap -/
section
set_option maxHeartbeats 1300000
noncomputable section

namespace SolvableHyperfinite.Grid
open MetabelianHyperfinite Cut PaletteWord LocalHirschHyperfinite Alphabet Filter
open scoped Classical Pointwise IsMulCommutative

section
variable {D X I : Type*} [CommGroup D] [Countable D] [MulAction D X]
  {B : Alphabet D} {A : X → Prop} {k p : ℕ} {ψ : D →* MCoord I}

theorem coord_eq {P : Subgroup D} {d e : D}
    (hk : ∀ a ∈ P, ψ a = 1) (he : proj P d = proj P e) :
    ψ d = ψ e := by
  have hh : d / e ∈ P := (QuotientGroup.eq_one_iff _).mp (by
    change proj P _ = _
    rw [map_div,he,div_eq_one])
  exact div_eq_one.mp ((map_div ψ d e).symm.trans (hk _ hh))

/-- Propagate a cube along a path of quotient points. At each step we
replace its displacement by a short representative before continuing. -/
theorem trapped {P : Subgroup D} {x : X} {w c : Coord I} {C : ℕ}
    {u v : D ⧸ P} {Y : Set (D ⧸ P)}
    (hψ : ∀ a ∈ P, ψ a = 1)
    (hc : InCube p 0 c w)
    (hshort : ∀ g, B.W (C+1) g → ∀ d, Route B A (k+1) (g • x) d →
      ∃ e, Route B A k (g • x) e ∧ proj P e = proj P d)
    (hwall : ∀ g, B.W (C+1) g → proj P g * u ∈ Y →
      ¬ Wall B A k p ψ c ((ψ g).toAdd + w) (g • x))
    (hbound : ∀ g, Plus B A k p ψ c ((ψ g).toAdd + w) (g • x) →
      ∃ e, B.W C e ∧ proj P e = proj P g)
    (hflat : ∀ g e, B.W (C+1) g → B.W C e → proj P e = proj P g →
      ∀ w', Plus B A k p ψ c w' (g • x) → Plus B A k p ψ c w' (e • x))
    (h : (B.meter P).comp 1 Y u v) : (B.meter P).near C u v := by
  suffices ∃ g, B.W C g ∧ proj P g * u = v ∧
      Plus B A k p ψ c ((ψ g).toAdd + w) (g • x) by
    obtain ⟨g,hg,he,_⟩ := this
    exact B.near_iff.mpr ⟨g,hg,he⟩
  rcases h with ⟨_,h⟩
  induction h with
  | refl => exact ⟨1,word_one _ _,by simp,Or.inl (by simpa using hc)⟩
  | @tail a b _ edge ih =>
    obtain ⟨g,hg,rfl,hp⟩ := ih
    obtain ⟨t,ht,rfl⟩ := B.near_iff.mp edge.2.2
    have hw : B.W (C+1) (t*g) := B.mono (by omega) (word_mul ht hg)
    have hp' : Plus B A k p ψ c ((ψ t⁻¹).toAdd + ((ψ (t*g)).toAdd + w))
        (t⁻¹ • (t*g) • x) := by
      rw [← mul_smul,inv_mul_cancel_left,← add_assoc,← mcoord_mul,inv_mul_cancel_left]
      exact hp
    have hy : proj P (t*g) * u ∈ Y := by rw [map_mul,mul_assoc]; exact edge.2.1
    have hnew : Plus B A k p ψ c ((ψ (t*g)).toAdd + w) ((t*g) • x) := by
      by_cases hm : A ((t*g) • x)
      · exact plus_back hm (B.inverse ht) hp' (hshort _ hw) hψ
      by_contra hn
      exact hwall _ hw hy ⟨hm,hn,t⁻¹,B.inverse ht,hp'⟩
    obtain ⟨e,he,heq⟩ := hbound _ hnew
    refine ⟨e,he,by rw [heq,map_mul,mul_assoc],?_⟩
    rw [coord_eq hψ heq]
    exact hflat _ _ hw he heq _ hnew

end

variable {G X I : Type*} [Group G] [Countable G] [MulAction G X]
  {D : Subgroup G} [IsMulCommutative D]
  {B : Alphabet D} {A : X → Prop} {k p : ℕ} {ψ : D →* MCoord I}

/-- A centered cube is a trap for residual components in a word window. -/
theorem trap_window {P : Subgroup D} {x : X} {w c : Coord I}
    {b C R L : ℕ} {a : D} {Y : X → Prop}
    (ha : B.W R a) (hL : R+C+1+(k+1) ≤ L)
    (hψ : ∀ a ∈ P, ψ a = 1) (hc : InCube p 0 c w)
    (hf : B.Flat P L x A)
    (hf' : B.Flat P L x (fun y => fun i z => Plus B A k p ψ i z y))
    (hy : B.Flat P L x Y)
    (hb : (B.meter P).boundComp (B.window P L x A) 1 b) (hk : B.count b ≤ k)
    (hwall : ∀ g, B.W (C+1) g → Y (g • a • x) →
      ¬ Wall B A k p ψ c ((ψ g).toAdd + w) (g • a • x))
    (hbound : ∀ g, Plus B A k p ψ c ((ψ g).toAdd + w) (g • a • x) →
      ∃ e, B.W C e ∧ proj P e = proj P g)
    {v : D ⧸ P} (h : (B.meter P).comp 1 (B.window P R x Y) (proj P a) v) :
    (B.meter P).near C (proj P a) v := by
  apply trapped hψ hc _ _ hbound _ h
  · intro g hg d hd
    rw [← mul_smul] at hd ⊢
    exact window_shorten hd (word_mul hg ha) (by omega) le_rfl (by omega) hf hb hk
  · intro g hg hY
    apply hwall g hg
    rw [← mul_smul]
    exact hy.test (by omega) (B.mono (by omega) (word_mul hg ha)) (map_mul _ _ _) hY
  · intro g e hg he heq z
    rw [← mul_smul,← mul_smul]
    have htt := hf' (g*a) (e*a) (B.mono (by omega) (word_mul hg ha))
      (B.mono (by omega) (word_mul he ha)) (by rw [map_mul,map_mul,heq])
    exact (congrFun (congrFun htt c) z).mp

end SolvableHyperfinite.Grid
end
end

/- Source module SolvableProof.GridCenters -/
section
set_option maxHeartbeats 1000000
noncomputable section

namespace SolvableHyperfinite.Grid
open MetabelianHyperfinite PaletteWord Filter
open scoped Classical Pointwise IsMulCommutative

variable {G X Y : Type*} [Group G] [MulAction G X] {H : Subgroup G} [IsMulCommutative H]

def netSize (C : Finset H) := (12 * max 1 C.card + 1)^C.card + 1

/-- The low test recognizes short returns. The high test makes every finitely
prescribed consequence of the generating returns visible to the algorithm. -/
def Stable (C : Finset H) (t N : ℕ) (f : X → Y) (μ V : Finset G) (z : X) :=
  (periods H.subtype f (ball C (20*N)) μ z : Set H) ⊆
    Subgroup.closure (periods H.subtype f (ball C t) V z : Set H)

structure Net (C : Finset H) (N : ℕ) (f : X → Y) (μ : Finset G) where
  mark : X → Prop
  code : X → ℕ
  col : X → ℕ
  mark_r : Reads G f mark
  code_r : Reads G f code
  col_r : Reads G f col
  covers : ∀ x, ∃ a : H, IsWord C N a ∧ mark (a.val • x)
  detects : ∀ z w, code z = code w → f z = f w
  moves : ∀ x (a b : H), IsWord C (6*N) a → IsWord C (6*N) b →
    code (a.val • x) = code (b.val • x) → Agree f μ ((b*a⁻¹).val • x) x
  sep : ∀ z w, mark z → mark w → ∀ d : H, IsWord C (6*N) d → d.val • z = w →
    col z = col w → code z = code w

theorem stable_reads (C : Finset H) (t N : ℕ) (f : X → Y) (μ V : Finset G) :
    Reads G f (Stable C t N f μ V) :=
  ((reads_periods H.subtype f (ball C (20*N)) μ).pair
    (reads_periods H.subtype f (ball C t) V)).comp
    (fun z => (z.1 : Set H) ⊆ Subgroup.closure (z.2 : Set H))

theorem make_net [Finite Y] (C : Finset H) (hc : ∀ ⦃g⦄, g ∈ C → g⁻¹ ∈ C)
    (t N : ℕ) (f : X → Y) (μ : Finset G) :
    ∃ u : Net C N f μ, ∀ᶠ V : Finset G in atTop, ∀ z, Stable C t N f μ V z →
      u.col z < netSize C := by
  obtain ⟨L,h1,hL⟩ := ((eventually_ge_atTop ({1} : Finset G)).and
    (agree_moves f μ ((ball C (6*N)).image H.subtype))).exists
  let Z := ↥L → Y
  letI := Fintype.ofFinite Z
  let e := Fintype.equivFin Z
  let name := pattern f L
  let code := fun x => (e (name x)).val
  have heq (x y : X) (h : code x = code y) : Agree f L x y :=
    pattern_eq.mp (e.injective (Fin.ext h))
  have hdet (x y) (h : code x = code y) : f x = f y :=
    (heq x y h).eq (h1 (by simp : (1:G) ∈ ({1} : Finset G)))
  have hmv (x : X) (a b : H) (ha : IsWord C (6*N) a) (_ : IsWord C (6*N) b)
      (h : code (a.val • x) = code (b.val • x)) : Agree f μ ((b*a⁻¹).val • x) x := by
    have hi : a⁻¹ ∈ ball C (6*N) := (mem_ball _ _ _).mpr (word_inv hc ha)
    have hr := hL _ (Finset.mem_image_of_mem H.subtype hi) _ _ (heq _ _ h).symm
    change Agree f μ (H.subtype a⁻¹ • H.subtype b • x) (H.subtype a⁻¹ • H.subtype a • x) at hr
    rw [← mul_smul, ← mul_smul, ← map_mul, ← map_mul, mul_comm a⁻¹ b, inv_mul_cancel,
      map_one, one_smul] at hr
    exact hr
  have hi (n : ℕ) (g : H) (hg : g ∈ ball C n) : g⁻¹ ∈ ball C n :=
    (mem_ball _ _ _).mpr (word_inv hc ((mem_ball _ _ _).mp hg))
  obtain ⟨P,hp,hcov,hsep⟩ := local_net (ball C N)
    ((mem_ball _ _ _).mpr (word_one C N)) (hi N) (reads_id H name)
  obtain ⟨v,hv,hcol,hcard⟩ := local_greedy (ball C (6*N)) P (hi _) hp (reads_id H name)
  have hn := reads_pattern f L
  have hv' := hn.trans (Reads.of_subgroup hv)
  refine ⟨⟨P,code,v,hn.trans (Reads.of_subgroup hp),hn.comp (fun z => (e z).val),hv',?_,
    hdet,hmv,?_⟩,?_⟩
  · intro x
    obtain ⟨a,ha,hx⟩ := hcov x
    exact ⟨a,(mem_ball _ _ _).mp ha,hx⟩
  · intro z w hz hw d hd he hy
    exact congrArg (fun a => (e a).val)
      (hcol z w hz hw ⟨d,(mem_ball _ _ _).mpr hd,he⟩ hy)
  obtain ⟨W,hW⟩ := hv'.controls.exists
  obtain ⟨J,hJ⟩ := (agree_moves f W ((ball C (6*N)).image H.subtype)).exists
  filter_upwards [controls_sublist H.subtype f J (ball C t) (ball C (20*N))]
    with V hV z hstable
  apply Nat.lt_succ_of_le
  apply (hcard z).trans
  apply image_card_of_sep
  intro D hD inj
  apply Cut.word_packing hc N z D
  · intro y hy
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (hD hy)).1
    exact ⟨a,(mem_ball _ _ _).mp ha,he⟩
  · intro y hy w hw hn'
    apply inj hy hw
    obtain ⟨hy',py⟩ := Finset.mem_filter.mp (hD hy)
    obtain ⟨hw',pw⟩ := Finset.mem_filter.mp (hD hw)
    obtain ⟨g,hg,he⟩ := hn'
    have hseed := hsep y w py pw ⟨g,(mem_ball _ _ _).mpr hg,he⟩
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hy'
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hw'
    have ha' := (mem_ball _ _ _).mp ha
    have hb' := (mem_ball _ _ _).mp hb
    have hword := word_mono (fun _ h => h) (by omega : 6*N+6*N ≤ 20*N)
      (word_mul hb' (word_inv hc ha'))
    have hm := (mem_ball _ _ _).mpr hword
    have hh := hmv z a b ha' hb' (congrArg (fun a => (e a).val) hseed)
    have ht := hV _ hm z (hstable ((mem_periods _).mpr ⟨hm,hh⟩))
    have he' := hJ _ (Finset.mem_image_of_mem H.subtype ha) _ _ ht
    rw [← mul_smul, ← map_mul,mul_left_comm, mul_inv_cancel, mul_one] at he'
    exact (hW _ _ he').symm

end SolvableHyperfinite.Grid
end
end

/- Source module MetabelianProof.PaletteScale -/
section
set_option maxHeartbeats 1000000
noncomputable section

namespace MetabelianHyperfinite.PaletteScale

open LocalHirschHyperfinite.FiniteNeighborColoring

def tripleExp (r : ℕ) : ℕ := 2 ^ (2 ^ (2 ^ r))

def slope (K step S : ℕ) : ℕ := K*(step+1)+step+S+20

def palette (K step S R : ℕ) : ℕ := tripleExp (slope K step S * (R+1))

theorem palette_pos (K step S R : ℕ) : 1 ≤ palette K step S R := by
  unfold palette tripleExp
  exact Nat.one_le_pow _ _ (by decide)

private theorem two_pow_le {a b : ℕ} (h : a ≤ b) : (2 : ℕ)^a ≤ 2^b :=
  Nat.pow_le_pow_right (by decide : 0 < 2) h

private theorem two_pow_pos (a : ℕ) : 1 ≤ (2 : ℕ)^a := Nat.one_le_pow _ _ (by decide)

private theorem le_two_pow (a : ℕ) : a ≤ (2 : ℕ)^a := a.lt_two_pow_self.le

private theorem add_exp_bound {a b c d : ℕ} (hc : c ≤ 2^a) (hd : d ≤ 2^b) :
    c+d ≤ (2 : ℕ)^(a+b+1) := by
  calc
    c+d ≤ 2^(a+b) + 2^(a+b) :=
      Nat.add_le_add (hc.trans (two_pow_le (by omega))) (hd.trans (two_pow_le (by omega)))
    _ = _ := by rw [pow_succ,mul_two]

private theorem square_le_exp {n : ℕ} (hn : 8 ≤ n) : n^2+2 ≤ (2 : ℕ)^(n-1) := by
  suffices h : ∀ j : ℕ, (j+8)^2+2 ≤ (2 : ℕ)^(j+7) by
    have hh : n-8+8 = n := by omega
    calc
      n^2+2 = (n-8+8)^2+2 := by rw [hh]
      _ ≤ 2^(n-8+7) := h (n-8)
      _ = _ := by congr 1; omega
  intro j
  induction j with
  | zero => decide
  | succ j ih =>
    have hnn : 0 ≤ (j : ℤ)^2 := sq_nonneg _
    have hj : (j+1+8)^2+2 ≤ 2*((j+8)^2+2) := by
      exact_mod_cast (show ((j : ℤ)+1+8)^2+2 ≤ 2*(((j : ℤ)+8)^2+2) by nlinarith)
    rw [show j.succ + 7 = j+7+1 by omega,pow_succ (2 : ℕ) (j+7)]
    exact hj.trans ((Nat.mul_le_mul_left 2 ih).trans_eq (Nat.mul_comm _ _))

private theorem shifted_linear (R step : ℕ) : R+step+1 ≤ (step+1)*(R+1) := by
  rw [Nat.mul_succ,Nat.succ_mul]
  omega

private theorem slope_bound {K step S R : ℕ} :
    K*(R+step+1)+S+4 ≤ slope K step S * (R+1) := by
  calc
    K*(R+step+1)+S+4 ≤ (K*(step+1))*(R+1)+(S+4)*(R+1) := by
      rw [Nat.add_assoc]
      have hk := (Nat.mul_le_mul_left K (shifted_linear R step)).trans_eq (Nat.mul_assoc _ _ _).symm
      exact Nat.add_le_add hk (Nat.le_mul_of_pos_right _ (by omega))
    _ = (K*(step+1)+S+4)*(R+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by unfold slope; omega)

private theorem slope_ge (K step S R : ℕ) :
    step+20 ≤ slope K step S*(R+1) := by
  exact (show step+20 ≤ slope K step S by unfold slope; omega).trans
    (Nat.le_mul_of_pos_right _ (by omega))

private theorem degree_exp {K step S R d : ℕ} (hd : d ≤ K^(R+step+1)) :
    S * 4^d ≤ (2 : ℕ) ^ (2^(K*(R+step+1)+S+3)) := by
  let a := K*(R+step+1)
  have hdi : d ≤ (2 : ℕ)^a := by
    refine hd.trans ?_
    rw [pow_mul]
    exact Nat.pow_le_pow_left (le_two_pow K) _
  have hSd : S+2*d ≤ (2 : ℕ)^(a+S+3) := by
    have hg : 2*d ≤ (2 : ℕ)^(a+1) := by
      rw [pow_succ]
      exact (Nat.mul_le_mul_left 2 hdi).trans_eq (Nat.mul_comm _ _)
    exact (add_exp_bound (le_two_pow S) hg).trans (two_pow_le (by omega))
  calc
    S*4^d ≤ 2^S * (2 : ℕ)^(2*d) := by
      rw [pow_mul]
      exact Nat.mul_le_mul_right _ (le_two_pow S)
    _ = 2^(S+2*d) := (pow_add _ _ _).symm
    _ ≤ _ := two_pow_le hSd

private theorem one_round_bound (d q : ℕ) :
    paletteBound d (tripleExp q) ≤ (2 : ℕ)^((2^q+3)*d) := by
  let a := (2 : ℕ)^q
  have hcl : Nat.clog 2 (tripleExp q) ≤ 2^a := Nat.clog_le_of_le_pow le_rfl
  have ha : 1 ≤ (2 : ℕ)^a := two_pow_pos _
  have hval : 1+2*binaryWidth (tripleExp q) ≤ (2 : ℕ)^(a+3) := by
    unfold binaryWidth
    rw [pow_add]
    have htwo : (2 : ℕ)^3 = 8 := by decide
    rw [htwo]
    omega
  unfold paletteBound
  rw [pow_mul]
  exact Nat.pow_le_pow_left hval _

/-- One palette reduction at the next ambient radius fits the previous palette. -/
theorem palette_step {K step S R d : ℕ} (hd : d ≤ K^(R+step+1)) :
    paletteBound (S*4^d) (palette K step S (R+step)) ≤ palette K step S R := by
  let C := slope K step S
  let q := C*(R+1)
  let t := C*(R+step+1)
  let a := K*(R+step+1)+S+3
  have hq' : step+20 ≤ q := slope_ge K step S R
  have hq : 8 ≤ q := by omega
  have hstep : step+1 ≤ q := by omega
  have hA : a+1 ≤ q := slope_bound
  have ht : t ≤ q^2 := by
    calc
      t ≤ C*((step+1)*(R+1)) := Nat.mul_le_mul_left _ (shifted_linear R step)
      _ = q*(step+1) := by unfold q; ring
      _ ≤ q*q := Nat.mul_le_mul_left _ hstep
      _ = q^2 := (pow_two _).symm
  have hsum : t+3+2^a ≤ (2 : ℕ)^q + 1 := by
    have hsq := square_le_exp hq
    have ha := two_pow_le (by omega : a ≤ q-1)
    have he : (2 : ℕ)^(q-1) + 2^(q-1) = 2^q := by
      calc
        _ = 2^(q-1+1) := by rw [pow_succ,mul_two]
        _ = _ := by congr 1
    omega
  have hadd : t+2+2^a ≤ (2 : ℕ)^q := by omega
  have hcoef : (2 : ℕ)^t+3 ≤ 2^(t+2) := by
    rw [pow_add]
    have h₀ := two_pow_pos t
    norm_num
    omega
  have he := degree_exp (S:=S) hd
  change paletteBound (S*4^d) (tripleExp t) ≤ tripleExp q
  apply (one_round_bound _ _).trans
  unfold tripleExp
  apply two_pow_le
  calc
    (2^t+3)*(S*4^d) ≤ (2 : ℕ)^(t+2)*2^(2^a) := Nat.mul_le_mul hcoef he
    _ = 2^(t+2+2^a) := (pow_add _ _ _).symm
    _ ≤ 2^(2^q) := two_pow_le hadd

theorem palette_start {K step S R d i M : ℕ} (hd : d ≤ K^(R+1)) (hi : i ≤ R) (hM : M ≤ 2^i) :
    1 + S*(2*(4^i*M)+1)^(2*d) ≤ palette K step S R := by
  let t := 4^i*M
  let c := (K+3)*(R+1)
  let q := slope K step S * (R+1)
  have ht : t ≤ (2 : ℕ)^(3*i) := by
    calc
      t ≤ 4^i*(2 : ℕ)^i := Nat.mul_le_mul_left _ hM
      _ = 2^(2*i+i) := by rw [pow_add,pow_mul]; norm_num
      _ = _ := by congr 1; omega
  have ht' : 2*t+1 ≤ (2 : ℕ)^(3*i+2) := by
    rw [pow_add]
    have hpos := two_pow_pos (3*i)
    norm_num
    omega
  have hD : d ≤ (2 : ℕ)^(K*(R+1)) := by
    refine hd.trans ?_
    rw [pow_mul]
    exact Nat.pow_le_pow_left (le_two_pow K) _
  have hi' : 3*i+2 ≤ (2 : ℕ)^(3*(R+1)) :=
    (show 3*i+2 ≤ 3*(R+1) by omega).trans (le_two_pow _)
  have he : (3*i+2)*(2*d) ≤ (2 : ℕ)^(c+1) := by
    calc
      _ ≤ 2^(3*(R+1)) * (2*(2 : ℕ)^(K*(R+1))) :=
        Nat.mul_le_mul hi' (Nat.mul_le_mul_left _ hD)
      _ = _ := by
        unfold c
        rw [show (K+3)*(R+1)+1 = 3*(R+1)+(K*(R+1)+1) by ring,pow_add,pow_succ,
          mul_comm (2^(K*(R+1))) 2]
  have hq : S+c+3 ≤ q := by
    calc
      S+c+3 ≤ c+(S+3)*(R+1) := by
        have h : S+3 ≤ (S+3)*(R+1) := Nat.le_mul_of_pos_right _ (by omega)
        omega
      _ = ((K+3)+(S+3))*(R+1) := by unfold c; ring
      _ ≤ _ := by
        apply Nat.mul_le_mul_right
        unfold slope
        have h : K ≤ K*(step+1) := Nat.le_mul_of_pos_right _ (by omega)
        omega
  have hpow : S+(3*i+2)*(2*d)+1 ≤ (2 : ℕ)^q := by
    have hh := add_exp_bound (le_two_pow S) he
    have h₁ : S+(3*i+2)*(2*d)+1 ≤ (2 : ℕ)^(S+c+3) := by
      rw [show S+c+3 = S+(c+1)+1+1 by omega,pow_succ,mul_two]
      have hp := two_pow_pos (S+(c+1)+1)
      omega
    exact h₁.trans (two_pow_le hq)
  have hBase : S*(2*t+1)^(2*d) ≤ (2 : ℕ)^(S+(3*i+2)*(2*d)) := by
    rw [pow_add,pow_mul (2 : ℕ) (3*i+2) (2*d)]
    exact Nat.mul_le_mul (le_two_pow S) (Nat.pow_le_pow_left ht' _)
  change 1 + S*(2*t+1)^(2*d) ≤ tripleExp q
  apply (le_trans ?_ (two_pow_le (hpow.trans (le_two_pow _))))
  rw [pow_succ,mul_two]
  have hp := two_pow_pos (S+(3*i+2)*(2*d))
  omega

theorem binaryTower_add_three (n : ℕ) : binaryTower (n+3) = tripleExp (binaryTower n) := rfl

private theorem binaryTower_pos (n : ℕ) : 1 ≤ binaryTower n := by
  cases n with
  | zero => decide
  | succ n => exact two_pow_pos _

private theorem binaryTower_mono : Monotone binaryTower := by
  apply monotone_nat_of_le_succ
  intro n
  exact le_two_pow _

private theorem binaryTower_ge (n : ℕ) : n+1 ≤ binaryTower n := by
  induction n with
  | zero => decide
  | succ n ih =>
    exact ih.trans_lt (binaryTower n).lt_two_pow_self

theorem logStar_spec (n : ℕ) : n ≤ binaryTower (logStar n) := by
  have h : {t : ℕ | n ≤ binaryTower t}.Nonempty :=
    ⟨n,Nat.le_trans (Nat.le_succ n) (binaryTower_ge n)⟩
  exact Nat.sInf_mem h

theorem logStar_le_of_le_tower {n k : ℕ} (h : n ≤ binaryTower k) : logStar n ≤ k :=
  Nat.sInf_le h

theorem logStar_mono : Monotone logStar :=
  fun _ b h => logStar_le_of_le_tower (h.trans (logStar_spec b))

private theorem two_mul_le_exp {n : ℕ} (hn : 1 ≤ n) : 2*n ≤ (2 : ℕ)^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ,mul_two]
    omega

private theorem binaryTower_doubles (n c : ℕ) : (2 : ℕ)^c * binaryTower n ≤ binaryTower (n+c) := by
  induction c with
  | zero => simp
  | succ c ih =>
    calc
      _ = 2*(2^c * binaryTower n) := by rw [pow_succ]; ring
      _ ≤ 2*binaryTower (n+c) := Nat.mul_le_mul_left 2 ih
      _ ≤ _ := two_mul_le_exp (binaryTower_pos _)

theorem palette_logStar (K step S R : ℕ) :
    logStar (palette K step S R) ≤ (slope K step S+3)*(1+logStar (R+1)) := by
  let C := slope K step S
  let k := logStar (R+1)
  have hk : R+1 ≤ binaryTower k := logStar_spec _
  have hq : C*(R+1) ≤ binaryTower (k+C) := by
    calc
      _ ≤ (2 : ℕ)^C * binaryTower k := Nat.mul_le_mul (le_two_pow C) hk
      _ ≤ _ := binaryTower_doubles k C
  have hp : palette K step S R ≤ binaryTower (k+C+3) := by
    rw [binaryTower_add_three]
    exact two_pow_le (two_pow_le (two_pow_le hq))
  have h₁ := logStar_le_of_le_tower hp
  have hc : 1 ≤ C+3 := by omega
  have hh : k ≤ (C+3)*k := by
    simpa using Nat.mul_le_mul_right k hc
  calc
    _ ≤ k+C+3 := h₁
    _ ≤ (C+3)*(1+k) := by rw [Nat.mul_add,mul_one]; omega

end MetabelianHyperfinite.PaletteScale
end
end

/- Source module SolvableProof.Packing -/
section
set_option maxHeartbeats 1000000
noncomputable section

namespace SolvableHyperfinite.Packing

open MetabelianHyperfinite LocalHirschHyperfinite.FiniteNeighborColoring
open PaletteWord PaletteBox PaletteScale
open scoped Pointwise
universe u v w
variable {G : Type u} {X : Type v} [Group G] [Countable G] [MulAction G X]
  (A : Subgroup G) [IsMulCommutative A] (L : ProperIntegerLength G) (S : Finset G)

def moves (R u : ℕ) : Finset G := by
  classical
  exact ambient A L R u * S * ambient A L R u

theorem moves_mem {R u : ℕ} {g : G} :
    g ∈ moves A L S R u ↔
      ∃ (a b s : G), a ∈ ambient A L R u ∧ b ∈ ambient A L R u ∧ s ∈ S ∧ b*s*a = g := by
  classical
  constructor
  · intro h
    obtain ⟨t,ht,a,ha,rfl⟩ := Finset.mem_mul.mp h
    obtain ⟨b,hb,s,hs,rfl⟩ := Finset.mem_mul.mp ht
    exact ⟨a,b,s,ha,hb,hs,rfl⟩
  · rintro ⟨a,b,s,ha,hb,hs,rfl⟩
    exact Finset.mem_mul.mpr ⟨b*s,Finset.mem_mul.mpr ⟨b,hb,s,hs,rfl⟩,a,ha,rfl⟩

theorem moves_inv (hS : ∀ s ∈ S, s⁻¹ ∈ S) {R u : ℕ} {g : G}
    (hg : g ∈ moves A L S R u) : g⁻¹ ∈ moves A L S R u := by
  obtain ⟨a,b,s,ha,hb,hs,rfl⟩ := (moves_mem A L S).mp hg
  exact (moves_mem A L S).mpr ⟨b⁻¹,a⁻¹,s⁻¹,ambient_inv A L hb,ambient_inv A L ha,hS s hs,
    by simp [mul_assoc]⟩

theorem moves_card (R u : ℕ) :
    (moves A L S R u).card ≤ S.card * (2*u+1)^(2*(PaletteWord.generators A L R).card) := by
  classical
  let B := ambient A L R u
  let d := (PaletteWord.generators A L R).card
  let k := (2*u+1)^d
  have hB : B.card ≤ k := ambient_card A L R u
  calc
    (moves A L S R u).card ≤ (B*S).card * B.card := Finset.card_mul_le
    _ ≤ (B.card*S.card) * B.card :=
      Nat.mul_le_mul_right _ Finset.card_mul_le
    _ ≤ (k*S.card) * k := Nat.mul_le_mul (Nat.mul_le_mul_right _ hB) hB
    _ = S.card*(2*u+1)^(2*d) := by
      rw [mul_comm 2 d, pow_mul]
      simp only [pow_two,k]
      ac_rfl

def enumeration (R u : ℕ) : Fin (moves A L S R u).card ≃ ↥(moves A L S R u) :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe (moves A L S R u))).symm

/-- A single finite set of possible corrections works simultaneously for all
finite observations, with any prescribed additional finite list of tests. -/
def HasColor (R m p : ℕ) : Prop :=
  ∃ E : Finset G, (∀ e ∈ E, e ∈ A) ∧
    ∀ (X : Type v) [MulAction G X] (Y : Type w) [Finite Y] (f : X → Y) (W : Finset G),
    ∃ q : X → Fin p, Reads G f q ∧
      ∀ x : X, ∀ g ∈ moves A L S R m, q x = q (g • x) →
        ∃ e ∈ E, ∀ a ∈ W, f (a • g • x) = f (a • e • x)

theorem colors_mono {R m p p' : ℕ} (hp : p ≤ p') :
    HasColor.{u,v,w} A L S R m p → HasColor.{u,v,w} A L S R m p' := by
  rintro ⟨E,hE,h⟩
  refine ⟨E,hE,?_⟩
  intro X _ Y _ f W
  obtain ⟨q,hq,ht⟩ := h X Y f W
  exact ⟨_,hq.comp (Fin.castLE hp),fun x g hg he =>
    ht x g hg (Fin.ext (congrArg (fun z : Fin p' => z.val) he))⟩

theorem colors_start (hS : ∀ s ∈ S, s⁻¹ ∈ S) (R m : ℕ) :
    HasColor.{u,v,w} A L S R m ((moves A L S R m).card+1) := by
  classical
  refine ⟨{1},by simp,?_⟩
  intro X _ Y _ f W
  have h := reads_pi (u := fun x (a : W) => f (a.val • x))
    (fun a => (reads_id G f).move a.val)
  obtain ⟨q,hq,ht⟩ := reads_greedy_colors _ (fun _ => moves_inv A L S hS (R := R) (u := m)) h
  refine ⟨q,hq,fun x g hg he => ⟨1,by simp,fun a ha => ?_⟩⟩
  simpa using (congrFun (ht x g hg he) ⟨a,ha⟩).symm

variable [A.Normal]

private theorem centers_card {R T u p : ℕ}
    (hT : ∀ s ∈ S, R + 2 * L.len s ≤ T)
    {c : X → X} (hc : ∀ x, moveRel (ambient A L T (2*u) : Set G) x (c x))
    (q : X → Fin p)
    (hSep : ∀ x y, moveRel (ambient A L T (2*u) : Set G) (c x) (c y) → q (c x) = q (c y))
    (x : X) :
    (seenColors (q (c x)) (fun i => q (c ((enumeration A L S R u i).val • x)))).card
      ≤ S.card * 4^(PaletteWord.generators A L T).card := by
  classical
  let near (s : G) : Finset X :=
    ((ambient A L T (4*u)).image (fun g => g • (s • x))).filter (fun y => y ∈ Set.range c)
  let names (s : G) := (near s).image q
  have hnear (s : G) : (names s).card ≤ 4^(PaletteWord.generators A L T).card := by
    apply image_card_of_sep
    intro D hD hi
    apply card_of_separated A L T u (s • x)
    · intro y hy
      obtain ⟨hy',_⟩ := Finset.mem_filter.mp (hD hy)
      exact Finset.mem_image.mp hy'
    · intro y hy z hz h
      apply hi hy hz
      obtain ⟨v,rfl⟩ := (Finset.mem_filter.mp (hD hy)).2
      obtain ⟨w,rfl⟩ := (Finset.mem_filter.mp (hD hz)).2
      exact hSep v w h
  let all := S.biUnion names
  have hAll : all.card ≤ S.card * 4^(PaletteWord.generators A L T).card := by
    calc
      _ ≤ ∑ s ∈ S, (names s).card := Finset.card_biUnion_le
      _ ≤ ∑ _s ∈ S, 4^(PaletteWord.generators A L T).card :=
        Finset.sum_le_sum fun s _ => hnear s
      _ = _ := by simp
  apply (Finset.card_le_card (t := all) ?_).trans hAll
  intro t ht
  obtain ⟨hne,hcol⟩ := Finset.mem_erase.mp ht
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hcol
  let g := (enumeration A L S R u i).val
  have hg : g ∈ moves A L S R u := (enumeration A L S R u i).property
  obtain ⟨a,b,s,ha,hb,hs,heq⟩ := (moves_mem A L S).mp hg
  have hRT : R ≤ T := (Nat.le_add_right _ _).trans (hT s hs)
  have hb' := ambient_generators_mono A L hRT hb
  have ha' := ambient_conj A L s (hT s hs) ha
  obtain ⟨d,hd,hdEq⟩ := hc (g • x)
  have hm : 2*u+u+u = 4*u := by omega
  have hmove : d*b*(s*a*s⁻¹) ∈ ambient A L T (4*u) := by
    rw [←hm]
    exact ambient_mul A L (ambient_mul A L hd hb') ha'
  refine Finset.mem_biUnion.mpr ⟨s,hs,Finset.mem_image.mpr ⟨c (g • x),?_,rfl⟩⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨d*b*(s*a*s⁻¹),hmove,?_⟩,⟨_,rfl⟩⟩
  rw [←hdEq,←heq]
  simp [mul_smul,mul_assoc]

/-- Move to local centers, then reduce only the actually occurring neighbor colors. -/
theorem colors_step {R T u p : ℕ} (hT : ∀ s ∈ S, R + 2 * L.len s ≤ T) :
    HasColor.{u,v,w} A L S T (4*u) p →
    HasColor.{u,v,w} A L S R u (paletteBound (S.card * 4^(generators A L T).card) p) := by
  classical
  rintro ⟨E,hE,h⟩
  let B := ambient A L T (2*u)
  have binv : ∀ b ∈ B, b⁻¹ ∈ B := fun _ => ambient_inv A L
  have bmem : ∀ b ∈ B, b ∈ A := fun _ => ambient_mem_subgroup A L
  refine ⟨B*E*B,?_,?_⟩
  · intro e he
    obtain ⟨t,ht,z,hz,rfl⟩ := Finset.mem_mul.mp he
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_mul.mp ht
    exact A.mul_mem (A.mul_mem (bmem _ ha) (hE _ hb)) (bmem _ hz)
  intro X _ Y _ f W
  obtain ⟨q,hq,ht⟩ := h X Y f (W*B)
  obtain ⟨v,hv,hs⟩ := select_centers B q (ambient_one A L _ _) binv hq
  let c (x : X) := (v x).val • x
  have hc (x : X) : moveRel (B : Set G) x (c x) := ⟨_,(v x).property,rfl⟩
  have hq' : Reads G f (q ∘ c) := reads_shift (g := fun b : B => b.val) hv hq
  let s := fun i => (enumeration A L S R u i).val
  let d := S.card * 4^(generators A L T).card
  have hcard := centers_card A L S hT hc q hs
  refine ⟨_,reads_reduction s d hq',?_⟩
  intro x g hg he
  obtain ⟨i,hi⟩ := (enumeration A L S R u).surjective ⟨g,hg⟩
  have hh : s i = g := congrArg Subtype.val hi
  have he' : q (c x) = q (c (g • x)) := by
    have hr := reduceDistinct_preserves d (fun i x => s i • x) (q := q ∘ c) hcard i x
    rw [hh] at hr
    exact by_contra (fun hn => hr hn he)
  obtain ⟨a,b,s',ha,hb,hs',rfl⟩ := (moves_mem A L S).mp hg
  let y := (b*s'*a) • x
  let tx := (v x).val
  let ty := (v y).val
  have htx : tx ∈ B := (v x).property
  have hty : ty ∈ B := (v y).property
  have hRT : R ≤ T := (Nat.le_add_right _ _).trans (hT s' hs')
  have ha' := ambient_generators_mono A L hRT ha
  have hb' := ambient_generators_mono A L hRT hb
  let g' := (ty*b)*s'*(a*tx⁻¹)
  have hg' : g' ∈ moves A L S T (4*u) :=
    (moves_mem A L S).mpr ⟨a*tx⁻¹,ty*b,s',
      ambient_mono A L (by omega : u+2*u ≤ 4*u) (ambient_mul A L ha' (binv _ htx)),
      ambient_mono A L (by omega : 2*u+u ≤ 4*u) (ambient_mul A L hty hb'),hs',rfl⟩
  have hcy' : g' • c x = c y := by
    change g' • tx • x = ty • ((b*s'*a) • x)
    simp [g',mul_smul]
  have hrel := ht (c x) g' hg'
  rw [hcy'] at hrel
  obtain ⟨e,heE,heq⟩ := hrel he'
  refine ⟨ty⁻¹*e*tx,Finset.mul_mem_mul (Finset.mul_mem_mul (binv _ hty) heE) htx,?_⟩
  intro w hw
  have eq := heq (w*ty⁻¹) (Finset.mul_mem_mul hw (binv _ hty))
  change f ((w*ty⁻¹) • ty • y) = f ((w*ty⁻¹) • e • tx • x) at eq
  simpa only [y,mul_smul,inv_smul_smul] using eq

theorem hasColor_bounded
    (hS : ∀ s ∈ S, s⁻¹ ∈ S) (K step : ℕ) (hstep : 1 ≤ step)
    (hSlen : ∀ s ∈ S, 2*L.len s ≤ step)
    (hK : ∀ R, (generators A L R).card ≤ K^(R+1)) (R M : ℕ) :
    HasColor.{u,v,w} A L S R M (palette K step S.card R) := by
  classical
  let r (i : ℕ) := R+i*step
  let u (i : ℕ) := 4^i*M
  let p (i : ℕ) := palette K step S.card (r i)
  have pull (i : ℕ) : HasColor.{u,v,w} A L S (r i) (u i) (p i) →
      HasColor.{u,v,w} A L S R M (palette K step S.card R) := by
    induction i with
    | zero =>
      intro h
      simpa only [r,u,p,Nat.zero_mul,add_zero,pow_zero,one_mul] using h
    | succ i ih =>
      intro h
      apply ih
      have hr : r (i+1) = r i + step := by simp [r,add_mul,Nat.add_assoc]
      have hu : u (i+1) = 4*u i := by simp [u,pow_succ,mul_left_comm,mul_comm]
      have hT (s : G) (hs : s ∈ S) : r i + 2*L.len s ≤ r (i+1) := by
        rw [hr]
        exact Nat.add_le_add_left (hSlen s hs) _
      have hLower := colors_step A L S hT (show HasColor.{u,v,w} A L S (r (i+1)) (4*u i) (p (i+1)) by
        rwa [←hu])
      apply colors_mono A L S ?_ hLower
      have hcard := hK (r (i+1))
      rw [hr] at hcard
      simpa only [p,hr,Nat.add_assoc] using palette_step (S := S.card) hcard
  let i := M
  have hi : i ≤ r i := by
    have hmul := Nat.mul_le_mul_left i hstep
    simp only [mul_one] at hmul
    exact hmul.trans (Nat.le_add_left _ _)
  have hMi : M ≤ (2 : ℕ)^i := (Nat.lt_two_pow_self : M < 2^M).le
  have hcard := palette_start (S:=S.card) (step:=step) (hK (r i)) hi hMi
  apply pull i
  apply colors_mono A L S _ (colors_start A L S hS (r i) (u i))
  rw [Nat.add_comm]
  exact (Nat.add_le_add_left (moves_card A L S (r i) (u i)) 1).trans hcard
end SolvableHyperfinite.Packing
end
end

/- Source module SolvableProof.GridLens -/
section
set_option maxHeartbeats 1400000
noncomputable section

namespace SolvableHyperfinite.Grid

open MetabelianHyperfinite Cut PaletteWord Filter LocalHirschHyperfinite Alphabet
open scoped Classical Pointwise IsMulCommutative

variable {G X Y : Type*} [Group G] [Countable G] [MulAction G X]
  {D H : Subgroup G} [IsMulCommutative D] [IsMulCommutative H]

abbrev Axis (D : Subgroup G) := Fin (abelianRank D)
abbrev Parity (D : Subgroup G) := Axis D → Fin 2
def parity {I : Type*} (c : Coord I) : I → Fin 2 := fun i =>
  ⟨(c i % 2).toNat,by have := Int.emod_lt_of_pos (c i) (by decide : (0 : ℤ) < 2); omega⟩

theorem parity_eq {I : Type*} {c c' : Coord I} (h : parity c = parity c') : SameParity c c' := by
  intro i
  have he : (c i % 2).toNat = (c' i % 2).toNat := congrArg Fin.val (congrFun h i)
  have h₁ := Int.emod_nonneg (c i) (by decide : (2 : ℤ) ≠ 0)
  have h₂ := Int.emod_nonneg (c' i) (by decide : (2 : ℤ) ≠ 0)
  omega

/-- Horizontal steps viewed from each of the finitely many translates. -/
structure Bridge (B : Alphabet D) (S : Finset G) (C : Alphabet H) where
  one : 1 ∈ S
  e : S → D →* H
  conj : ∀ s d, (e s d).val = s.val * d.val * s.val⁻¹
  letters : ∀ s d, d ∈ B.letters → e s d ∈ C.letters

variable {B : Alphabet D} {S : Finset G} {C : Alphabet H}

namespace Bridge
variable (E : Bridge B S C)

def base : S := ⟨1,E.one⟩

theorem word (s : S) {r : ℕ} {d : D} (hd : B.W r d) : C.W r (E.e s d) :=
  word_map (E.e s) (E.letters s) hd

theorem act (s : S) (d : D) (x : X) :
    (E.e s d).val • (s.val • x) = s.val • (d • x) := by
  rw [E.conj,mul_smul,inv_smul_smul,mul_smul]
  rfl

@[simp] theorem base_val : E.base.val = 1 := rfl

@[simp] theorem base_act (d : D) (x : X) :
    (E.e E.base d).val • x = d • x := by simpa using E.act E.base d x

end Bridge

def Compatible (E : Bridge B S C) (K : Subgroup H) (P : Subgroup D) (s : S) :=
  P ≤ K.comap (E.e s) ∧ spanQ (K.comap (E.e s)) ≤ spanQ P

/-- Numerical choices at one time. k counts the possible positions of a
path through the old exclusion set. The construction uses no radius N yet. -/
structure Lens (E : Bridge B S C) (K : Subgroup H) (t b : ℕ) where
  φ : H →* MCoord (Axis D)
  kill : ∀ h ∈ K, φ h = 1
  margin : ℕ
  gap : ℕ
  side : ℕ
  width : 2*margin + gap < side
  small : ∀ h, C.W (B.count b + 2) h → ∀ i, |(φ h).toAdd i| ≤ (margin : ℤ)
  medium : ∀ h, C.W (1+b+1+1) h → ∀ i, |(φ h).toAdd i| ≤ (gap : ℤ)
  bound : ℕ
  back : ∀ s P, P ∈ B.possibilities t → Compatible E K P s →
    ∀ d, (∀ i, |(φ (E.e s d)).toAdd i| ≤ ((side+2*margin : ℕ) : ℤ)) →
    ∃ a, B.W bound a ∧ proj P a = proj P d

theorem bound_coord {I : Type*} [Fintype I] (C : Alphabet H)
    (φ : H →* MCoord I) (r : ℕ) :
    ∃ m : ℕ, ∀ h, C.W r h → ∀ i, |(φ h).toAdd i| ≤ (m : ℤ) := by
  let f := fun z : H × I => ((φ z.1).toAdd z.2).natAbs
  refine ⟨((C.F r) ×ˢ Finset.univ).sup f,fun h hh i => ?_⟩
  have ht := Finset.le_sup (f := f) (show (h,i) ∈ (C.F r) ×ˢ Finset.univ from
    Finset.mem_product.mpr ⟨C.mem.mpr hh,Finset.mem_univ i⟩)
  rw [← Int.natCast_natAbs]
  exact_mod_cast ht

theorem have_lens [Group.FG D] [Group.FG H] (E : Bridge B S C) (K : Subgroup H) (t b : ℕ) :
    Nonempty (Lens E K t b) := by
  obtain ⟨φ,hk,ht⟩ := exists_multiplicative_coordinates E.e K
  obtain ⟨m,hm⟩ := bound_coord C φ (B.count b + 2)
  obtain ⟨g,hg⟩ := bound_coord C φ (1+b+1+1)
  let p := 2*m+g+1
  let I := ↥S × ↥(B.possibilities t)
  let ok (i : I) (n : ℕ) := Compatible E K i.2.val i.1 → ∀ d,
    (∀ j, |(φ (E.e i.1 d)).toAdd j| ≤ ((p+2*m : ℕ) : ℤ)) →
      ∃ a, B.W n a ∧ proj i.2.val a = proj i.2.val d
  have hi (i : I) : ∃ n, ∀ l ≥ n, ok i l := by
    by_cases h : Compatible E K i.2.val i.1
    · let P := i.2.val
      let s := i.1
      have hKill (d : D) (hd : d ∈ P) : φ (E.e s d) = 1 := hk _ (h.1 hd)
      have hTor (d : D) (hd : φ (E.e s d) = 1) : ∃ n : ℕ, 0 < n ∧ d^n ∈ P := by
        obtain ⟨r,hr,hr'⟩ := ht s d hd
        obtain ⟨a,ha,ha'⟩ := spanQ_le.mp h.2 (d^r) (show E.e s (d^r) ∈ K by rwa [map_pow])
        exact ⟨r*a,Nat.mul_pos hr ha,by rwa [pow_mul]⟩
      obtain ⟨n,hn⟩ := inverse_bound B.inv B.gen (φ.comp (E.e s)) P hKill hTor (p+2*m)
      refine ⟨n,fun l hl _ d hd => ?_⟩
      obtain ⟨a,ha,ha'⟩ := hn d hd
      refine ⟨a,B.mono hl ha,?_⟩
      have hx : proj P (d/a) = 1 := (QuotientGroup.eq_one_iff _).mpr ha'
      rw [map_div,div_eq_one] at hx
      exact hx.symm
    · exact ⟨0,fun _ _ he => (h he).elim⟩
  obtain ⟨n,hn⟩ := uniformize _ hi
  exact ⟨⟨φ,hk,m,g,p,Nat.lt_succ_self _,hm,hg,n,fun s P hP =>
    hn (s,⟨P,hP⟩) n le_rfl⟩⟩

namespace Lens
variable {E : Bridge B S C} {K : Subgroup H} {t b : ℕ} (L : Lens E K t b)

abbrev ψ (s : S) : D →* MCoord (Axis D) := L.φ.comp (E.e s)
def next := max b (S.card * (L.bound + (1+b+1)) + 2 * (1+b))
def need := 2 * (L.next + (1+b+1)) + L.bound + B.count b + 6

theorem plus_bound {P : Subgroup D} (hP : P ∈ B.possibilities t)
    (h : Compatible E K P E.base)
    {z : H} {c : Coord (Axis D)} (hc : InCube L.side 0 c (L.φ z).toAdd)
    {A : X → Prop} {x : X} (g : D)
    (hp : Plus B A (B.count b) L.side (L.ψ E.base) c
      (((L.ψ E.base) g).toAdd + (L.φ z).toAdd) (g • x)) :
    ∃ e, B.W L.bound e ∧ proj P e = proj P g := by
  have hsmall (d : D) (hd : B.W (B.count b+2) d) := L.small _ (E.word E.base hd)
  obtain ⟨d,hd,he⟩ := hp.near
  have hi := cube_extend (ψ := L.ψ E.base) (B := B) (k := B.count b)
    ⟨d,B.mono (by omega) hd,he⟩ hsmall
  have hh : InCube L.side L.margin c (L.φ z).toAdd := by
    intro i
    have hl := hc i
    omega
  have hf := close_of_sameCube hi hh
  apply L.back E.base _ hP h g
  intro i
  simpa only [Pi.add_apply,add_sub_cancel_right,ψ,MonoidHom.comp_apply] using hf i

end Lens
end SolvableHyperfinite.Grid
end
end

/- Source module SolvableProof.GridPaint -/
section
set_option maxHeartbeats 1000000
noncomputable section

namespace SolvableHyperfinite.Grid
open MetabelianHyperfinite PaletteWord LocalHirschHyperfinite Alphabet Filter
open scoped Classical Pointwise IsMulCommutative

variable {G X Y : Type*} [Group G] [Countable G] [MulAction G X]
  {D : Subgroup G} [IsMulCommutative D]
  {B : Alphabet D} {f : X → Y} {S L : Finset G}

/-- One exceptional family. The move is used only on the indicated support. -/
structure Patch (f : X → Y) (S L : Finset G) where
  supp : X → Prop
  rep : X → G
  sr : Reads G f supp
  rr : Reads G f rep
  inList : ∀ x, supp x → rep x ∈ L
  same : ∀ x s, s ∈ S → supp x → supp (s • x) →
    f (rep x • x) = f (rep (s • x) • s • x)

namespace Patch

def empty (f : X → Y) (S L : Finset G) : Patch f S L where
  supp := fun _ => False
  rep := fun _ => 1
  sr := reads_const _ _ _
  rr := reads_const _ _ _
  inList := fun _ h => h.elim
  same := fun _ _ _ h => h.elim

variable (p : Patch f S L)

def shadow (x : X) := ∃ s : S, p.supp (s.val • x)

theorem shadow_r : Reads G f p.shadow :=
  reads_ex (u := fun x (s : S) => p.supp (s.val • x)) (fun s => p.sr.move s.val)

def widen {L' : Finset G} (h : L ⊆ L') : Patch f S L' :=
  {p with inList := fun x hx => h (p.inList x hx)}

def add (q : Patch f S L) (h₁ : 1 ∈ S) (hi : ∀ g ∈ S, g⁻¹ ∈ S)
    (ha : ∀ x, q.supp x → ¬ p.shadow x) : Patch f S L where
  supp := fun x => p.supp x ∨ q.supp x
  rep := fun x => if p.supp x then p.rep x else q.rep x
  sr := p.sr.prop q.sr Or
  rr := Reads.by_cases p.sr p.rr q.rr
  inList := by
    intro x hx
    by_cases h : p.supp x
    · simpa only [if_pos h] using p.inList x h
    · simpa only [if_neg h] using q.inList x (hx.resolve_left h)
  same := by
    have dis (x : X) (h : q.supp x) : ¬ p.supp x :=
      fun he => ha x h ⟨⟨1,h₁⟩,by simpa using he⟩
    rintro x s hs (hx|hx) (hy|hy)
    · simpa only [if_pos hx,if_pos hy] using p.same x s hs hx hy
    · exact (ha _ hy ⟨⟨s⁻¹,hi s hs⟩,by simpa using hx⟩).elim
    · exact (ha _ hx ⟨⟨s,hs⟩,hy⟩).elim
    · simpa only [if_neg (dis _ hx),if_neg (dis _ hy)] using q.same x s hs hx hy

/-- Selecting a representative from finite witnesses is a local operation. -/
theorem of_choices {I : Type*} [Finite I] [Nonempty I] (a : I → G)
    (hL : ∀ i, a i ∈ L) (V : X → I → Prop)
    (hv : ∀ i, Reads G f (fun x => V x i))
    (hs : ∀ x s, s ∈ S → ∀ i j, V x i → V (s • x) j →
      f (a i • x) = f (a j • s • x)) :
    ∃ q : Patch f S L, ∀ x, q.supp x ↔ ∃ i, V x i := by
  have hV := reads_ex hv
  obtain ⟨u,hu,hw⟩ := reads_choose (p := fun x i => (∃ j, V x j) → V x i)
    (fun i => hV.prop (hv i) (fun b c => b → c)) (by
      intro x
      by_cases h : ∃ i, V x i
      · exact ⟨h.choose,fun _ => h.choose_spec⟩
      · exact ⟨Classical.arbitrary I,fun he => (h he).elim⟩)
  exact ⟨⟨fun x => ∃ i, V x i,fun x => a (u x),hV,hu.comp a,fun x _ => hL _,
    fun x s h hx hy => hs x s h _ _ (hw x hx) (hw _ hy)⟩,fun _ => Iff.rfl⟩

end Patch

abbrev Paint (D : Subgroup G) (f : X → Y) (S L : Finset G) := Parity D → Patch f S L

namespace Paint

def clear (P : Paint D f S L) (x : X) : Prop := ∀ β, ¬ (P β).supp x

theorem clear_r (P : Paint D f S L) : Reads G f (clear P) :=
  (reads_pi (u := fun x β => (P β).supp x) (fun β => (P β).sr)).comp
    (fun t => ∀ β, ¬ t β)

def Extends (p q : Paint D f S L) : Prop := ∀ β x, (p β).supp x → (q β).supp x

theorem Extends.trans {p q r : Paint D f S L} (h : Extends p q) (h' : Extends q r) :
    Extends p r := fun β x hx => h' β x (h β x hx)

theorem Extends.clear {p q : Paint D f S L} (h : Extends p q) (x : X) (hx : clear q x) :
    clear p x := fun β hp => hx β (h β x hp)

def Bounded (p : Paint D f S L) (B : Alphabet D) (P : Subgroup D)
    (x : X) (r b : ℕ) : Prop :=
  ∀ β, (B.meter P).boundComp (B.window P r x (p β).shadow) 1 b

theorem Bounded.mono {p : Paint D f S L} {P : Subgroup D} {x : X} {r b b' : ℕ}
    (h : Bounded p B P x r b) (hb : b ≤ b') : Bounded p B P x r b' :=
  fun β => (B.meter P).boundComp_mono (fun _ h => h) le_rfl hb (h β)

/-- All estimates are tested at an anchor, using only the two lists of
periods at its own stage. -/
def Good (B : Alphabet D) (f : X → Y) (t t' : ℕ) (h V : Finset G) (x : X) :=
  spanQ (B.K f t' h x) ≤ spanQ (B.K f t V x)

def Safe (p : Paint D f S L) (B : Alphabet D) (t t' : ℕ)
    (h : Finset G) (r b : ℕ) :=
  ∀ᶠ V : Finset G in atTop, ∀ x, Good B f t t' h V x →
    Bounded p B (B.K f t V x) x r b

theorem safe_empty (D : Subgroup G) [IsMulCommutative D]
    (f : X → Y) (S L : Finset G) (B : Alphabet D) (t t' : ℕ) (h : Finset G) (r b : ℕ) :
    Safe (fun _ => Patch.empty f S L) B t t' h r b := by
  refine Eventually.of_forall fun _ _ _ β u v e => ?_
  obtain ⟨d,_,_,s,hs⟩ := e.1
  exact False.elim hs

end Paint
end SolvableHyperfinite.Grid
end
end

/- Source module SolvableProof.GridView -/
section
set_option maxHeartbeats 1250000
noncomputable section
namespace SolvableHyperfinite.Grid
open MetabelianHyperfinite Cut PaletteWord Filter LocalHirschHyperfinite Alphabet Paint
open scoped Classical Pointwise IsMulCommutative

variable {G X Y : Type*} [Group G] [Countable G] [MulAction G X]
  {D H : Subgroup G} [IsMulCommutative D] [IsMulCommutative H]
  {B : Alphabet D} {S : Finset G} {C : Alphabet H}
  {E : Bridge B S C} {K : Subgroup H} {N t b : ℕ} {f : X → Y} {eligible : X → Prop}

/-- A time consists of centers with one subgroup and two prescribed colors.
Only the comparisons below are used when processing the time. -/
structure View (E : Bridge B S C) (K : Subgroup H) (N : ℕ)
    (f : X → Y) (eligible : X → Prop) where
  Z : X → Prop
  code : X → ℕ
  zr : Reads G f Z
  cr : Reads G f code
  er : Reads G f eligible
  detects : ∀ z w, code z = code w → f z = f w
  cross : ∀ x (s s' : S), eligible (s.val • x) →
    ∀ r ≤ N, ∀ d, B.W r d → ∀ a a' : H, C.W (2*N) a → C.W (2*N) a' →
    ∀ z z', Z z → Z z' → a.val • z = s.val • x →
    a'.val • z' = s'.val • (d • x) →
    code z = code z' ∧ ∃ v, C.W (r+1) v ∧ a'⁻¹*v*a ∈ K
  same : ∀ x (s : S) d, B.W N d → ∀ a a' : H, C.W (2*N) a → C.W (2*N) a' →
    ∀ z z', Z z → Z z' → a.val • z = s.val • x →
    a'.val • z' = s.val • (d • x) → code z = code z' → a'⁻¹*E.e s d*a ∈ K

namespace View

variable (V : View E K N f eligible)

/-- Local agreement of the period subgroups along all relevant translates. -/
def Valid (t t' : ℕ) (h : Finset G) (r : ℕ) :=
  ∀ᶠ W : Finset G in atTop, ∀ x, Good B f t t' h W x →
    ∀ (s : S) d, B.W r d → ∀ a, C.W (2*N) a →
    ∀ z, V.Z z → a.val • z = s.val • d • x → Compatible E K (B.K f t W x) s

def centered (x : X) := ∃ a, C.W N a ∧ ∃ z, V.Z z ∧ a.val • z = x

variable (L : Lens E K t b) (A : X → Prop)

def occurrence (β : Parity D) (x : X) (a : H) (c : Coord (Axis D)) : Prop :=
  let z := a.val⁻¹ • x
  C.W (2*N) a ∧ V.Z z ∧ eligible x ∧ parity c = β ∧
    Wall B A (B.count b) L.side (L.ψ E.base) c (L.φ a).toAdd x

def present (β : Parity D) (x : X) := ∃ a c, V.occurrence L A β x a c

def ticket (β : Parity D) (x : X) (a : H) :=
  V.Z (a.val⁻¹ • x) ∧ eligible x ∧ ∃ c, parity c = β ∧
    Wall B A (B.count b) L.side (L.ψ E.base) c (L.φ a).toAdd x

theorem ticket_r (hA : Reads G f A) (β : Parity D) (a : H) :
    Reads G f (fun x => V.ticket L A β x a) :=
  (V.zr.move a.val⁻¹).prop (V.er.prop
    ((reads_wall B (B.count b) L.side (L.ψ E.base) hA).comp
      (fun wall => ∃ c, parity c = β ∧ wall c (L.φ a).toAdd)) And) And

theorem present_iff (β : Parity D) (x : X) :
    V.present L A β x ↔ ∃ a : C.F (2*N), V.ticket L A β x a.val := by
  constructor
  · rintro ⟨a,c,ha,hz,he,hc,hw⟩
    exact ⟨⟨a,C.mem.mpr ha⟩,hz,he,c,hc,hw⟩
  · rintro ⟨a,hz,he,c,hc,hw⟩
    exact ⟨a.val,c,C.mem.mp a.property,hz,he,hc,hw⟩

theorem avoid {β : Parity D} {x : X} (h : V.present L A β x) : ¬ A x := by
  obtain ⟨a,c,_,_,_,_,hw⟩ := h
  exact hw.1

theorem patch {F : Finset G} (hF : ∀ a, C.W (2*N) a → a.val ∈ F)
    (hA : Reads G f A) (β : Parity D) :
    ∃ q : Patch f S F, ∀ x, q.supp x ↔ V.present L A β x := by
  haveI : Nonempty ↥(C.F (2*N)) := ⟨⟨1,C.mem.mpr (word_one _ _)⟩⟩
  let a (d : C.F (2*N)) := d.val.val⁻¹
  let W (x : X) (d : C.F (2*N)) := V.ticket L A β x d.val
  have he (x : X) (s : G) (hs : s ∈ S) (d e : C.F (2*N)) (hd : W x d)
      (he : W (s • x) e) : f (a d • x) = f (a e • s • x) := by
    have h := V.cross x E.base ⟨s,hs⟩ (by simpa using hd.2.1)
      0 (Nat.zero_le _) 1 (word_one _ _) d.val e.val (C.mem.mp d.property)
      (C.mem.mp e.property) _ _ hd.1 he.1 (by simp) (by simp)
    exact V.detects _ _ h.1
  obtain ⟨q,hq⟩ := Patch.of_choices a (fun d => hF d.val⁻¹ (C.inverse (C.mem.mp d.property)))
    W (fun i => V.ticket_r L A hA β i.val) he
  exact ⟨q,fun x => (hq x).trans (V.present_iff L A β x).symm⟩

theorem occurrence_r (hA : Reads G f A) (β : Parity D) (a : H) :
    Reads G f (fun x => (V.code (a.val⁻¹ • x), V.occurrence L A β x a)) := by
  have hr := (V.cr.move a.val⁻¹).pair (((V.zr.move a.val⁻¹).pair V.er).pair
    (reads_wall B (B.count b) L.side (L.ψ E.base) hA))
  exact hr.comp (fun d => (d.1,fun c => C.W (2*N) a ∧ d.2.1.1 ∧ d.2.1.2 ∧
    parity c = β ∧ d.2.2 c (L.φ a).toAdd))

theorem at_cube {β : Parity D} {x : X} {a : H} {c : Coord (Axis D)}
    (h : V.occurrence L A β x a c) : InCube L.side L.margin c (L.φ a).toAdd :=
  cube_extend h.2.2.2.2.near (fun d hd => L.small _ (E.word E.base hd))

end View
end SolvableHyperfinite.Grid
end
end

/- Source module SolvableProof.GridShadow -/
section
set_option maxHeartbeats 1400000
noncomputable section
namespace SolvableHyperfinite.Grid
open MetabelianHyperfinite Cut PaletteWord Filter LocalHirschHyperfinite Alphabet Paint
open scoped Classical Pointwise IsMulCommutative

variable {G X Y : Type*} [Group G] [Countable G] [MulAction G X]
  {D H : Subgroup G} [IsMulCommutative D] [IsMulCommutative H]
  {B : Alphabet D} {S : Finset G} {C : Alphabet H}
  {E : Bridge B S C} {K : Subgroup H} {N t b : ℕ} {f : X → Y} {eligible : X → Prop}


open Set

theorem bound_tagged {Q I J : Type*} [MeasurableSpace Q] [Fintype J] [Nonempty J]
    (D : BorelNear Q) {A : Set Q} (tag : I → J → Q → Prop)
    (covered : ∀ x ∈ A, ∃ i j, tag i j x)
    {R N B : ℕ}
    (hN : 2 * (Fintype.card J * (B + R) + R) ≤ N)
    (hSep : ∀ ⦃x y i i' j j'⦄,
      tag i j x → tag i' j' y → D.near R x y → i = i')
    (hLocal : ∀ ⦃x y i j⦄,
      tag i j x → tag i j y → D.near N x y → D.near B x y) :
    D.boundComp A R (Fintype.card J * (B + R)) := by
  have hExists (x : A) : ∃ ij : I × J, tag ij.1 ij.2 (x : Q) := by
    obtain ⟨i,j,hij⟩ := covered _ x.property
    exact ⟨(i,j),hij⟩
  let code (x : A) := (hExists x).choose
  have hCode (x : A) : tag (code x).1 (code x).2 (x : Q) := (hExists x).choose_spec
  let label (x : Q) : J := if hx : x ∈ A then (code ⟨x, hx⟩).2 else Classical.choice (inferInstance : Nonempty J)
  have hLabel (x : A) : label (x : Q) = (code x).2 := by
    simp only [label, dif_pos x.property, Subtype.coe_eta]
  intro x y hxy
  have hx := D.comp_start hxy
  let i := (code ⟨x, hx⟩).1
  let U : Set Q := {w | ∃ hw : w ∈ A, (code ⟨w, hw⟩).1 = i}
  have hSame : D.comp R U x y := by
    rcases hxy with ⟨_, hh⟩
    induction hh with
    | refl => exact D.comp_refl ⟨hx, rfl⟩
    | @tail a b _ e ih =>
        obtain ⟨ha, hei⟩ := D.comp_end ih
        have h := hSep (hCode ⟨a, ha⟩) (hCode ⟨b, e.2.1⟩) e.2.2
        exact D.comp_trans ih (D.comp_single (D.comp_end ih) ⟨e.2.1, h.symm.trans hei⟩ e.2.2)
  refine D.boundComp_of_local_label_diameters label hN ?_ hSame
  rintro a b ⟨ha, hea⟩ ⟨hb, heb⟩ heq hab
  have hLab : (code ⟨a, ha⟩).2 = (code ⟨b, hb⟩).2 :=
    (hLabel ⟨a, ha⟩).symm.trans (heq.trans (hLabel ⟨b, hb⟩))
  have hca : tag i (code ⟨a, ha⟩).2 a := by
    rw [← hea]
    exact hCode ⟨a, ha⟩
  have hcb : tag i (code ⟨a, ha⟩).2 b := by
    rw [hLab, ← heb]
    exact hCode ⟨b, hb⟩
  exact hLocal hca hcb hab


theorem diff_of_kill {I : Type*} (φ : H →* MCoord I) (hk : ∀ a ∈ K, φ a = 1)
    {a b v : H} (h : b⁻¹*v*a ∈ K) :
    (φ b).toAdd - (φ a).toAdd = (φ v).toAdd := by
  have hh := congrArg Multiplicative.toAdd (hk _ h)
  rw [mcoord_mul,mcoord_mul,mcoord_inv] at hh
  change -(φ b).toAdd + (φ v).toAdd + (φ a).toAdd = 0 at hh
  have he := (neg_add_eq_zero.mp (show -(φ b).toAdd + ((φ v).toAdd + (φ a).toAdd) = 0 by
    rw [← add_assoc]; exact hh))
  rw [sub_eq_iff_eq_add]
  exact he

namespace View
variable (V : View E K N f eligible) (L : Lens E K t b) (A : X → Prop)

def description (β : Parity D) (s : S) (a : H) (y : X) :=
  (V.code (a.val⁻¹ • s.val • y), V.occurrence L A β (s.val • y) a)

def tag (β : Parity D) (P : Subgroup D) (r : ℕ) (x : X)
    (i : ℕ × Coord (Axis D)) (s : S) (u : D ⧸ P) : Prop :=
  ∃ d, B.W r d ∧ proj P d = u ∧ ∃ a,
    V.occurrence L A β (s.val • d • x) a i.2 ∧
    V.code (a.val⁻¹ • s.val • d • x) = i.1

def Copies (β : Parity D) (P : Subgroup D) (r : ℕ) (x : X) :=
  ∀ s a, C.W (2*N) a → B.Flat P (r+N) x (V.description L A β s a)

theorem copies (β : Parity D) (r : ℕ) (hA : Reads G f A) :
    ∀ᶠ W : Finset G in atTop, ∀ x, V.Copies L A β (B.K f t W x) r x := by
  have hd : ∀ᶠ W : Finset G in atTop, ∀ s : S, ∀ a ∈ C.F (2*N), ∀ x,
      B.Flat (B.K f t W x) (r+N) x (V.description L A β s a) := by
    apply eventually_all.mpr
    intro s
    apply (eventually_all_finset _).mpr
    intro a _
    exact B.flat ((V.occurrence_r L A hA β a).move s.val) t _
  filter_upwards [hd] with W hW x s a ha
  exact hW s a (C.mem.mpr ha) x

variable {V L A} {β : Parity D} {P : Subgroup D} {r : ℕ} {x : X}
  {i j : ℕ × Coord (Axis D)} {s s' : S} {u v : D ⧸ P}

theorem replace_offset (hf : V.Copies L A β P r x) (ht : V.tag L A β P r x i s u)
    {e : D} (he : B.W (r+N) e) (heq : proj P e = u) :
    ∃ a, V.occurrence L A β (s.val • e • x) a i.2 ∧
      V.code (a.val⁻¹ • s.val • e • x) = i.1 := by
  obtain ⟨d,hd,hde,a,ha,hc⟩ := ht
  have h := hf s a ha.1 d e (B.mono (by omega) hd) he (hde.trans heq.symm)
  obtain ⟨hh,hh'⟩ := Prod.mk.inj h
  exact ⟨a,(congrFun hh' i.2).mp ha,hh.symm.trans hc⟩

theorem tag_eq (hf : V.Copies L A β P r x)
    (ht : V.tag L A β P r x i s u) (ht' : V.tag L A β P r x j s' v)
    (hn : 1+b+1 ≤ N) (huv : (B.meter P).near (1+b+1) u v) : i = j := by
  obtain ⟨d,hd,rfl,a,ha,hc⟩ := ht
  obtain ⟨w,hw,rfl⟩ := B.near_iff.mp huv
  obtain ⟨a',ha',hc'⟩ := replace_offset hf ht' (B.mono (by omega) (word_mul hw hd))
    (map_mul _ _ _)
  obtain ⟨he,v,hv,hk⟩ := V.cross (d • x) s s' ha.2.2.1 _ hn w hw a a'
    ha.1 ha'.1 _ _ ha.2.1 ha'.2.1 (smul_inv_smul _ _) (by rw [smul_inv_smul,mul_smul])
  refine Prod.ext (hc.symm.trans (he.trans hc')) ?_
  apply cube_eq_of_close_of_sameParity L.width (V.at_cube L A ha) (V.at_cube L A ha')
    (parity_eq (ha.2.2.2.1.trans ha'.2.2.2.1.symm))
  apply close_symm
  intro l
  change |((L.φ a').toAdd - (L.φ a).toAdd) l| ≤ _
  rw [diff_of_kill L.φ L.kill hk]
  exact L.medium v hv l

theorem tag_close (hf : V.Copies L A β P r x)
    (ht : V.tag L A β P r x i s u) (ht' : V.tag L A β P r x i s v)
    (hP : P ∈ B.possibilities t)
    (hco : ∀ d, B.W r d → ∀ a, C.W (2*N) a →
      ∀ z, V.Z z → a.val • z = s.val • d • x → Compatible E K P s)
    (huv : (B.meter P).near N u v) : (B.meter P).near L.bound u v := by
  obtain ⟨d,hd,rfl,a,ha,hc⟩ := ht
  obtain ⟨w,hw,rfl⟩ := B.near_iff.mp huv
  obtain ⟨a',ha',hc'⟩ := replace_offset hf ht' (B.mono (by omega) (word_mul hw hd))
    (map_mul _ _ _)
  have hk := V.same (d • x) s w hw a a' ha.1 ha'.1 _ _ ha.2.1 ha'.2.1
    (smul_inv_smul _ _) (by rw [smul_inv_smul,mul_smul]) (hc.trans hc'.symm)
  have he := diff_of_kill L.φ L.kill hk
  have hh := close_of_sameCube (V.at_cube L A ha') (V.at_cube L A ha)
  have hco' := hco d hd a ha.1 _ ha.2.1 (smul_inv_smul _ _)
  obtain ⟨u,hu,hue⟩ := L.back s P hP hco' w (fun k => by rw [← he]; exact hh k)
  exact B.near_iff.mpr ⟨u,hu,by rw [hue]⟩

end View
end SolvableHyperfinite.Grid
end
end

/- Source module SolvableProof.GridBarrier -/
section
set_option maxHeartbeats 1400000
noncomputable section
namespace SolvableHyperfinite.Grid
open MetabelianHyperfinite Cut PaletteWord Filter LocalHirschHyperfinite Alphabet Paint
open scoped Classical Pointwise IsMulCommutative

variable {G X Y : Type*} [Group G] [Countable G] [MulAction G X]
  {D H : Subgroup G} [IsMulCommutative D] [IsMulCommutative H]
  {B : Alphabet D} {S : Finset G} {C : Alphabet H}
  {E : Bridge B S C} {K : Subgroup H} {N t b : ℕ} {f : X → Y} {eligible : X → Prop}


variable {F : Finset G} {R M t' : ℕ} {h : Finset G}

/-- A barrier applies to any further local thinning of the remaining domain.
This makes the guarantee persist under all later cuts. -/
def Barrier (B : Alphabet D) (t t' : ℕ) (h : Finset G) (R M : ℕ)
    (p : Paint D f S F) (eligible marked : X → Prop) :=
  ∀ Y : X → Prop, Reads G f Y → (∀ x, Y x → clear p x) →
  ∀ᶠ W : Finset G in atTop, ∀ x, Good B f t t' h W x →
    ∀ a, B.W R a → marked (a • x) →
    (∀ g, B.W (M+1) g → Y (g • a • x) → eligible (g • a • x)) →
    ∀ v, (B.meter (B.K f t W x)).comp 1 (B.window (B.K f t W x) R x Y)
      (proj _ a) v → (B.meter (B.K f t W x)).near M (proj _ a) v

namespace Barrier
variable {p q : Paint D f S F} {z z' : X → Prop}

theorem mono {M' : ℕ} (hz : Barrier B t t' h R M p eligible z)
    (hM : M ≤ M') (hp : Extends p q) : Barrier B t t' h R M' q eligible z := by
  intro Y hY hy
  filter_upwards [hz Y hY (fun x hx => hp.clear x (hy x hx))] with W hW x hg a ha hm he v hv
  exact (B.meter _).mono hM
    (hW x hg a ha hm (fun g hw => he g (B.mono (by omega) hw)) v hv)

theorem union (hz : Barrier B t t' h R M p eligible z)
    (hz' : Barrier B t t' h R M p eligible z') :
    Barrier B t t' h R M p eligible (fun x => z x ∨ z' x) := by
  intro Y hY hy
  filter_upwards [hz Y hY hy,hz' Y hY hy] with W hv hw x hg a ha hm
  exact hm.elim (hv x hg a ha) (hw x hg a ha)

theorem cover {U : X → Prop} (hz : Barrier B t t' h R M p eligible z)
    (hU : ∀ x, U x → z x) : Barrier B t t' h R M p eligible U := by
  intro Y hY hy
  filter_upwards [hz Y hY hy] with W hv x hg a ha hm
  exact hv x hg a ha (hU _ hm)

end Barrier

namespace View

variable (V : View E K N f eligible) (L : Lens E K t b)
  {p q : Paint D f S F}

def Adds (p q : Paint D f S F) :=
  ∀ β x, (q β).supp x ↔ (p β).supp x ∨ V.present L (p β).shadow β x

theorem adds (hi : ∀ s ∈ S, s⁻¹ ∈ S) (hF : ∀ a, C.W (2*N) a → a.val ∈ F)
    (p : Paint D f S F) : ∃ q, V.Adds L p q := by
  choose w hw using fun β => V.patch L _ hF (p β).shadow_r β
  refine ⟨fun β => (p β).add (w β) E.one hi (fun x hx =>
    V.avoid L _ ((hw β x).mp hx)),?_⟩
  exact fun β x => or_congr Iff.rfl (hw β x)

theorem safe (hn : L.need ≤ N) (hc : V.Valid t t' h (2*R)) (ha : V.Adds L p q)
    (hp : Safe p B t t' h (2*R) b) :
    Safe q B t t' h (2*R) L.next := by
  haveI : Nonempty ↥S := ⟨E.base⟩
  have copies' := eventually_all.mpr (fun β =>
    V.copies L (p β).shadow β (2*R) (p β).shadow_r)
  filter_upwards [hp,hc,copies'] with W hw hw' hh x hg β
  let P := B.K f t W x
  let M := B.meter P
  let A := (p β).shadow
  let new := fun y : X => ∃ s : S, V.present L A β (s.val • y)
  have hu : B.window P (2*R) x (q β).shadow ⊆
      B.window P (2*R) x A ∪ B.window P (2*R) x new := by
    rintro u ⟨d,hd,e,s,hs⟩
    rcases (ha β _).mp hs with h|h
    · exact Or.inl ⟨d,hd,e,s,h⟩
    · exact Or.inr ⟨d,hd,e,s,h⟩
  have hlen : 2 * (Fintype.card ↥S * (L.bound + (1+b+1)) + (1+b+1)) ≤ N := by
    rw [Fintype.card_coe]
    unfold Lens.need Lens.next at hn
    omega
  have hf := hh β x
  have hnew : M.boundComp (B.window P (2*R) x new) (1+b+1) (S.card*(L.bound+(1+b+1))) := by
    rw [← Fintype.card_coe S]
    refine bound_tagged M (V.tag L A β P (2*R) x) ?_ hlen ?_ ?_
    · rintro u ⟨d,hd,he,s,a,c,hac⟩
      exact ⟨⟨_,c⟩,s,d,hd,he,a,hac,rfl⟩
    · intro u v i j s s' hu hv hd
      exact tag_eq hf hu hv (by omega) hd
    · intro u v i s hu hv hd
      exact tag_close hf hu hv (B.k_mem f t W x) (hw' x hg s) hd
  exact M.boundComp_mono hu le_rfl le_rfl (M.boundComp_union_of_added (hw x hg β) hnew)

theorem barrier (hn : L.need ≤ N) (hR : N ≤ R) (hc : V.Valid t t' h (2*R))
    (ha : V.Adds L p q) (hp : Safe p B t t' h (2*R) b) :
    Barrier B t t' h R L.bound q eligible V.centered := by
  intro Y hY hy
  have hflat := eventually_all.mpr (fun β =>
    B.flat ((p β).shadow_r.pair (reads_plus B (B.count b) L.side (L.ψ E.base)
      (p β).shadow_r)) t (2*R))
  filter_upwards [hp,hc,hflat,B.flat hY t (2*R)] with W hw hw' hh hfy x hg a ha' hz he v hv
  obtain ⟨u,hu,z,hz,huz⟩ := hz
  let P := B.K f t W x
  let c := cubeOf L.side (L.φ u).toAdd
  let β := parity c
  have hcomp := hw' x hg E.base a (B.mono (by omega) ha') u (C.mono (by omega) hu)
    z hz (by simpa using huz)
  have hkill (d : D) (hd : d ∈ P) : L.ψ E.base d = 1 := L.kill _ (hcomp.1 hd)
  have hwidth := L.width
  have hcube : InCube L.side 0 c (L.φ u).toAdd := inCube_cubeOf (by omega) _
  have hr : R + L.bound + 1 + (B.count b + 1) ≤ 2*R := by unfold Lens.need at hn; omega
  refine trap_window (A := (p β).shadow) (k := B.count b) ha' hr hkill hcube
    (fun d e hd he h => (Prod.mk.inj (hh β x d e hd he h)).1)
    (fun d e hd he h => (Prod.mk.inj (hh β x d e hd he h)).2)
    (hfy x) (hw x hg β) le_rfl ?_ (L.plus_bound (B.k_mem _ _ _ _) hcomp hcube) hv
  intro g hg' hY' hwall
  let w := E.e E.base g * u
  have hnear : C.W (2*N) w := C.mono (by unfold Lens.need at hn; omega)
    (word_mul (E.word E.base hg') hu)
  have heq : w.val • z = g • a • x := by
    simp only [w,Subgroup.coe_mul,mul_smul,huz,Bridge.base_act]
  have hz' : V.Z (w.val⁻¹ • g • a • x) := by rw [← heq,inv_smul_smul]; exact hz
  apply hy _ hY' β
  apply (ha β _).mpr
  right
  refine ⟨w,c,hnear,hz',he g hg' hY',rfl,?_⟩
  unfold w
  rw [mcoord_mul]
  exact hwall

end View
end SolvableHyperfinite.Grid
end
end

/- Source module SolvableProof.GridTests -/
section
set_option maxHeartbeats 1400000
noncomputable section
namespace SolvableHyperfinite.Grid
open MetabelianHyperfinite Cut PaletteWord Filter LocalHirschHyperfinite Alphabet Paint
open scoped Classical Pointwise IsMulCommutative

variable {G X Y : Type*} [Group G] [Countable G] [MulAction G X]
  {D H : Subgroup G} [IsMulCommutative D] [IsMulCommutative H]
  {B : Alphabet D} {S : Finset G} {C : Alphabet H}
  {E : Bridge B S C} {K : Subgroup H} {N t b : ℕ} {f : X → Y} {eligible : X → Prop}


def shift {S : Finset G} (s : ↥S × ↥S) := s.2.val * s.1.val⁻¹

def tests (f : X → Y) (S L U : Finset G) (x : X) : Finset (↥S × ↥S) :=
  Finset.univ.filter (fun i => ∃ e ∈ L, Agree f U (shift i • x) (e • x))

theorem test_iff {L U : Finset G} {x : X} {s : ↥S × ↥S} :
    s ∈ tests f S L U x ↔ ∃ e ∈ L, Agree f U (shift s • x) (e • x) := by
  simp only [tests,Finset.mem_filter,Finset.mem_univ,true_and]

theorem tests_r (f : X → Y) (S L U : Finset G) : Reads G f (tests f S L U) := by
  let P := fun (x : X) (i : ↥S × ↥S) (e : L) => Agree f U (shift i • x) (e.val • x)
  have hr := reads_pi (u := fun x i => ∃ e : L, P x i e)
    (fun i => reads_ex (u := fun x e => P x i e) (fun e => reads_agree f U _ _))
  refine reads_lift hr ?_
  intro x y h
  ext i
  simp only [test_iff]
  have hh := iff_of_eq (congrFun h i)
  constructor
  · rintro ⟨e,he,ha⟩
    obtain ⟨v,hv⟩ := hh.mp ⟨⟨e,he⟩,ha⟩
    exact ⟨v.val,v.property,hv⟩
  · rintro ⟨e,he,ha⟩
    obtain ⟨v,hv⟩ := hh.mpr ⟨⟨e,he⟩,ha⟩
    exact ⟨v.val,v.property,hv⟩

def Ready (f : X → Y) (S L U L' U' : Finset G) (x : X) :=
  tests f S L' U' x ⊆ tests f S L U x

theorem ready_r (f : X → Y) (S L U L' U' : Finset G) :
    Reads G f (Ready f S L U L' U') :=
  ((tests_r f S L' U').pair (tests_r f S L U)).comp (fun a => a.1 ⊆ a.2)

theorem ready_of_counts {x : X} {L U L' U' : Finset G} {j : ℕ}
    (hl : L ⊆ L') (hu : U' ⊆ U)
    (h : j ≤ (tests f S L U x).card) (h' : (tests f S L' U' x).card ≤ j) :
    Ready f S L U L' U' x := by
  have hs : tests f S L U x ⊆ tests f S L' U' x := by
    intro s hs
    obtain ⟨e,he,hx⟩ := test_iff.mp hs
    exact test_iff.mpr ⟨e,hl he,hx.mono hu⟩
  exact (Finset.eq_of_subset_of_card_le hs (h'.trans h)).symm.subset

/-- A finite enlargement of the repair list transports a positive test back
along every short horizontal word. -/
theorem enlarge_tests {A : Subgroup G} [A.Normal] (hDA : D ≤ A)
    (B : Alphabet D) (S L : Finset G) (hL : ∀ e ∈ L, e ∈ A) (r : ℕ) :
    ∃ L' : Finset G, (∀ e ∈ L', e ∈ A) ∧ ∀ (s : ↥S × ↥S) (e : G), e ∈ L →
      ∀ d, B.W r d → ((shift s)*d.val*(shift s)⁻¹)⁻¹ * e * d.val ∈ L' := by
  let u := fun t : (↥S × ↥S) × ↥L × ↥(B.F r) =>
    ((shift t.1)*t.2.2.val.val*(shift t.1)⁻¹)⁻¹ * t.2.1.val * t.2.2.val.val
  refine ⟨Finset.univ.image u,?_,?_⟩
  · intro v hv
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hv
    have hd := hDA t.2.2.val.property
    exact A.mul_mem (A.mul_mem (A.inv_mem
      (Subgroup.Normal.conj_mem inferInstance _ hd _)) (hL _ t.2.1.property)) hd
  · intro s e he d hd
    exact Finset.mem_image.mpr ⟨(s,⟨e,he⟩,⟨d,B.mem.mpr hd⟩),Finset.mem_univ _,rfl⟩

theorem transport_tests {L L' : Finset G} {r : ℕ}
    (hL : ∀ (s : ↥S × ↥S) (e : G), e ∈ L →
      ∀ d, B.W r d → ((shift s)*d.val*(shift s)⁻¹)⁻¹ * e * d.val ∈ L')
    (f : X → Y) (U' : Finset G) :
    ∀ᶠ U : Finset G in atTop, ∀ x d, B.W r d → tests f S L U (d • x) ⊆ tests f S L' U' x := by
  have ht : ∀ᶠ U : Finset G in atTop, ∀ s : ↥S × ↥S, ∀ d ∈ B.F r,
      ∀ x y, Agree f U x y →
        Agree f U' (((shift s)*d.val*(shift s)⁻¹)⁻¹ • x) (((shift s)*d.val*(shift s)⁻¹)⁻¹ • y) :=
    eventually_all.mpr (fun _ => (eventually_all_finset _).mpr (fun _ _ => agree_move _ _ _))
  filter_upwards [ht] with U hu x d hd s hs
  obtain ⟨e,he,h⟩ := test_iff.mp hs
  refine test_iff.mpr ⟨_,hL s e he d hd,?_⟩
  have hh := hu s d (B.mem.mpr hd) _ _ h
  have heq : (((shift s)*d.val*(shift s)⁻¹)⁻¹ : G) • (shift s • (d • x)) = shift s • x := by
    change _ • (_ • (d.val • x)) = _
    rw [← mul_smul,← mul_smul]
    simp [mul_assoc]
  rw [heq] at hh
  simpa only [mul_smul] using! hh

end SolvableHyperfinite.Grid
end
end

/- Source module MetabelianProof.CoreLength -/
section
namespace MetabelianHyperfinite
open Set

namespace ProperIntegerLength

private abbrev Letter := ℕ × Bool

private def cost (w : List Letter) : ℕ := (w.map fun a => a.1 + 1).sum

private def letterValue {G : Type*} [Group G] (e : ℕ → G) (a : Letter) : G :=
  if a.2 then (e a.1)⁻¹ else e a.1

private def value {G : Type*} [Group G] (e : ℕ → G) (w : List Letter) : G :=
  (w.map (letterValue e)).prod

private def inverseWord (w : List Letter) : List Letter :=
  (w.map fun a => (a.1, !a.2)).reverse

private theorem cost_inverse (w : List Letter) : cost (inverseWord w) = cost w := by
  simp [cost, inverseWord, List.map_reverse, List.sum_reverse, List.map_map, Function.comp_def]

private theorem value_inverse {G : Type*} [Group G] (e : ℕ → G) (w : List Letter) :
    value e (inverseWord w) = (value e w)⁻¹ := by
  rw [value, value, List.prod_inv_reverse]
  simp only [inverseWord, List.map_reverse, List.map_map]
  congr 3
  funext a
  cases a with
  | mk n b => cases b <;> simp [letterValue]

private def encode : List Letter → List (Option Bool)
  | [] => []
  | a :: w => List.replicate a.1 none ++ some a.2 :: encode w

private def decode (run : ℕ) : List (Option Bool) → List Letter
  | [] => []
  | none :: digits => decode (run+1) digits
  | some b :: digits => (run,b) :: decode 0 digits

private theorem decode_prefix (i run : ℕ) (b : Bool) (digits : List (Option Bool)) :
    decode run (List.replicate i none ++ some b :: digits) =
      (run+i,b) :: decode 0 digits := by
  induction i generalizing run with
  | zero => simp [decode]
  | succ i ih =>
    simp only [List.replicate_succ, List.cons_append, decode, ih]
    congr 2
    omega

private theorem decode_encode (w : List Letter) : decode 0 (encode w) = w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [encode, decode_prefix, ih]

private theorem length_encode (w : List Letter) : (encode w).length = cost w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [encode, List.length_append, List.length_replicate, List.length_cons,
      ih, cost, List.map_cons, List.sum_cons]
    omega

private theorem exists_value {G : Type*} [Group G] (e : ℕ → G)
    (he : Function.Surjective e) (g : G) :
    ∃ n : ℕ, ∃ w : List Letter, value e w = g ∧ cost w ≤ n := by
  obtain ⟨i, rfl⟩ := he g
  exact ⟨i+1, [(i,false)], by simp [value, letterValue], by simp [cost]⟩

private noncomputable def wordLength {G : Type*} [Group G] (e : ℕ → G)
    (he : Function.Surjective e) (g : G) : ℕ := by
  classical
  exact Nat.find (exists_value e he g)

private theorem wordLength_le {G : Type*} [Group G] (e : ℕ → G)
    (he : Function.Surjective e) (g : G) {r : ℕ} :
    wordLength e he g ≤ r ↔ ∃ w : List Letter, value e w = g ∧ cost w ≤ r := by
  classical
  constructor
  · intro h
    obtain ⟨w, hw, hc⟩ := Nat.find_spec (exists_value e he g)
    exact ⟨w, hw, hc.trans h⟩
  · exact Nat.find_min' (exists_value e he g)

private theorem eq_of_padded_eq {A : Type*} {r : ℕ} {u v : List A}
    (hu : u.length ≤ r) (hv : v.length ≤ r)
    (h : ∀ i : Fin r, u[i.val]? = v[i.val]?) : u = v := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < r
  · exact h ⟨i,hi⟩
  · rw [List.getElem?_eq_none (hu.trans (Nat.le_of_not_gt hi)),
      List.getElem?_eq_none (hv.trans (Nat.le_of_not_gt hi))]

/-- Every countable group has a proper integer length with exponential ball
growth. The (i)-th enumerated generator and its inverse have cost (i+1). -/
theorem withInitial {G : Type*} [Group G] [Countable G] (P : Finset G) :
    ∃ L : ProperIntegerLength G, (∀ g ∈ P, L.len g ≤ P.card) ∧
      ∀ r, {g | L.len g ≤ r}.encard ≤ (4 : ℕ∞)^r := by
  classical
  obtain ⟨e₀, he₀⟩ := exists_surjective_nat G
  let b := (Fintype.equivFinOfCardEq (Fintype.card_coe P)).symm
  let e (n : ℕ) : G := if h : n < P.card then (b ⟨n,h⟩).val else e₀ (n-P.card)
  have he : Function.Surjective e := by
    intro g
    obtain ⟨j,rfl⟩ := he₀ g
    exact ⟨j+P.card,by simp [e]⟩
  let ℓ := wordLength e he
  have hmem (g : G) (r : ℕ) : ℓ g ≤ r ↔ ∃ w : List Letter, value e w = g ∧ cost w ≤ r :=
    wordLength_le e he g
  have hcard (r : ℕ) : {g | ℓ g ≤ r}.Finite ∧ {g | ℓ g ≤ r}.encard ≤ (4 : ℕ∞)^r := by
    let Ball := {g : G // ℓ g ≤ r}
    have hw (g : Ball) : ∃ w : List Letter, value e w = g.val ∧ cost w ≤ r :=
      (hmem g.val r).1 g.property
    choose w hwval hwcost using hw
    let f (g : Ball) (i : Fin r) := (encode (w g))[i.val]?
    have hf : Function.Injective f := by
      intro a b hab
      have henc := eq_of_padded_eq
        ((length_encode _).trans_le (hwcost a)) ((length_encode _).trans_le (hwcost b))
        (fun i => congrFun hab i)
      have hwords : w a = w b := (decode_encode _).symm.trans
        ((congrArg (decode 0) henc).trans (decode_encode _))
      exact Subtype.ext ((hwval a).symm.trans ((congrArg (value e) hwords).trans (hwval b)))
    letI : Finite (↑{g : G | ℓ g ≤ r}) := Finite.of_injective f hf
    refine ⟨Set.toFinite _, ?_⟩
    have hN : Nat.card Ball ≤ Nat.card (Fin r → Option (Option Bool)) := Nat.card_le_card_of_injective f hf
    have hT : Nat.card (Fin r → Option (Option Bool)) = 4^r := by
      rw [Nat.card_eq_fintype_card]
      simp
    rw [hT] at hN
    change ENat.card (↑{g : G | ℓ g ≤ r}) ≤ _
    rw [ENat.card_eq_coe_natCard]
    exact_mod_cast hN
  refine ⟨{
    len := ℓ
    len_one := Nat.eq_zero_of_le_zero ((hmem 1 0).2 ⟨[],rfl,le_rfl⟩)
    len_inv := ?_
    len_mul := ?_
    finite_ball := fun r => (hcard r).1
    exponential_ball := ⟨4, by decide, fun r => ?_⟩ }, ?_, fun r => (hcard r).2⟩
  · have inv_le (g : G) : ℓ g⁻¹ ≤ ℓ g := by
      obtain ⟨w, hw, hb⟩ := (hmem g (ℓ g)).1 le_rfl
      exact (hmem g⁻¹ (ℓ g)).2
        ⟨inverseWord w, (value_inverse e w).trans (congrArg Inv.inv hw), (cost_inverse w).trans_le hb⟩
    intro g
    exact le_antisymm (inv_le g) (by simpa only [inv_inv] using inv_le g⁻¹)
  · intro g k
    obtain ⟨u, hu, huc⟩ := (hmem g (ℓ g)).1 le_rfl
    obtain ⟨v, hv, hvc⟩ := (hmem k (ℓ k)).1 le_rfl
    exact (hmem (g*k) (ℓ g + ℓ k)).2
      ⟨u++v, by simpa only [value, List.map_append, List.prod_append] using congrArg₂ (· * ·) hu hv,
        by simpa only [cost, List.map_append, List.sum_append] using Nat.add_le_add huc hvc⟩
  · exact (hcard r).2.trans (by
      change (4 : ℕ∞)^r ≤ 4^(r+1)
      exact pow_le_pow_right₀ (by decide : (1 : ℕ∞) ≤ 4) (Nat.le_succ _))
  · intro g hg
    let i := b.symm ⟨g,hg⟩
    have h : e i.val = g := by
      rw [show e i.val = (b i).val from dif_pos i.isLt]
      simp [i]
    exact (hmem g P.card).mpr ⟨[(i.val,false)], by simp [value,letterValue,h],
      by simpa [cost] using Nat.succ_le_of_lt i.isLt⟩

noncomputable def ofCountable (G : Type*) [Group G] [Countable G] : ProperIntegerLength G :=
  (withInitial (∅ : Finset G)).choose

end ProperIntegerLength
end MetabelianHyperfinite
end

/- Source module SolvableProof.GridPack -/
section
set_option maxHeartbeats 1400000
noncomputable section
namespace SolvableHyperfinite.Grid
open MetabelianHyperfinite Cut PaletteWord Filter LocalHirschHyperfinite Alphabet Paint
open scoped Classical Pointwise IsMulCommutative

universe u
variable {G : Type u} {X Y : Type*} [Group G] [Countable G] [MulAction G X]
  {D H : Subgroup G} [IsMulCommutative D] [IsMulCommutative H]
  {B : Alphabet D} {S : Finset G} {C : Alphabet H}
  {E : Bridge B S C} {K : Subgroup H} {N t b : ℕ} {f : X → Y} {eligible : X → Prop}


open PaletteBox PaletteScale Packing

/-- The large return test associated with a packing tie, written at the
tested point itself rather than at its center. -/
def Packed (C : Alphabet H) (S F : Finset G) (N p : ℕ)
    (X Y : Type*) [MulAction G X] : Prop :=
  ∀ (f : X → Y) (U : Finset G), ∃ q : X → Fin p, Reads G f q ∧
    ∀ z i (a b : H), C.W (3*N) a → C.W (3*N) b →
      q z = q (b.val • shift (S := S) i • a.val • z) →
        i ∈ tests f S F U (a.val • z)

theorem prepared_pack {A : Subgroup G} [A.Normal] [IsMulCommutative A]
    (hHA : H ≤ A) (C : Alphabet H) (S : Finset G) :
    ∃ p, ∀ N, ∃ F : Finset G, (∀ e ∈ F, e ∈ A) ∧
      ∀ (X : Type u) [MulAction G X] (Y : Type) [Finite Y], Packed C S F N p X Y := by
  let L := ProperIntegerLength.ofCountable G
  let T := S*S⁻¹
  have hi (s : G) (hs : s ∈ T) : s⁻¹ ∈ T := by
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_mul.mp hs
    rw [mul_inv_rev]
    obtain ⟨z,hz,rfl⟩ := Finset.mem_inv.mp hb
    rw [inv_inv]
    exact Finset.mul_mem_mul hz (Finset.mem_inv.mpr ⟨_,ha,rfl⟩)
  obtain ⟨K,_,hK⟩ := generators_card A L
  let R := C.letters.sup (fun g => L.len g.val)
  let step := 1+2*T.sup L.len
  have hstep : 1 ≤ step := by unfold step; omega
  have hlen (s : G) (hs : s ∈ T) : 2*L.len s ≤ step := by
    have h := Nat.mul_le_mul_left 2 (Finset.le_sup (f := L.len) hs)
    unfold step
    omega
  refine ⟨palette K step T.card R,fun N => ?_⟩
  have hm : HasColor A L T R (3*N) (palette K step T.card R) :=
    hasColor_bounded A L T hi K step hstep hlen hK R _
  obtain ⟨E,hE,hQ⟩ := hm
  let B := (C.F (3*N)).image H.subtype
  have hb (b : H) (h : C.W (3*N) b) : b.val⁻¹ ∈ B :=
    Finset.mem_image_of_mem H.subtype (C.mem.mpr (C.inverse h))
  have hB (g : G) (hg : g ∈ B) : g ∈ A := by
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hg
    exact hHA d.property
  have hA (d : H) (hd : C.W (3*N) d) : d.val ∈ ambient A L R (3*N) := by
    apply word_into_ambient
    exact word_map H.subtype (fun g hg => (mem_generators A L R g.val).mpr
      ⟨hHA g.property, Finset.le_sup (f := fun u => L.len u.val) hg⟩) hd
  refine ⟨B*E*B,?_,?_⟩
  · intro e he
    obtain ⟨v,hv,b,hb,rfl⟩ := Finset.mem_mul.mp he
    obtain ⟨a,ha,w,hw,rfl⟩ := Finset.mem_mul.mp hv
    exact A.mul_mem (A.mul_mem (hB _ ha) (hE _ hw)) (hB _ hb)
  intro X _ Y _ f U
  obtain ⟨q,hq,hqq⟩ := hQ X Y f (U*B)
  refine ⟨q,hq,?_⟩
  intro z i a b ha hb' he
  have hs : shift i ∈ T := Finset.mul_mem_mul i.2.property
    (Finset.mem_inv.mpr ⟨_,i.1.property,rfl⟩)
  have hmv := (moves_mem A L T).mpr ⟨a.val,b.val,_,hA _ ha,hA _ hb',hs,rfl⟩
  obtain ⟨e,he',hw⟩ := hqq z _ hmv (by simpa only [mul_smul] using he)
  refine test_iff.mpr ⟨b.val⁻¹*e*a.val⁻¹,Finset.mul_mem_mul
    (Finset.mul_mem_mul (hb b hb') he') (hb a ha),fun w h => ?_⟩
  simpa only [mul_smul,inv_smul_smul] using
    hw (w*b.val⁻¹) (Finset.mul_mem_mul h (hb b hb'))

end SolvableHyperfinite.Grid
end
end

/- Source module SolvableProof.GridSchedule -/
section
set_option maxHeartbeats 1400000
noncomputable section
namespace SolvableHyperfinite.Grid
open MetabelianHyperfinite Cut PaletteWord Filter LocalHirschHyperfinite Alphabet Paint
open scoped Classical Pointwise IsMulCommutative

variable {G X Y : Type*} [Group G] [Countable G] [MulAction G X]
  {D H : Subgroup G} [IsMulCommutative D] [IsMulCommutative H]
  {B : Alphabet D} {S : Finset G} {C : Alphabet H}
  {E : Bridge B S C} {K : Subgroup H} {N t b : ℕ} {f : X → Y} {eligible : X → Prop}


variable {μ V L U L' U' : Finset G} {p : ℕ} {m : Net C.letters N f μ}

theorem shift_act (s s' : ↥S) (x : X) :
    shift (s,s') • s.val • x = s'.val • x := by
  simp [shift,mul_smul]

theorem Net.period (m : Net C.letters N f μ) {z w : X} {d : H}
    (h : C.W (6*N) d) (he : d.val • z = w) (hc : m.code z = m.code w) :
    Agree f μ (d.val • z) z := by
  have h' := m.moves z 1 d (word_one _ _) h (by simpa only [Subgroup.coe_one,one_smul,he] using hc)
  simpa using h'

def Net.Shorts (m : Net C.letters N f μ) (U : Finset G) :=
  ∀ b, C.W (3*N) b → ∀ x y, Agree f U x y →
    (m.code (b.val • x),m.mark (b.val • x),m.col (b.val • x)) =
    (m.code (b.val • y),m.mark (b.val • y),m.col (b.val • y))

theorem Net.shorts (m : Net C.letters N f μ) :
    ∀ᶠ U : Finset G in atTop, m.Shorts U := by
  have h := m.code_r.pair (m.mark_r.pair m.col_r)
  have he := (eventually_all_finset (C.F (3*N))).mpr (fun b _ => (h.move b.val).controls)
  filter_upwards [he] with U hv b hb
  exact hv b (C.mem.mpr hb)

def OnTime (m : Net C.letters N f μ) (K : Subgroup H) (q : X → Fin p)
    (t : ℕ) (V : Finset G) (i : Fin (netSize C.letters)) (j : Fin p) (z : X) :=
  m.mark z ∧ Stable C.letters t N f μ V z ∧ C.K f t V z = K ∧
    m.col z = i.val ∧ q z = j

theorem OnTime.period {q : X → Fin p} {i j} {z w : X} {d : H}
    (hz : OnTime m K q t V i j z) (h : C.W (6*N) d)
    (he : d.val • z = w) (hc : m.code z = m.code w) : d ∈ K := by
  rw [← hz.2.2.1]
  exact hz.2.1 ((mem_periods _).mpr
    ⟨C.mem.mpr (C.mono (by omega) h),m.period h he hc⟩)

def RoundColor (C : Alphabet H) (S L' U' : Finset G)
    (N : ℕ) (f : X → Y) (q : X → Fin p) :=
  ∀ z i (a b : H), C.W (3*N) a → C.W (3*N) b →
    q z = q (b.val • shift (S := S) i • a.val • z) →
      i ∈ tests f S L' U' (a.val • z)

def scheduled (E : Bridge B S C) (K : Subgroup H) (t : ℕ)
    (V : Finset G) (m : Net C.letters N f μ) (hN : 1 ≤ N)
    (hL : ∀ g ∈ L, ∃ b, C.W 1 b ∧ b.val = g)
    (hs : m.Shorts U) {q : X → Fin p} (hr : Reads G f q)
    (hq : RoundColor C S L' U' N f q) (i : Fin (netSize C.letters)) (j : Fin p) :
    View E K N f (Ready f S L U L' U') where
  Z := OnTime m K q t V i j
  code := m.code
  zr := m.mark_r.prop ((stable_reads C.letters t N f μ V).prop
    (((C.k_reads f t V).comp (· = K)).prop
      ((m.col_r.comp (· = i.val)).prop (hr.comp (· = j)) And) And) And) And
  cr := m.code_r
  er := ready_r _ _ _ _ _ _
  detects := m.detects
  cross := by
    intro x s s' hy r hR d hd a a' ha ha' z z' hz hz' he he'
    let b := a'⁻¹ * E.e s' d
    have hb : C.W (3*N) b := C.mono (by omega) (word_mul (C.inverse ha') (E.word s' hd))
    have heq : b.val • shift (s,s') • a.val • z = z' := by
      rw [he,shift_act]
      simp only [b,Subgroup.coe_mul,Subgroup.coe_inv,mul_smul,E.act,← he',inv_smul_smul]
    have htest := hq z (s,s') a b (C.mono (by omega) ha) hb
      (by rw [heq]; exact hz.2.2.2.2.trans hz'.2.2.2.2.symm)
    rw [he] at htest
    obtain ⟨g,hg,hh⟩ := test_iff.mp (hy htest)
    obtain ⟨u,hu,rfl⟩ := hL g hg
    have hr := hs b hb _ _ hh
    rw [← he,heq] at hr
    let v := E.e s' d * u
    let w := a'⁻¹*v*a
    have heq' : b.val • u.val • a.val • z = w.val • z := by
      simp only [w,v,b,Subgroup.coe_mul,mul_smul]
    rw [heq'] at hr
    obtain ⟨hc,hm,hc'⟩ := Prod.mk.inj hr |>.imp_right Prod.mk.inj
    have hw : C.W (6*N) w := C.mono (by omega)
      (word_mul (word_mul (C.inverse ha') (word_mul (E.word s' hd) hu)) ha)
    have hcc := m.sep z _ hz.1 (hm.mp hz'.1) w hw rfl
      ((hz.2.2.2.1.trans hz'.2.2.2.1.symm).trans hc')
    exact ⟨hcc.trans hc.symm,v,word_mul (E.word s' hd) hu,hz.period hw rfl hcc⟩
  same := by
    intro x s d hd a a' ha ha' z z' hz hz' he he' hc
    have hw : C.W (6*N) (a'⁻¹*E.e s d*a) := C.mono (by omega)
      (word_mul (word_mul (C.inverse ha') (E.word s hd)) ha)
    exact hz.period hw (by
      simp only [Subgroup.coe_mul,Subgroup.coe_inv,mul_smul,he,E.act,← he',inv_smul_smul]) hc

end SolvableHyperfinite.Grid
end
end

/- Source module SolvableProof.GridValidity -/
section
set_option maxHeartbeats 1400000
noncomputable section
namespace SolvableHyperfinite.Grid
open MetabelianHyperfinite Cut PaletteWord Filter LocalHirschHyperfinite Alphabet Paint
open scoped Classical Pointwise IsMulCommutative

variable {G X Y : Type*} [Group G] [Countable G] [MulAction G X]
  {D H : Subgroup G} [IsMulCommutative D] [IsMulCommutative H]
  {B : Alphabet D} {S : Finset G} {C : Alphabet H}
  {E : Bridge B S C} {K : Subgroup H} {N t b : ℕ} {f : X → Y} {eligible : X → Prop}


variable {T r t' : ℕ} {U V h : Finset G}

namespace Bridge

variable (E : Bridge B S C)

def Enough (T t' : ℕ) :=
  ∀ s : S, ∀ K ∈ C.possibilities T, ∃ Z : Finset D, Z ⊆ B.F t' ∧
    Subgroup.closure (Z : Set D) = K.comap (E.e s)

theorem enough [Group.FG D] (T : ℕ) : ∀ᶠ t' : ℕ in atTop, E.Enough T t' := by
  apply eventually_all.mpr
  intro s
  apply (eventually_all_finset _).mpr
  intro K _
  obtain ⟨Z,hZ⟩ := subgroup_fg (K.comap (E.e s))
  obtain ⟨l,hl⟩ := finite_word_bound B.letters B.inv B.gen Z
  filter_upwards [eventually_ge_atTop l] with t ht
  exact ⟨Z,fun g hg => B.mem.mpr (B.mono ht (hl g hg)),hZ⟩

theorem equation {s : S} {a : H} {d : D} {z x : X}
    (he : a.val • z = s.val • d • x) (g : D) :
    (E.e s g).val • z = (a.val⁻¹*s.val*d.val) • g.val • x := by
  have eq : z = a.val⁻¹ • s.val • d • x := by rw [← he,inv_smul_smul]
  rw [eq]
  change (E.e s g).val • (a⁻¹ : H).val • _ = _
  rw [← mul_smul,← Subgroup.coe_mul,mul_comm,Subgroup.coe_mul,mul_smul]
  rw [E.act]
  have eqd : g • d • x = d • g • x := by rw [← mul_smul,mul_comm,mul_smul]
  rw [eqd,Subgroup.coe_inv,mul_smul,mul_smul]
  rfl

def Lower (T t' N r : ℕ) (f : X → Y) (h μ : Finset G) :=
  ∀ V : Finset G, μ ⊆ V → ∀ x (s : S) d, B.W r d → ∀ a, C.W (2*N) a →
    ∀ z, a.val • z = s.val • d • x →
      (C.K f T V z).comap (E.e s) ≤ B.K f t' h x

theorem lower (ht : E.Enough T t') (N r : ℕ) (f : X → Y) (h : Finset G) :
    ∀ᶠ μ : Finset G in atTop, E.Lower T t' N r f h μ := by
  have hm : ∀ᶠ μ : Finset G in atTop, ∀ s : S, ∀ d ∈ B.F r, ∀ a ∈ C.F (2*N),
      ∀ (z : X) (g : D), B.W t' g → E.e s g ∈ C.K f T μ z →
        Agree f h ((a.val⁻¹*s.val*d.val)⁻¹ • (E.e s g).val • z)
          ((a.val⁻¹*s.val*d.val)⁻¹ • z) := by
    apply eventually_all.mpr
    intro s
    apply (eventually_all_finset _).mpr
    intro d _
    apply (eventually_all_finset _).mpr
    intro a _
    obtain ⟨W,hW⟩ := (agree_move f h (a.val⁻¹*s.val*d.val)⁻¹).exists
    filter_upwards [controls_sublist H.subtype f W (C.F T) ((B.F t').image (E.e s))]
      with μ hv z g hg he
    exact hW _ _ (hv _ (Finset.mem_image_of_mem _ (B.mem.mpr hg)) z he)
  filter_upwards [hm] with μ hμ V hV x s d hd a ha z he
  obtain ⟨Z,hZ,hZ'⟩ := ht s _ (C.k_mem f T V z)
  rw [← hZ']
  apply (Subgroup.closure_le _).mpr
  intro g hg
  have hge : E.e s g ∈ C.K f T V z := by
    change g ∈ (C.K f T V z).comap (E.e s)
    rw [← hZ']
    exact Subgroup.subset_closure hg
  have hgw := B.mem.mp (hZ hg)
  have hh := hμ s d (B.mem.mpr hd) a (C.mem.mpr ha) z g hgw (C.k_mono le_rfl hV hge)
  have he' : (a.val⁻¹*s.val*d.val) • x = z := by
    rw [mul_smul,mul_smul]
    change a.val⁻¹ • s.val • d • x = z
    rw [← he,inv_smul_smul]
  rw [E.equation he g,inv_smul_smul,← he',inv_smul_smul] at hh
  exact Subgroup.subset_closure (B.small_mem.mpr ⟨hgw,hh⟩)

theorem upper (ht : t ≤ T) (N r : ℕ) (f : X → Y) (V : Finset G) :
    ∀ᶠ W : Finset G in atTop, ∀ x (s : S) d, B.W r d → ∀ a, C.W (2*N) a →
      ∀ z, a.val • z = s.val • d • x →
        B.K f t W x ≤ (C.K f T V z).comap (E.e s) := by
  have hm : ∀ᶠ W : Finset G in atTop, ∀ s : S, ∀ d ∈ B.F r, ∀ a ∈ C.F (2*N),
      ∀ x y, Agree f W x y →
        Agree f V ((a.val⁻¹*s.val*d.val) • x) ((a.val⁻¹*s.val*d.val) • y) :=
    eventually_all.mpr (fun _ => (eventually_all_finset _).mpr (fun _ _ =>
      (eventually_all_finset _).mpr (fun _ _ => agree_move _ _ _)))
  filter_upwards [hm] with W hW x s d hd a ha z he
  apply (Subgroup.closure_le _).mpr
  intro g hg
  obtain ⟨hw,hh⟩ := B.small_mem.mp hg
  have hu := hW s d (B.mem.mpr hd) a (C.mem.mpr ha) _ _ hh
  have he' : (a.val⁻¹*s.val*d.val) • x = z := by
    rw [mul_smul,mul_smul]
    change a.val⁻¹ • s.val • d • x = z
    rw [← he,inv_smul_smul]
  rw [← E.equation he g,he'] at hu
  exact Subgroup.subset_closure (C.small_mem.mpr ⟨E.word s (B.mono ht hw),hu⟩)

end Bridge

theorem View.valid {v : View E K N f eligible} (ht : t ≤ T)
    (hl : E.Lower T t' N r f h U) (hu : U ⊆ V)
    (he : ∀ z, v.Z z → C.K f T V z = K) :
    v.Valid t t' h r := by
  filter_upwards [E.upper ht N r f V] with W hw x hg s d hd a ha z hz hEq
  rw [← he z hz]
  exact ⟨hw x s d hd a ha z hEq,(spanQ_mono (hl V hu x s d hd a ha z hEq)).trans hg⟩

end SolvableHyperfinite.Grid
end
end

/- Source module SolvableProof.GridBatch -/
section
set_option maxHeartbeats 1600000
noncomputable section
namespace SolvableHyperfinite.Grid
open MetabelianHyperfinite Cut PaletteWord Filter LocalHirschHyperfinite Alphabet Paint
open scoped Classical Pointwise IsMulCommutative

universe u
variable {G X : Type u} {Y : Type} [Group G] [Countable G] [MulAction G X]
  {D H : Subgroup G} [IsMulCommutative D] [IsMulCommutative H]
  {B : Alphabet D} {S : Finset G} {C : Alphabet H}
  {E : Bridge B S C} {K : Subgroup H} {N t b : ℕ} {f : X → Y} {eligible : X → Prop}


variable {t' R b' b'' M M' : ℕ} {h F : Finset G} {z z' : X → Prop}

/-- An operation on a partially painted space with prescribed budgets. -/
def Run (B : Alphabet D) (S F : Finset G) (t t' : ℕ) (h : Finset G) (R M b b' : ℕ)
    (f : X → Y) (eligible z : X → Prop) :=
  ∀ p : Paint D f S F, Safe p B t t' h (2*R) b →
    ∃ q, Extends p q ∧ Safe q B t t' h (2*R) b' ∧ Barrier B t t' h R M q eligible z

namespace Run

theorem idle : Run B S F t t' h R M b b f eligible (fun _ => False) := by
  intro p hp
  refine ⟨p,fun _ _ h => h,hp,fun _ _ _ => ?_⟩
  exact Eventually.of_forall (fun _ _ _ _ _ h => False.elim h)

theorem restrict (a : Run B S F t t' h R M b b' f eligible z)
    (hz : ∀ x, z' x → z x) :
    Run B S F t t' h R M b b' f eligible z' := by
  intro p hp
  obtain ⟨q,hq,he,hb⟩ := a p hp
  exact ⟨q,hq,he,hb.cover hz⟩

theorem grow (a : Run B S F t t' h R M b b' f eligible z) (hm : M ≤ M') :
    Run B S F t t' h R M' b b' f eligible z := by
  intro p hp
  obtain ⟨q,hq,he,hb⟩ := a p hp
  exact ⟨q,hq,he,hb.mono hm (fun _ _ h => h)⟩

theorem join (a : Run B S F t t' h R M b b' f eligible z)
    (a' : Run B S F t t' h R M b' b'' f eligible z') :
    Run B S F t t' h R M b b'' f eligible (fun x => z x ∨ z' x) := by
  intro p hp
  obtain ⟨q,hq,he,hb⟩ := a p hp
  obtain ⟨r,hr,he',hrb⟩ := a' q he
  exact ⟨r,hq.trans hr,he',(hb.mono le_rfl hr).union hrb⟩

end Run

theorem batch_list [Group.FG D] [Group.FG H] {I : Type*}
    (E : Bridge B S C) (hi : ∀ s ∈ S, s⁻¹ ∈ S) (K : I → Subgroup H)
    (ls : List I) (t b : ℕ) :
    ∃ b' n : ℕ, ∀ N ≥ n, ∀ R ≥ N, ∀ (F : Finset G), (∀ a, C.W (2*N) a → a.val ∈ F) →
    ∀ (X : Type u) [MulAction G X] (Y : Type) (f : X → Y)
      (eligible : X → Prop) (t' : ℕ) (h : Finset G)
      (v : ∀ i, View E (K i) N f eligible),
      (∀ i, (v i).Valid t t' h (2*R)) →
      Run B S F t t' h R N b b' f eligible (fun x => ∃ i ∈ ls, (v i).centered x) := by
  induction ls generalizing b with
  | nil =>
    refine ⟨b,0,?_⟩
    intro N hn R hr F hF X _ Y f eligible t' h v hv
    exact Run.idle.restrict (by simp)
  | cons i ls ih =>
    obtain ⟨L⟩ := have_lens E (K i) t b
    obtain ⟨b',n,hn⟩ := ih L.next
    refine ⟨b',max L.need n,?_⟩
    intro N hN R hr F hF X _ Y f eligible t' h v hv
    have h1 := (le_max_left _ _).trans hN
    have step : Run B S F t t' h R N b L.next f eligible (v i).centered := by
      intro p hp
      obtain ⟨q,hq⟩ := (v i).adds L hi hF p
      exact ⟨q,fun β x hx => (hq β x).mpr (Or.inl hx),
        (v i).safe L h1 (hv i) hq hp,((v i).barrier L h1 hr (hv i) hq hp).mono
          (by unfold Lens.need at h1; omega) (fun _ _ h => h)⟩
    have tail := hn N ((le_max_right _ _).trans hN) R hr F hF X Y f eligible t' h v hv
    refine (step.join tail).restrict ?_
    rintro x ⟨j,hj,hx⟩
    rcases List.mem_cons.mp hj with rfl|hj
    · exact Or.inl hx
    · exact Or.inr ⟨j,hj,hx⟩

abbrev Times (C : Alphabet H) (T p : ℕ) :=
  ↥(C.possibilities T) × Fin (netSize C.letters) × Fin p

/-- All time slots in this round precede the choice of the radius N. -/
def Batch (E : Bridge B S C) (t T p b b' N : ℕ) :=
  ∀ R ≥ N, ∀ F : Finset G, (∀ a, C.W (2*N) a → a.val ∈ F) →
    ∀ (X : Type u) [MulAction G X] (Y : Type) (f : X → Y)
      (eligible : X → Prop) (t' : ℕ) (h : Finset G)
      (v : ∀ i : Times C T p, View E i.1.val N f eligible),
      (∀ i, (v i).Valid t t' h (2*R)) →
      Run B S F t t' h R N b b' f eligible (fun x => ∃ i, (v i).centered x)

theorem prepare_batch [Group.FG D] [Group.FG H] (E : Bridge B S C)
    (hi : ∀ s ∈ S, s⁻¹ ∈ S) (t T p b : ℕ) :
    ∃ b' N : ℕ, T < N ∧ Batch E t T p b b' N := by
  let l := (Finset.univ : Finset (Times C T p)).toList
  obtain ⟨b',n,hn⟩ := batch_list E hi (fun i : Times C T p => i.1.val) l t b
  let N := max n (T+1)
  refine ⟨b',N,lt_of_lt_of_le (Nat.lt_succ_self T) (le_max_right n (T+1)),?_⟩
  intro R hr F hF X _ Y f eligible t' h v hv
  apply (hn N (le_max_left _ _) R hr F hF X Y f eligible t' h v hv).restrict
  rintro x ⟨i,hx⟩
  exact ⟨i,by simp [l],hx⟩

end SolvableHyperfinite.Grid
end
end

/- Source module SolvableProof.GridOneRound -/
section
set_option maxHeartbeats 1600000
noncomputable section
namespace SolvableHyperfinite.Grid
open MetabelianHyperfinite Cut PaletteWord Filter LocalHirschHyperfinite Alphabet Paint
open scoped Classical Pointwise IsMulCommutative

universe u
variable {G X : Type u} {Y : Type} [Group G] [Countable G] [MulAction G X]
  {D H : Subgroup G} [IsMulCommutative D] [IsMulCommutative H]
  {B : Alphabet D} {S : Finset G} {C : Alphabet H}
  {E : Bridge B S C} {K : Subgroup H} {N t b : ℕ} {f : X → Y} {eligible : X → Prop}


variable {p T t' b' R : ℕ} {L F L' h η : Finset G}

theorem k_moves (C : Alphabet H) (N : ℕ) (f : X → Y) (W : Finset G) :
    ∀ᶠ V : Finset G in atTop, ∀ (x : X) a, C.W N a →
      ∀ g : H, Agree f V (g.val • x) x → Agree f W (g.val • a.val • x) (a.val • x) := by
  filter_upwards [agree_moves f W ((C.F N).image H.subtype)] with V hv x a ha g hg
  have h := hv _ (Finset.mem_image_of_mem H.subtype (C.mem.mpr ha)) _ _ hg
  change Agree f W (a.val • g.val • x) (a.val • x) at h
  rwa [← mul_smul,← Subgroup.coe_mul,mul_comm,Subgroup.coe_mul,mul_smul] at h

theorem one_round [Finite Y] (E : Bridge B S C) (f : X → Y)
    (hN : T < N) (ht : t ≤ T) (hr : N ≤ R)
    (hF : ∀ a, C.W (2*N) a → a.val ∈ F)
    (hL : ∀ g ∈ L, ∃ b, C.W 1 b ∧ b.val = g)
    (hb : Batch E t T p b b' N) (hp : Packed C S L' N p X Y)
    (he : E.Enough T t') (h η W' : Finset G)
    (L'' : Finset G) (hl : L' ⊆ L'') :
    ∃ W, ∀ᶠ U : Finset G in atTop,
      Run B S F t t' h R N b b' f (Ready f S L U L'' η)
        (fun x => ¬ C.K f T W x < C.K f (20*N) W' x) := by
  obtain ⟨μ,hlo,hμ⟩ := ((E.lower he N (2*R) f h).and (k_moves C N f W')).exists
  obtain ⟨m,hm⟩ := make_net C.letters C.inv T N f μ
  obtain ⟨V,hV,hV'⟩ := (hm.and (eventually_ge_atTop μ)).exists
  obtain ⟨W,hW⟩ := (k_moves C N f V).exists
  obtain ⟨q,hq,hq'⟩ := hp f η
  have col : RoundColor C S L'' η N f q := by
    intro z i a b ha hb hq
    obtain ⟨e,he,h⟩ := test_iff.mp (hq' z i a b ha hb hq)
    exact test_iff.mpr ⟨e,hl he,h⟩
  refine ⟨W,?_⟩
  filter_upwards [m.shorts] with U hu
  let v := fun i : Times C T p =>
    scheduled E i.1.val T V m (by omega) hL hu hq col i.2.1 i.2.2
  have hv (i : Times C T p) : (v i).Valid t t' h (2*R) :=
    View.valid ht hlo hV' (fun _ hz => hz.2.2.1)
  refine (hb R hr F hF X Y f _ t' h v hv).restrict ?_
  intro x hbad
  obtain ⟨a,ha,hz⟩ := m.covers x
  let z := a.val • x
  have hi : C.K f T W x ≤ C.K f T V z := by
    apply Subgroup.closure_mono
    intro d hd
    obtain ⟨hw,hh⟩ := C.small_mem.mp hd
    exact C.small_mem.mpr ⟨hw,hW x a ha d hh⟩
  have hmid : (C.small f (20*N) μ z : Set H) ⊆ C.K f (20*N) W' x := by
    intro d hd
    obtain ⟨hw,hh⟩ := C.small_mem.mp hd
    apply Subgroup.subset_closure
    refine C.small_mem.mpr ⟨hw,?_⟩
    have hu' := hμ z _ (C.inverse ha) d hh
    simpa only [z,Subgroup.coe_inv,inv_smul_smul] using hu'
  have hsub : C.K f T V z ≤ C.K f (20*N) W' x := by
    apply (Subgroup.closure_le _).mpr
    intro d hd
    obtain ⟨hw,hh⟩ := C.small_mem.mp hd
    exact hmid (C.small_mem.mpr ⟨C.mono (by omega) hw,hh.mono hV'⟩)
  have heq : C.K f (20*N) W' x ≤ C.K f T W x :=
    by_contra (fun hn => hbad (lt_of_le_not_ge (hi.trans hsub) hn))
  have hs : Stable C.letters T N f μ V z := fun _ hd => hi (heq (hmid hd))
  let i : Times C T p := (⟨_,C.k_mem f T V z⟩,⟨_,hV z hs⟩,q z)
  exact ⟨i,a⁻¹,C.inverse ha,z,⟨hz,hs,rfl,rfl,rfl⟩,by simp [z]⟩

end SolvableHyperfinite.Grid
end
end

/- Source module SolvableProof.GridSeries -/
section
set_option maxHeartbeats 1600000
noncomputable section
namespace SolvableHyperfinite.Grid
open MetabelianHyperfinite Cut PaletteWord Filter LocalHirschHyperfinite Alphabet Paint
open scoped Classical Pointwise IsMulCommutative

universe u
variable {G X : Type u} {Y : Type} [Group G] [Countable G] [MulAction G X]
  {D H : Subgroup G} [IsMulCommutative D] [IsMulCommutative H]
  {B : Alphabet D} {S : Finset G} {C : Alphabet H}
  {E : Bridge B S C} {K : Subgroup H} {N t b : ℕ} {f : X → Y} {eligible : X → Prop}


structure Series (E : Bridge B S C) (t p : ℕ) where
  cost : ℕ → ℕ
  T : ℕ → ℕ
  N : ℕ → ℕ
  ge : ∀ i, t ≤ T i
  lt : ∀ i, T i < N i
  next : ∀ i, T (i+1) = 20*N i
  batch : ∀ i, Batch E t (T i) p (cost i) (cost (i+1)) (N i)

theorem series [Group.FG D] [Group.FG H] (E : Bridge B S C)
    (hi : ∀ s ∈ S, s⁻¹ ∈ S) (t p b : ℕ) :
    ∃ z : Series E t p, z.cost 0 = b := by
  choose c n hcn using fun (v : ℕ × ℕ) => prepare_batch E hi t v.1 p v.2
  let steps : ℕ → ℕ × ℕ := Nat.rec (t,b) (fun _ v => (20*n v,c v))
  have hg (i : ℕ) : t ≤ (steps i).1 := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      change t ≤ 20*n (steps i)
      have h := (hcn (steps i)).1
      omega
  exact ⟨⟨fun i => (steps i).2,fun i => (steps i).1,fun i => n (steps i),
    hg,fun i => (hcn (steps i)).1,fun _ => rfl,fun i => (hcn (steps i)).2⟩,rfl⟩

namespace Series

variable {p n M R t' : ℕ} (z : Series E t p) {L F L' η h : Finset G}

theorem run_prefix [Finite Y] (f : X → Y) (h η : Finset G) (hR : M ≤ R)
    (hL : ∀ g ∈ L, ∃ b, C.W 1 b ∧ b.val = g)
    (hn : ∀ i < n, z.N i ≤ M)
    (hF : ∀ a, C.W (2*M) a → a.val ∈ F)
    (hp : ∀ i < n, Packed C S L' (z.N i) p X Y)
    (he : ∀ i < n, E.Enough (z.T i) t')
    (W' : Finset G) :
    ∃ W : ℕ → Finset G, W n = W' ∧ ∀ᶠ U : Finset G in atTop,
      Run B S F t t' h R M (z.cost 0) (z.cost n) f (Ready f S L U L' η)
        (fun x => ∃ i < n, ¬ C.K f (z.T i) (W i) x < C.K f (z.T (i+1)) (W (i+1)) x) := by
  induction n generalizing W' with
  | zero =>
    refine ⟨fun _ => W',rfl,Eventually.of_forall (fun U => ?_)⟩
    exact Run.idle.restrict (by simp)
  | succ n ih =>
    have hnm := hn n (by omega)
    obtain ⟨W₀,h₀⟩ := one_round E f (z.lt n) (z.ge n) (hnm.trans hR)
      (fun a ha => hF a (C.mono (by omega) ha)) hL (z.batch n) (hp n (by omega))
      (he n (by omega)) h η W' L' (fun _ h => h)
    obtain ⟨W,hw,hW⟩ := ih (fun i hi => hn i (by omega)) (fun i hi => hp i (by omega))
      (fun i hi => he i (by omega)) W₀
    let w := fun i => if i ≤ n then W i else W'
    refine ⟨w,by simp [w],?_⟩
    filter_upwards [hW,h₀] with U hu hv
    refine (hu.join (hv.grow hnm)).restrict ?_
    rintro x ⟨i,hi,hx⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl|rfl
    · exact Or.inl ⟨i,hl,by simpa only [w,if_pos hl.le,if_pos (show i+1 ≤ n from hl)] using hx⟩
    · right
      simpa only [w,if_pos le_rfl,if_neg (Nat.not_succ_le_self _),hw,z.next] using hx

theorem valid_all [Group.FG H] (z : Series E t p) :
    ∃ n, ∀ (X : Type u) [MulAction G X] (Y : Type) (f : X → Y)
      (W : ℕ → Finset G) (x : X), ∃ i < n,
        ¬ C.K f (z.T i) (W i) x < C.K f (z.T (i+1)) (W (i+1)) x := by
  obtain ⟨n,hn⟩ := chain_stop (fun i => C.possibilities (z.T i))
  exact ⟨n,fun X _ Y f W x => hn _ (fun i => C.k_mem f _ _ x)⟩

end Series
end SolvableHyperfinite.Grid
end
end

/- Source module SolvableProof.GridSweep -/
section
set_option maxHeartbeats 1600000
noncomputable section
namespace SolvableHyperfinite.Grid
open MetabelianHyperfinite Cut PaletteWord Filter LocalHirschHyperfinite Alphabet Paint
open scoped Classical Pointwise IsMulCommutative

universe u
variable {G X : Type u} {Y : Type} [Group G] [Countable G] [MulAction G X]
  {D H : Subgroup G} [IsMulCommutative D] [IsMulCommutative H]
  {B : Alphabet D} {S : Finset G} {C : Alphabet H}
  {E : Bridge B S C} {K : Subgroup H} {N t b : ℕ} {f : X → Y} {eligible : X → Prop}


variable {A : Subgroup G} [A.Normal] [IsMulCommutative A]

/-- One sweep of all round slots. Varying the requested observation or
increasing the final inspection radius does not change the output lists. -/
structure Sweep (A : Subgroup G) (B : Alphabet D) (S L : Finset G) (t b : ℕ) where
  out : ℕ
  height : ℕ
  limit : ℕ
  offsets : Finset G
  next : Finset G
  inA : ∀ a ∈ offsets, a ∈ A
  nextA : ∀ a ∈ next, a ∈ A
  play : ∀ R ≥ height, ∀ t' ≥ limit, ∀ F : Finset G, offsets ⊆ F →
    ∀ (X : Type u) [MulAction G X] (Y : Type) [Finite Y] (f : X → Y) (h W : Finset G),
    ∃ U L' η, L ⊆ L' ∧ η ⊆ U ∧
      (∀ x d, B.W (height+1) d → tests f S L' η (d • x) ⊆ tests f S next W x) ∧
      Run B S F t t' h R height b out f (Ready f S L U L' η) (fun _ => True)

theorem sweep_of_bridge [Group.FG D] [Group.FG H] {L : Finset G}
    (hHA : H ≤ A) (hDA : D ≤ A) (E : Bridge B S C) (hi : ∀ s ∈ S, s⁻¹ ∈ S)
    (hL : ∀ g ∈ L, ∃ b, C.W 1 b ∧ b.val = g) (t b : ℕ) :
    Nonempty (Sweep A B S L t b) := by
  obtain ⟨p,hp⟩ := prepared_pack hHA C S
  obtain ⟨z,hz⟩ := series E hi t p b
  obtain ⟨n,hs⟩ := z.valid_all
  let M := (Finset.range n).sup z.N
  have hm (i) (h : i < n) : z.N i ≤ M := Finset.le_sup (f := z.N) (Finset.mem_range.mpr h)
  choose Q hQ pk using hp
  let L' := L ∪ (Finset.range n).biUnion (fun i => Q (z.N i))
  have hl : L ⊆ L' := Finset.subset_union_left
  have hl' (g : G) (hg : g ∈ L') : g ∈ A := by
    rcases Finset.mem_union.mp hg with hg|hg
    · obtain ⟨c,_,rfl⟩ := hL _ hg
      exact hHA c.property
    · obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hg
      exact hQ _ g hi
  obtain ⟨L'',hA,htr⟩ := enlarge_tests hDA B S L' hl' (M+1)
  have ht : ∀ᶠ t' : ℕ in atTop, ∀ i ∈ Finset.range n, E.Enough (z.T i) t' :=
    (eventually_all_finset _).mpr (fun _ _ => E.enough _)
  obtain ⟨lim,hlim⟩ := eventually_atTop.1 ht
  refine ⟨⟨z.cost n,M,lim,(C.F (2*M)).image H.subtype,L'',?_,hA,?_⟩⟩
  · intro a ha
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp ha
    exact hHA d.property
  intro R hr t' ht F hF X _ Y _ f h W
  have hpk (i : ℕ) (hi : i < n) : Packed C S L' (z.N i) p X Y := by
    intro f U
    obtain ⟨q,hq,hq'⟩ := pk (z.N i) X Y f U
    refine ⟨q,hq,?_⟩
    intro x j a b ha hb he
    obtain ⟨e,he',hx⟩ := test_iff.mp (hq' x j a b ha hb he)
    exact test_iff.mpr ⟨e,Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr hi,he'⟩),hx⟩
  obtain ⟨η,hη⟩ := (transport_tests htr f W).exists
  obtain ⟨w,_,hw⟩ := z.run_prefix f h η hr hL hm
    (fun a ha => hF (Finset.mem_image_of_mem _ (C.mem.mpr ha))) hpk
    (fun i hi => hlim t' ht i (Finset.mem_range.mpr hi)) ∅
  obtain ⟨U,hu,hU⟩ := (hw.and (eventually_ge_atTop η)).exists
  rw [hz] at hu
  exact ⟨U,L',η,hl,hU,hη,hu.restrict (fun x _ => hs X Y f w x)⟩

end SolvableHyperfinite.Grid
end
end

/- Source module SolvableProof.GridBridge -/
section
set_option maxHeartbeats 1600000
noncomputable section
namespace SolvableHyperfinite.Grid
open MetabelianHyperfinite Cut PaletteWord Filter LocalHirschHyperfinite Alphabet Paint
open scoped Classical Pointwise IsMulCommutative

universe u
variable {G X : Type u} {Y : Type} [Group G] [Countable G] [MulAction G X]
  {D H : Subgroup G} [IsMulCommutative D] [IsMulCommutative H]
  {B : Alphabet D} {S : Finset G} {C : Alphabet H}
  {E : Bridge B S C} {K : Subgroup H} {N t b : ℕ} {f : X → Y} {eligible : X → Prop}


private def symmetrize {G : Type*} [Group G] [DecidableEq G] (U : Finset G) :=
  U ∪ U⁻¹

private theorem subset_symmetrize {G : Type*} [Group G] [DecidableEq G] (U : Finset G) :
    U ⊆ symmetrize U := Finset.subset_union_left

private theorem symmetrize_inv {G : Type*} [Group G] [DecidableEq G] {U : Finset G}
    {g : G} (hg : g ∈ symmetrize U) : g⁻¹ ∈ symmetrize U := by
  rcases Finset.mem_union.mp hg with hg | hg
  · exact Finset.mem_union_right _ (Finset.inv_mem_inv hg)
  · exact Finset.mem_union_left _ (Finset.mem_inv'.mp hg)

theorem isMulCommutative_subgroup_le {G : Type*} [Group G]
    {A D : Subgroup G} [IsMulCommutative A] (h : D ≤ A) : IsMulCommutative D :=
  IsMulCommutative.of_comm (fun u v => Subtype.ext
    (congrArg (fun a : A => a.val) (mul_comm' (Subgroup.inclusion h u) (Subgroup.inclusion h v))))

theorem alphabet [Group.FG D] (F : Finset G) (hF : ∀ g ∈ F, g ∈ D) :
    ∃ B : Alphabet D, ∀ g ∈ F, ∃ d : D, d ∈ B.letters ∧ d.val = g := by
  obtain ⟨B,hB⟩ := Group.fg_def.mp (inferInstance : Group.FG D)
  let U := F.attach.image (fun g : F => (⟨g.val,hF g.val g.property⟩ : D))
  let C := symmetrize (B ∪ U)
  have hgen : Subgroup.closure (C : Set D) = ⊤ := by
    refine le_antisymm le_top ?_
    rw [← hB]
    exact Subgroup.closure_mono (fun _ hg => subset_symmetrize _ (Finset.mem_union_left _ hg))
  refine ⟨⟨C,fun _ hg => symmetrize_inv hg,hgen⟩,fun g hg => ?_⟩
  exact ⟨⟨g,hF g hg⟩,subset_symmetrize _ (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨⟨g,hg⟩,Finset.mem_attach _ _,rfl⟩)),rfl⟩

theorem have_sweep [Group.FG D] {A : Subgroup G} [IsMulCommutative A] [A.Normal]
    (hDA : D ≤ A) (B : Alphabet D) (S : Finset G) (hs : 1 ∈ S)
    (hi : ∀ s ∈ S, s⁻¹ ∈ S) (L₀ : Finset G) (hL₀ : ∀ g ∈ L₀, g ∈ A)
    (t b : ℕ) : Nonempty (Sweep A B S L₀ t b) := by
  let Bd := B.letters
  have hBd := B.inv
  have hGen := B.gen
  let K := L₀ ∪ S.biUnion (fun s => Bd.image (fun d : D => s * d.val * s⁻¹))
  let H := Subgroup.closure (K : Set G)
  have hHA : H ≤ A := by
    apply (Subgroup.closure_le A).mpr
    intro g hg
    rcases Finset.mem_union.mp hg with hg | hg
    · exact hL₀ _ hg
    · obtain ⟨s, _, hgs⟩ := Finset.mem_biUnion.mp hg
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hgs
      exact (inferInstance : A.Normal).conj_mem _ (hDA d.property) s
  letI : IsMulCommutative H := isMulCommutative_subgroup_le hHA
  letI : Group.FG H := (Group.fg_iff_subgroup_fg H).mpr ⟨K, rfl⟩
  have hKh (g : G) (hg : g ∈ K) : g ∈ H := Subgroup.subset_closure hg
  obtain ⟨C,hC⟩ := alphabet K hKh
  have hBhMem (g : H) (hg : g.val ∈ K) : g ∈ C.letters := by
    obtain ⟨d,hd,he⟩ := hC _ hg
    exact (Subtype.ext he : d = g) ▸ hd
  have heMem (s : S) (d : D) : s.val * d.val * s.val⁻¹ ∈ H := by
    have him : (MulAut.conj s.val).toMonoidHom.comp D.subtype d =
        s.val * d.val * s.val⁻¹ := rfl
    rw [← him]
    have hWord : ∃ r, IsWord Bd r d :=
      (exists_isWord_iff_mem_closure hBd _).mpr (hGen ▸ Subgroup.mem_top _)
    obtain ⟨r, hr⟩ := hWord
    exact word_mem_subgroup H (fun _ hg => hKh _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨s.val, s.property, hg⟩)))
      (word_map ((MulAut.conj s.val).toMonoidHom.comp D.subtype)
        (fun g hg => Finset.mem_image_of_mem _ hg) hr)
  let e (s : S) : D →* H :=
    ((MulAut.conj s.val).toMonoidHom.comp D.subtype).codRestrict H (heMem s)
  have hWord (s : S) (d : D) (hd : d ∈ Bd) : e s d ∈ C.letters :=
    hBhMem _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨s.val, s.property, Finset.mem_image_of_mem _ hd⟩))
  let E : Bridge B S C := ⟨hs,e,fun _ _ => rfl,hWord⟩
  refine sweep_of_bridge hHA hDA E hi ?_ t b
  intro g hg
  obtain ⟨a,ha,he⟩ := hC _ (Finset.mem_union_left _ hg)
  exact ⟨a,isWord_single ha,he⟩

end SolvableHyperfinite.Grid
end
end

/- Source module SolvableProof.GridEscape -/
section
set_option maxHeartbeats 1600000
noncomputable section
namespace SolvableHyperfinite.Grid
open MetabelianHyperfinite Cut PaletteWord Filter LocalHirschHyperfinite Alphabet Paint
open scoped Classical Pointwise IsMulCommutative

universe u
variable {G X : Type u} {Y : Type} [Group G] [Countable G] [MulAction G X]
  {D H : Subgroup G} [IsMulCommutative D] [IsMulCommutative H]
  {B : Alphabet D} {S : Finset G} {C : Alphabet H}
  {E : Bridge B S C} {K : Subgroup H} {N t b : ℕ} {f : X → Y} {eligible : X → Prop}


open Set

/-- The component of u contains two points farther apart than 2m. -/
def Long {Q : Type*} [MeasurableSpace Q] (D : BorelNear Q)
    (U : Set Q) (m : ℕ) (u : Q) :=
  ∃ v w, D.comp 1 U u v ∧ D.comp 1 U u w ∧ ¬ D.near (m+m) v w

theorem Long.move {Q : Type*} [MeasurableSpace Q] {D : BorelNear Q}
    {U : Set Q} {m : ℕ} {u v : Q} (hl : Long D U m u) (h : D.comp 1 U u v) :
    Long D U m v := by
  obtain ⟨a,b,ha,hb,he⟩ := hl
  exact ⟨a,b,D.comp_trans (D.comp_symm h) ha,D.comp_trans (D.comp_symm h) hb,he⟩

theorem Long.restrict {Q : Type*} [MeasurableSpace Q] {D : BorelNear Q}
    {U V : Set Q} {m : ℕ} {u v : Q} (hl : Long D U m u)
    (h : ∀ a ∈ U, Long D U m a → a ∈ V) (hv : D.comp 1 U u v) : D.comp 1 V u v := by
  rcases hv with ⟨hu,hv⟩
  have hx := h u hu hl
  induction hv with
  | refl => exact D.comp_refl hx
  | @tail a b hab e ih =>
    have hb := h b e.2.1 (hl.move ⟨hu,hab.tail e⟩)
    exact D.comp_trans ih (D.comp_single (D.comp_end ih) hb e.2.2)

variable {F L L' J h U η W : Finset G} {t' M R m j : ℕ}
  {p q : Paint D f S F}

/-- The test count on every component still escaping at the current step. -/
def Growth (B : Alphabet D) (t t' : ℕ) (h : Finset G) (R m : ℕ) (p : Paint D f S F)
    (L U : Finset G) (j : ℕ) :=
  ∀ Y : X → Prop, Reads G f Y → (∀ x, Y x → clear p x) →
    ∀ᶠ V : Finset G in atTop, ∀ x, Good B f t t' h V x → ∀ a, B.W R a →
      Long (B.meter (B.K f t V x)) (B.window (B.K f t V x) R x Y) m (proj _ a) →
        j ≤ (tests f S L U (a • x)).card

theorem growth_next
    (hg : Growth B t t' h R m p L U j) (he : Extends p q)
    (hb : Barrier B t t' h R M q (Ready f S L U L' η) (fun _ => True))
    (hm : M ≤ m) (hl : L ⊆ L') (hu : η ⊆ U)
    (ht : ∀ x d, B.W (M+1) d → tests f S L' η (d • x) ⊆ tests f S J W x) :
    Growth B t t' h R m q J W (j+1) := by
  intro Z hz hclear
  let Z' := fun y => Z y ∧ j ≤ (tests f S L U y).card
  have hr : Reads G f Z' := hz.prop ((tests_r f S L U).comp (fun T => j ≤ T.card)) And
  filter_upwards [hg Z hz (fun x hx => he.clear x (hclear x hx)),
    hb Z' hr (fun x hx => hclear x hx.1)] with V hV hV' x hx a ha hlong
  let P := B.K f t V x
  let D := B.meter P
  let R₀ := B.window P R x Z
  let R₁ := B.window P R x Z'
  have hsub (u : _) (hu : u ∈ R₀) (h : Long D R₀ m u) : u ∈ R₁ := by
    obtain ⟨d,hd,rfl,hz⟩ := hu
    exact ⟨d,hd,rfl,hz,hV x hx d hd h⟩
  by_contra! hsmall
  have hready (d : _) (hd : B.W (M+1) d) (h : Z' (d • a • x)) :
      Ready f S L U L' η (d • a • x) :=
    ready_of_counts hl hu h.2 ((Finset.card_le_card (ht _ d hd)).trans (by omega))
  have bound := hV' x hx a ha trivial hready
  obtain ⟨v,w,hv,hw,hfar⟩ := hlong
  have hlong' : Long D R₀ m (proj P a) := ⟨v,w,hv,hw,hfar⟩
  apply hfar
  exact D.triangle (D.symm m (D.mono hm (bound _ (hlong'.restrict hsub hv))))
    (D.mono hm (bound _ (hlong'.restrict hsub hw)))

theorem growth_finish (hg : Growth B t t' h R m p L U (Fintype.card (↥S × ↥S)+1)) :
    ∀ᶠ V : Finset G in atTop, ∀ x, Good B f t t' h V x →
      (B.meter (B.K f t V x)).boundComp (B.window (B.K f t V x) R x (clear p)) 1 (m+m) := by
  filter_upwards [hg _ (clear_r p) (fun _ h => h)] with V hV x hx u v huv
  let D := B.meter (B.K f t V x)
  obtain ⟨a,ha,hau⟩ := B.radius.mp (window_radius (D.comp_start huv))
  subst u
  by_contra hn
  have hl := hV x hx a ha ⟨_,_,D.comp_refl (D.comp_start huv),huv,hn⟩
  exact (Nat.not_succ_le_self _) (hl.trans (Finset.card_le_univ _))

end SolvableHyperfinite.Grid
end
end

/- Source module SolvableProof.GridStage -/
section
set_option maxHeartbeats 1600000
noncomputable section
namespace SolvableHyperfinite.Grid
open MetabelianHyperfinite Cut PaletteWord Filter LocalHirschHyperfinite Alphabet Paint
open scoped Classical Pointwise IsMulCommutative

universe u
variable {G X : Type u} {Y : Type} [Group G] [Countable G] [MulAction G X]
  {D H : Subgroup G} [IsMulCommutative D] [IsMulCommutative H]
  {B : Alphabet D} {S : Finset G} {C : Alphabet H}
  {E : Bridge B S C} {K : Subgroup H} {N t b : ℕ} {f : X → Y} {eligible : X → Prop}


variable {A : Subgroup G} [A.Normal] [IsMulCommutative A]

/-- The budgets seen after j sweeps. The observation parameters are chosen
in the reverse order, as part of the last field. -/
structure Progress (A : Subgroup G) (B : Alphabet D) (S : Finset G) (t j : ℕ) where
  out : ℕ
  height : ℕ
  limit : ℕ
  offsets : Finset G
  next : Finset G
  inA : ∀ a ∈ offsets, a ∈ A
  nextA : ∀ a ∈ next, a ∈ A
  run : ∀ m ≥ height, ∀ R ≥ m, ∀ t' ≥ limit, ∀ F : Finset G, offsets ⊆ F →
    ∀ (X : Type u) [MulAction G X] (Y : Type) [Finite Y] (f : X → Y) (h W : Finset G),
    ∃ p : Paint D f S F, Safe p B t t' h (2*R) out ∧ Growth B t t' h R m p next W j

theorem progress [Group.FG D] (hDA : D ≤ A) (B : Alphabet D) (S : Finset G)
    (hs : 1 ∈ S) (hi : ∀ s ∈ S, s⁻¹ ∈ S) (t j : ℕ) :
    Nonempty (Progress A B S t j) := by
  induction j with
  | zero =>
    refine ⟨⟨0,0,t,∅,∅,by simp,by simp,?_⟩⟩
    intro m hm R hr t' ht F hF X _ Y _ f h W
    exact ⟨_,safe_empty D f S F B t t' h (2*R) 0,fun _ _ _ =>
      Eventually.of_forall (fun _ _ _ _ _ _ => Nat.zero_le _)⟩
  | succ j ih =>
    obtain ⟨p⟩ := ih
    obtain ⟨s⟩ := have_sweep hDA B S hs hi p.next p.nextA t p.out
    refine ⟨⟨s.out,max p.height s.height,max p.limit s.limit,p.offsets ∪ s.offsets,s.next,
      ?_,s.nextA,?_⟩⟩
    · intro a ha
      exact (Finset.mem_union.mp ha).elim (p.inA a) (s.inA a)
    intro m hm R hr t' ht F hF X _ Y _ f h W
    have hm' := (le_max_right _ _).trans hm
    obtain ⟨U,L,η,hl,hη,htr,hplay⟩ := s.play R (hm'.trans hr) t'
      ((le_max_right _ _).trans ht) F (Finset.subset_union_right.trans hF) X Y f h W
    obtain ⟨q,hq,hg⟩ := p.run m ((le_max_left _ _).trans hm) R hr t'
      ((le_max_left _ _).trans ht) F (Finset.subset_union_left.trans hF) X Y f h U
    obtain ⟨w,hw,hb,he⟩ := hplay q hq
    exact ⟨w,hb,growth_next hg hw he hm' hl hη htr⟩

def ShortAt (B : Alphabet D) (f : X → Y) (t t' : ℕ) (h V : Finset G) (k : ℕ)
    (Y₀ : X → Prop) (x : X) :=
  ∀ d, Route B Y₀ (k+1) x d → ∃ a, Route B Y₀ k x a ∧
    f (a • x) = f (d • x) ∧ B.K f t' h (a • x) = B.K f t' h (d • x)

structure Stage (A : Subgroup G) (B : Alphabet D) (S : Finset G) (t : ℕ) where
  t' : ℕ
  le : t ≤ t'
  length : ℕ
  offsets : Finset G
  inA : ∀ g ∈ offsets, g ∈ A
  run : ∀ F : Finset G, offsets ⊆ F →
    ∀ (X : Type u) [MulAction G X] (Y : Type) [Finite Y] (f : X → Y) (h : Finset G),
    ∃ p : Paint D f S F, ∀ᶠ V : Finset G in atTop, ∀ x, Good B f t t' h V x →
      ShortAt B f t t' h V length (clear p) x

theorem stage [Group.FG D] (hDA : D ≤ A) (B : Alphabet D) (S : Finset G)
    (hs : 1 ∈ S) (hi : ∀ s ∈ S, s⁻¹ ∈ S) (t : ℕ) :
    Nonempty (Stage A B S t) := by
  obtain ⟨s⟩ := progress hDA B S hs hi t (Fintype.card (↥S × ↥S)+1)
  let m := s.height
  let k := B.count (m+m)
  let R := m+k+2
  let t' := max s.limit t
  refine ⟨⟨t',le_max_right _ _,k,s.offsets,s.inA,?_⟩⟩
  intro F hF X _ Y _ f h
  obtain ⟨p,_,hg⟩ := s.run m le_rfl R (by unfold R; omega) t' (le_max_left _ _)
    F hF X Y f h ∅
  refine ⟨p,?_⟩
  filter_upwards [growth_finish hg,B.flat (clear_r p) t R,
    B.flat ((reads_id G f).pair (B.k_reads f t' h)) t R] with V hb hf hi' x hx d hd
  have hu : Route B (clear p) (k+1) ((1:D) • x) d := by simpa using hd
  obtain ⟨a,ha,he⟩ := window_shorten hu (word_one _ 0) (by unfold R; omega)
    le_rfl (by unfold R; omega) (hf x) (hb x hx) le_rfl
  rw [one_smul] at ha
  exact ⟨a,ha,Prod.mk.inj (hi' x a d (B.mono (by unfold R; omega) ha.word)
    (B.mono (by unfold R; omega) hd.word) he)⟩

end SolvableHyperfinite.Grid
end
end

/- Source module SolvableProof.GridAccept -/
section
set_option maxHeartbeats 1600000
noncomputable section
namespace SolvableHyperfinite.Grid
open MetabelianHyperfinite Cut PaletteWord Filter LocalHirschHyperfinite Alphabet Paint
open scoped Classical Pointwise IsMulCommutative

universe u
variable {G X : Type u} {Y : Type} [Group G] [Countable G] [MulAction G X]
  {D H : Subgroup G} [IsMulCommutative D] [IsMulCommutative H]
  {B : Alphabet D} {S : Finset G} {C : Alphabet H}
  {E : Bridge B S C} {K : Subgroup H} {N t b : ℕ} {f : X → Y} {eligible : X → Prop}


variable {Z : X → Prop} {h V W : Finset G} {t' i k : ℕ} {x : X} {d : D}

def Accept (B : Alphabet D) (f : X → Y) (t t' : ℕ) (h V : Finset G) (i k : ℕ)
    (Z : X → Prop) (x : X) :=
  dim (B.K f t V x) = i ∧
  ∀ a, Route B Z k x a → spanQ (B.K f t' h (a • x)) ≤ spanQ (B.K f t V x)

theorem reads_accept (B : Alphabet D) (f : X → Y) (t t' : ℕ) (h V : Finset G) (i k : ℕ)
    (hr : Reads G f Z) : Reads G f (Accept B f t t' h V i k Z) := by
  have hp := reads_pi (u := fun x (a : B.F k) => B.K f t' h (a.val • x))
    (fun a => (B.k_reads f t' h).move a.val.val)
  refine reads_lift ((B.k_reads f t V).pair ((reads_route B hr k).pair hp)) ?_
  intro x y he
  obtain ⟨he₁,he₂,he₃⟩ := Prod.mk.inj he |>.imp_right Prod.mk.inj
  unfold Accept
  rw [he₁,he₂]
  refine propext (and_congr_right (fun _ => forall_congr' (fun a =>
    forall_congr' (fun ha => ?_))))
  have h₁ : B.K f t' h (a • x) = B.K f t' h (a • y) := congrFun he₃ ⟨a,B.mem.mpr ha.word⟩
  rw [h₁]

theorem Accept.good (hx : Accept B f t t' h V i k Z x) (hz : Z x) :
    Good B f t t' h V x := by simpa [Good] using hx.2 1 (Route.refl hz)

theorem more_periods (B : Alphabet D) (t' k : ℕ) (f : X → Y) (W : Finset G) :
    ∀ᶠ h : Finset G in atTop, ∀ x (d : D), B.W k d → B.K f t' h (d • x) ≤ B.K f t' W x := by
  filter_upwards [k_moves B k f W] with h hv x d hd
  apply Subgroup.closure_mono
  intro a ha
  obtain ⟨hw,hh⟩ := B.small_mem.mp ha
  have ht := hv _ _ (B.inverse hd) a hh
  refine B.small_mem.mpr ⟨hw,?_⟩
  change Agree f W (a.val • d.val⁻¹ • d.val • x) (d.val⁻¹ • d.val • x) at ht
  rwa [inv_smul_smul] at ht

theorem gain [Group.FG D] (hi : i ≤ dim (B.K f t V x))
    (ht : t ≤ t') (hV : h ⊆ V)
    (hm : ∀ x (d : D), B.W k d → B.K f t' h (d • x) ≤ B.K f t' W x)
    (hx : ¬ Accept B f t t' h V i k Z x) :
    i+1 ≤ dim (B.K f t' W x) := by
  have hk : B.K f t V x ≤ B.K f t' W x := by
    have htr := hm x 1 (word_one _ _)
    rw [one_smul] at htr
    exact (B.k_mono ht hV).trans htr
  have hl := spanQ_mono hk
  have hg := dim_mono hl
  by_contra! hn
  apply hx
  refine ⟨by omega,?_⟩
  intro a ha
  rw [spanQ_eq hl (by omega)]
  exact spanQ_mono (hm x a ha.word)

theorem Accept.transfer [Group.FG D] (hx : Accept B f t t' h V i k Z x)
    (ht : t ≤ t') (hV : h ⊆ V) (sh : ShortAt B f t t' h V k Z x)
    (hd : B.W 1 d) (hz : Z x) (hz' : Z (d • x))
    (hi : i ≤ dim (B.K f t V (d • x))) :
    Accept B f t t' h V i k Z (d • x) := by
  have h (a : D) (ha : Route B Z k (d • x) a) :
      spanQ (B.K f t' h (a • d • x)) ≤ spanQ (B.K f t V x) := by
    obtain ⟨w,hw,_,he⟩ := sh _ (Route.extend hz hd ha)
    rw [← mul_smul,← he]
    exact hx.2 w hw
  have hle : spanQ (B.K f t V (d • x)) ≤ spanQ (B.K f t V x) := by
    refine (spanQ_mono (B.k_mono ht hV)).trans ?_
    simpa using h 1 (Route.refl hz')
  have hi' := hx.1
  have he := spanQ_eq hle (hi'.le.trans hi)
  exact ⟨le_antisymm ((dim_mono hle).trans hi'.le) hi,fun a ha => (h a ha).trans he.ge⟩

def Values (B : Alphabet D) (f : X → Y) (k : ℕ) (Z : X → Prop) (x : X) : Set Y :=
  {y | ∃ a, Route B Z k x a ∧ f (a • x) = y}

theorem values_r (B : Alphabet D) (f : X → Y) (k : ℕ) (hr : Reads G f Z) :
    Reads G f (Values B f k Z) := by
  have h := reads_pi (u := fun x (a : B.F k) => f (a.val • x))
    (fun a => (reads_id G f).move a.val.val)
  refine reads_lift ((reads_route B hr k).pair h) ?_
  intro x y he
  obtain ⟨he₁,he₂⟩ := Prod.mk.inj he
  ext z
  simp only [Values,Set.mem_ofPred_eq,he₁]
  refine exists_congr (fun a => and_congr_right (fun ha => ?_))
  rw [show f (a • x) = f (a • y) from congrFun he₂ ⟨a,B.mem.mpr ha.word⟩]

theorem value_subset (sh : ShortAt B f t t' h V k Z x) (hz : Z x) (hd : B.W 1 d) :
    Values B f k Z (d • x) ⊆ Values B f k Z x := by
  rintro _ ⟨a,ha,rfl⟩
  obtain ⟨w,hw,he,_⟩ := sh _ (Route.extend hz hd ha)
  exact ⟨w,hw,by rw [he,mul_smul]⟩

theorem choose_value (B : Alphabet D) (f : X → Y) (k : ℕ) (hr : Reads G f Z) :
    ∃ r : X → D, Reads G f r ∧ (∀ x, B.W k (r x)) ∧
      ∀ x y, Z x → Z y → Values B f k Z x = Values B f k Z y →
        f (r x • x) = f (r y • y) := by
  let chosen (U : Set Y) (z : Y) : Prop := ∀ h : U.Nonempty, z = h.choose
  have h (x : X) : ∃ a : B.F k, chosen (Values B f k Z x) (f (a.val • x)) := by
    by_cases hu : (Values B f k Z x).Nonempty
    · obtain ⟨a,ha,he⟩ := hu.choose_spec
      exact ⟨⟨a,B.mem.mpr ha.word⟩,fun _ => he⟩
    · exact ⟨⟨1,B.mem.mpr (word_one _ _)⟩,fun he => (hu he).elim⟩
  obtain ⟨u,hu,hc⟩ := reads_choose
    (p := fun x (a : B.F k) => chosen (Values B f k Z x) (f (a.val • x)))
    (fun a => ((values_r B f k hr).pair ((reads_id G f).move a.val.val)).comp
      (fun z => chosen z.1 z.2)) h
  refine ⟨_,hu.comp Subtype.val,fun x => B.mem.mp (u x).property,?_⟩
  intro x y hx hy he
  have hn : (Values B f k Z x).Nonempty := ⟨_,1,Route.refl hx,rfl⟩
  have he' := hc y
  rw [← he] at he'
  exact (hc x hn).trans (he' hn).symm

end SolvableHyperfinite.Grid
end
end

/- Source module SolvableProof.GridTower -/
section
set_option maxHeartbeats 1600000
noncomputable section
namespace SolvableHyperfinite.Grid
open MetabelianHyperfinite Cut PaletteWord Filter LocalHirschHyperfinite Alphabet Paint
open scoped Classical Pointwise IsMulCommutative

universe u
variable {G X : Type u} {Y : Type} [Group G] [Countable G] [MulAction G X]
  {D H : Subgroup G} [IsMulCommutative D] [IsMulCommutative H]
  {B : Alphabet D} {S : Finset G} {C : Alphabet H}
  {E : Bridge B S C} {K : Subgroup H} {N t b : ℕ} {f : X → Y} {eligible : X → Prop}


variable {A : Subgroup G} [A.Normal] [IsMulCommutative A]
  {n i : ℕ} {F V W h : Finset G} {L : Finset D}

structure Stack (B : Alphabet D) (S F : Finset G) (L : Finset D)
    (n i t : ℕ) (f : X → Y) (V : Finset G) where
  patches : Fin n → Paint D f S F
  r : X → D
  rr : Reads G f r
  mem : ∀ x, r x ∈ L
  agree : ∀ x (d : D), B.W 1 d →
    (∀ j, clear (patches j) x) → (∀ j, clear (patches j) (d • x)) →
    i ≤ dim (B.K f t V x) → i ≤ dim (B.K f t V (d • x)) →
    f (r x • x) = f (r (d • x) • d • x)

theorem add_stage [Group.FG D] (s : Stage A B S t)
    (hF : s.offsets ⊆ F) (hL : B.F s.length ⊆ L)
    [Finite Y] (f : X → Y) (tail : Stack B S F L n (i+1) s.t' f W) :
    ∃ V, Nonempty (Stack B S F L (n+1) i t f V) := by
  obtain ⟨h,hh⟩ := (more_periods B s.t' s.length f W).exists
  obtain ⟨p,hp⟩ := s.run F hF X Y f h
  obtain ⟨V,hv,hsub⟩ := (hp.and (eventually_ge_atTop h)).exists
  obtain ⟨r,hr,hw,he⟩ := choose_value B f s.length (clear_r p)
  let ok := Accept B f t s.t' h V i s.length (clear p)
  have ho : Reads G f ok := reads_accept B f _ _ _ _ _ _ (clear_r p)
  let v := fun x => if ok x then r x else tail.r x
  let q : Fin (n+1) → Paint D f S F := Fin.cases p tail.patches
  have hm (x : X) : v x ∈ L := by
    unfold v
    split
    · exact hL (B.mem.mpr (hw x))
    · exact tail.mem x
  refine ⟨V,⟨⟨q,v,Reads.by_cases ho hr tail.rr,hm,?_⟩⟩⟩
  intro x d hd h₁ h₂ hix hiy
  have hx : clear p x := by simpa only [q,Fin.cases_zero] using h₁ 0
  have hy : clear p (d • x) := by simpa only [q,Fin.cases_zero] using h₂ 0
  have transfer (y : X) (a : D) (ha : B.W 1 a) (hy : clear p y) (hz : clear p (a • y))
      (hi : i ≤ dim (B.K f t V (a • y))) (hy' : ok y) : ok (a • y) :=
    Accept.transfer hy' s.le hsub (hv y (Accept.good hy' hy)) ha hy hz hi
  have hd' := B.inverse hd
  by_cases hox : ok x
  · have hoy := transfer x d hd hx hy hiy hox
    have hs := hv x (Accept.good hox hx)
    have hs' := hv (d • x) (Accept.good hoy hy)
    simp only [v,if_pos hox,if_pos hoy]
    apply he x _ hx hy
    exact Set.Subset.antisymm (by simpa only [inv_smul_smul] using value_subset hs' hy hd')
      (value_subset hs hx hd)
  · have hoy : ¬ ok (d • x) := by
      intro h'
      have ht := transfer _ _ hd' hy (by simpa only [inv_smul_smul] using hx)
        (by simpa only [inv_smul_smul] using hix) h'
      rw [inv_smul_smul] at ht
      exact hox ht
    simp only [v,if_neg hox,if_neg hoy]
    exact tail.agree x d hd (fun j => by simpa only [q,Fin.cases_succ] using h₁ j.succ)
      (fun j => by simpa only [q,Fin.cases_succ] using h₂ j.succ)
      (gain hix s.le hsub hh hox) (gain hiy s.le hsub hh hoy)

theorem tower [Group.FG D] (hDA : D ≤ A) (B : Alphabet D) (S : Finset G)
    (hs : 1 ∈ S) (hi : ∀ s ∈ S, s⁻¹ ∈ S) (n i t : ℕ) (hi' : abelianRank D < i+n) :
    ∃ (F : Finset G) (L : Finset D), (∀ a ∈ F, a ∈ A) ∧
      ∀ (F' : Finset G) (L' : Finset D), F ⊆ F' → L ⊆ L' →
      ∀ (X : Type u) [MulAction G X] (Y : Type) [Finite Y] (f : X → Y),
        ∃ V, Nonempty (Stack B S F' L' n i t f V) := by
  induction n generalizing i t with
  | zero =>
    refine ⟨∅,{1},by simp,?_⟩
    intro F L hf hl X _ Y _ f
    refine ⟨∅,⟨⟨Fin.elim0,fun _ => 1,reads_const _ _ _,fun _ => hl (by simp),?_⟩⟩⟩
    intro x d hd hx hy h _
    have he := h.trans (dim_le _)
    omega
  | succ n ih =>
    obtain ⟨s⟩ := stage hDA B S hs hi t
    obtain ⟨F,L,hF,h⟩ := ih (i+1) s.t' (by omega)
    refine ⟨s.offsets ∪ F,B.F s.length ∪ L,?_,?_⟩
    · intro a ha
      exact (Finset.mem_union.mp ha).elim (s.inA a) (hF a)
    intro F' L' h₁ h₂ X _ Y _ f
    obtain ⟨W,⟨tail⟩⟩ := h F' L' (Finset.subset_union_right.trans h₁)
      (Finset.subset_union_right.trans h₂) X Y f
    exact add_stage s (Finset.subset_union_left.trans h₁) (Finset.subset_union_left.trans h₂)
      f tail

end SolvableHyperfinite.Grid
end
end

/- Source module SolvableProof.Grid -/
section
set_option maxHeartbeats 1500000
noncomputable section
namespace SolvableHyperfinite.Grid

open MetabelianHyperfinite Paint
open scoped Classical Pointwise IsMulCommutative
universe u
variable {G X : Type u} {Y : Type} [Group G] [Countable G] [MulAction G X]

def size (D : Subgroup G) := (abelianRank D+1)*2^abelianRank D

theorem size_pos (D : Subgroup G) : 0 < size D := by unfold size; positivity

/-- A finite rule. Outside the exceptional patches the representative
handles the horizontal test F, and each patch handles the ambient test S. -/
structure Rule (f : X → Y) (F S L₀ L₁ : Finset G) (k : ℕ) where
  extra : Fin k → Patch f S L₁
  rep : X → G
  rr : Reads G f rep
  mem : ∀ x, rep x ∈ L₀
  agree : ∀ x d, d ∈ F →
    (∀ j, ¬ (extra j).supp x) → (∀ j, ¬ (extra j).supp (d • x)) →
    f (rep x • x) = f (rep (d • x) • d • x)

variable {D A : Subgroup G}

/-- The finite-observation grid theorem. In particular both lists of
moves and the family count are chosen before the alphabet, action or input. -/
theorem grid [A.Normal] [IsMulCommutative A] (hDA : D ≤ A) (hD : D.FG)
    (F S : Finset G) (hF : ∀ g ∈ F, g ∈ D) :
    ∃ L₀ L₁ : Finset G, (∀ g ∈ L₀, g ∈ D) ∧ (∀ g ∈ L₁, g ∈ A) ∧
      ∀ (X : Type u) [MulAction G X] (Y : Type) [Finite Y] (f : X → Y),
        Nonempty (Rule f F S L₀ L₁ (size D)) := by
  letI : IsMulCommutative D := isMulCommutative_subgroup_le hDA
  letI : Group.FG D := (Group.fg_iff_subgroup_fg D).mpr hD
  obtain ⟨B,hB⟩ := alphabet F hF
  let S' := insert 1 (S ∪ S⁻¹)
  have hS : S ⊆ S' := fun _ h => Finset.mem_insert_of_mem (Finset.mem_union_left _ h)
  have hi (s : G) (hs : s ∈ S') : s⁻¹ ∈ S' := by
    rcases Finset.mem_insert.mp hs with rfl|h
    · simp [S']
    apply Finset.mem_insert_of_mem
    rcases Finset.mem_union.mp h with h|h
    · exact Finset.mem_union_right _ (Finset.inv_mem_inv h)
    · exact Finset.mem_union_left _ (Finset.mem_inv'.mp h)
  obtain ⟨L₁,L,h₁,h⟩ := tower hDA B S' (by simp [S']) hi (abelianRank D+1) 0 1 (by omega)
  refine ⟨L.image D.subtype,L₁,?_,h₁,?_⟩
  · intro g hg
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hg
    exact d.property
  intro X _ Y _ f
  obtain ⟨V,⟨w⟩⟩ := h L₁ L (fun _ h => h) (fun _ h => h) X Y f
  let I := Fin (abelianRank D+1) × Parity D
  have hCard : Fintype.card I = size D := by
    simp only [I,Parity,Axis,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,size]
  let e := Fintype.equivFinOfCardEq hCard
  let p (i : Fin (size D)) := w.patches (e.symm i).1 (e.symm i).2
  let q (i : Fin (size D)) : Patch f S L₁ :=
    ⟨(p i).supp,(p i).rep,(p i).sr,(p i).rr,(p i).inList,
      fun x s hs => (p i).same x s (hS hs)⟩
  have clr (x : X) (h : ∀ i, ¬ (q i).supp x) (j) : clear (w.patches j) x := by
    intro β
    simpa only [q,p,Equiv.symm_apply_apply] using h (e (j,β))
  refine ⟨⟨q,_,w.rr.comp D.subtype,fun x => Finset.mem_image_of_mem _ (w.mem x),?_⟩⟩
  intro x d hd hx hy
  obtain ⟨a,ha,rfl⟩ := hB d hd
  exact w.agree x a (isWord_single ha) (clr _ hx) (clr _ hy) (Nat.zero_le _) (Nat.zero_le _)

end SolvableHyperfinite.Grid
end
end

/- Source module SolvableProof.Borel -/
section
set_option maxHeartbeats 800000
noncomputable section

namespace SolvableHyperfinite

open Set Filter
open scoped Classical

variable {X Y Z U I J : Type*} [MeasurableSpace X]

/-- Convenient predicate notation for countable Boolean operations. -/
abbrev BM (p : X → Prop) : Prop := MeasurableSet {x | p x}

namespace BM

variable {p q : X → Prop}

theorem const (P : Prop) : BM (fun _ : X => P) := MeasurableSet.const _

theorem neg (h : BM p) : BM (fun x => ¬ p x) := h.compl

theorem conj (h : BM p) (h' : BM q) : BM (fun x => p x ∧ q x) := h.inter h'

theorem disj (h : BM p) (h' : BM q) : BM (fun x => p x ∨ q x) := h.union h'

theorem imp (h : BM p) (h' : BM q) : BM (fun x => p x → q x) := by
  simpa only [imp_iff_not_or] using h.neg.disj h'

theorem iff (h : BM p) (h' : BM q) : BM (fun x => p x ↔ q x) := by
  simpa only [iff_iff_implies_and_implies] using (h.imp h').conj (h'.imp h)

theorem of_iff (h : BM p) (e : ∀ x, p x ↔ q x) : BM q := by
  have h' : p = q := funext (fun x => propext (e x))
  rwa [← h']

theorem all [Countable I] {r : X → I → Prop}
    (hr : ∀ i, BM (fun x => r x i)) : BM (fun x => ∀ i, r x i) := by
  change MeasurableSet {x | ∀ i, r x i}
  rw [ofPred_forall]
  exact MeasurableSet.iInter hr

theorem ex [Countable I] {r : X → I → Prop}
    (hr : ∀ i, BM (fun x => r x i)) : BM (fun x => ∃ i, r x i) := by
  change MeasurableSet {x | ∃ i, r x i}
  rw [ofPred_exists]
  exact MeasurableSet.iUnion hr

theorem eventually {r : X → ℕ → Prop}
    (hr : ∀ i, BM (fun x => r x i)) : BM (fun x => ∀ᶠ n in atTop, r x n) := by
  simp only [eventually_atTop]
  exact BM.ex fun _ => BM.all fun j => (BM.const _).imp (hr j)

theorem pull [MeasurableSpace Y] {p : Y → Prop} {f : X → Y} (h : BM p)
    (hf : Measurable f) : BM (fun x => p (f x)) := hf h

theorem eq [MeasurableSpace Y] [MeasurableEq Y] {f g : X → Y}
    (hf : Measurable f) (hg : Measurable g) : BM (fun x => f x = g x) :=
  measurableSet_eq_fun hf hg

theorem bool [DecidablePred p] (h : BM p) : Measurable (fun x => decide (p x)) := by
  have he : (fun x => decide (p x)) = (fun x => if p x then true else false) := by
    funext x
    by_cases hx : p x <;> simp [hx]
  rw [he]
  exact Measurable.ite h measurable_const measurable_const

theorem code {f : X → I} [MeasurableSpace I] [MeasurableSingletonClass I]
    (hf : Measurable f) (i : I) : BM (fun x => f x = i) :=
  hf (measurableSet_singleton _)

theorem test {f : X → I} [MeasurableSpace I] [Countable I] [MeasurableSingletonClass I]
    (hf : Measurable f) (r : I → Prop) : BM (fun x => r (f x)) :=
  hf ((Set.to_countable _).measurableSet)

theorem test₂ [MeasurableSpace I] [MeasurableSpace J] [Countable I] [Countable J]
    [MeasurableSingletonClass I] [MeasurableSingletonClass J] {f : X → I} {g : X → J}
    (hf : Measurable f) (hg : Measurable g) (r : I → J → Prop) :
    BM (fun x => r (f x) (g x)) :=
  BM.test (hf.prodMk hg) (fun z => r z.1 z.2)

theorem index [MeasurableSpace I] [Countable I] [MeasurableSingletonClass I]
    {f : X → I} {r : X → I → Prop} (hf : Measurable f)
    (hr : ∀ i, BM (fun x => r x i)) : BM (fun x => r x (f x)) :=
  (BM.ex (r := fun x i => f x = i ∧ r x i)
    (fun i => (BM.code hf i).conj (hr i))).of_iff (by simp)

end BM

variable [MeasurableSpace Y]

theorem pick_meas [MeasurableSpace I] [Countable I] [MeasurableSingletonClass I]
    {f : X → I} {g : X → I → Y} (hf : Measurable f)
    (hg : ∀ i, Measurable (fun x => g x i)) : Measurable (fun x => g x (f x)) :=
  (measurable_from_prod_countable_left (f := fun z : X × I => g z.1 z.2) hg).comp
    (measurable_id.prodMk hf)

theorem count_map [MeasurableSpace I] [Countable I] [MeasurableSingletonClass I]
    {f : X → I} (hf : Measurable f) (g : I → Y) : Measurable (fun x => g (f x)) :=
  (measurable_of_countable g).comp hf

theorem count_map₂ [MeasurableSpace I] [MeasurableSpace J] [Countable I] [Countable J]
    [MeasurableSingletonClass I] [MeasurableSingletonClass J] {f : X → I} {g : X → J}
    (hf : Measurable f) (hg : Measurable g) (r : I → J → Y) :
    Measurable (fun x => r (f x) (g x)) :=
  count_map (hf.prodMk hg) (fun z => r z.1 z.2)

theorem measurable_by_fibers [Countable Y] {f : X → Y}
    (h : ∀ y, BM (fun x => f x = y)) : Measurable f := by
  intro s _
  have he : f ⁻¹' s = ⋃ y : s, {x | f x = y.val} := by ext; simp
  rw [he]
  exact MeasurableSet.iUnion (fun i => h i.val)

/-- Least natural witness with an explicit fallback. -/
def first (p : ℕ → Prop) : ℕ := if h : ∃ i, p i then Nat.find h else 0

theorem first_spec {p : ℕ → Prop} (h : ∃ i, p i) : p (first p) := by
  rw [first,dif_pos h]
  exact Nat.find_spec h

theorem first_le {p : ℕ → Prop} {i : ℕ} (h : p i) : first p ≤ i := by
  rw [first,dif_pos (show ∃ i, p i from ⟨i,h⟩)]
  exact Nat.find_min' _ h

theorem first_min {p : ℕ → Prop} {i : ℕ} (h : i < first p) : ¬ p i :=
  fun hi => (Nat.not_le_of_gt h) (first_le hi)

theorem first_meas {r : X → ℕ → Prop} (h : ∀ i, BM (fun x => r x i)) :
    Measurable (fun x => first (r x)) := by
  let s := fun x i => r x i ∨ ¬ ∃ j, r x j
  have he (x : X) : ∃ i, s x i := by
    by_cases h : ∃ i, r x i
    · exact ⟨_,Or.inl h.choose_spec⟩
    · exact ⟨0,Or.inr h⟩
  have heq : (fun x => first (r x)) = (fun x => Nat.find (he x)) := by
    funext x
    by_cases hx : ∃ i, r x i
    · exact le_antisymm (first_le ((Nat.find_spec (he x)).resolve_right (not_not.mpr hx)))
        (Nat.find_min' _ (Or.inl (first_spec hx)))
    · rw [first,dif_neg hx]
      exact (Nat.eq_zero_of_le_zero (Nat.find_min' _ (Or.inr hx : s x 0))).symm
  rw [heq]
  exact measurable_find he (fun k => (h k).disj (BM.ex h).neg)

end SolvableHyperfinite
end
end

/- Source module SolvableProof.Records -/
section
set_option maxHeartbeats 1100000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise
variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X] [MeasurableConstSMul G X]


/-- An equivariant system of binary records. At each date the zeroth
entry indicates activation. All other entries are read only through
the index given by the previous update. -/
structure Log (G X : Type*) [Group G] [MeasurableSpace X] where
  L : ProperIntegerLength G
  bit : X → ℕ → ℕ → Bool
  borel : ∀ t j, Measurable (fun x => bit x t j)
  default : ∀ x t, bit x t 0 ≠ true → ∀ j, bit x t j = false

namespace Log


variable (D : Log G X)

def onAt (x : X) (t : ℕ) := D.bit x t 0 = true
def Full (x : X) (t r : ℕ) := ∀ v : G, D.L.len v ≤ r → D.onAt (v • x) t

def Block (x : X) (t l R : ℕ) :=
  ∀ s, t < s+l → s ≤ t → D.Full x s R

def Recurs (x : X) :=
  ∀ C l a : ℕ, ∃ b ≥ a, ∀ t, b < t → t ≤ b+l → D.Full x t (C*t^2)

def Opening (N : ℕ) (x : X) (t : ℕ) :=
  2*N ≤ t ∧ D.Block x t N N

def Hit (N : ℕ) (x : X) (h t : ℕ) :=
  ∃ v : G, N * D.L.len v ≤ h^2 ∧ D.onAt (v • x) t

def Agree (N : ℕ) (x y : X) (h t : ℕ) :=
  ∀ v : G, N * D.L.len v ≤ h^2 →
    ∀ j, j ≤ h → D.bit (v • x) t j = D.bit (v • y) t j

/-- Reachability allows us to skip any number of intermediate updates.
The maximal-state scan reads the union of the queries of these paths. -/
inductive Reach (N : ℕ) (x : X) : ℕ → Prop
  | start {t : ℕ} (opened : D.Opening N x t) : Reach N x t
  | renew {h t : ℕ} (seen : Reach N x h) (lt : h < t) (hit : D.Hit N x h t) :
      Reach N x t

def Pass (N : ℕ) (x y : X) :=
  ∀ h, D.Reach N x h → ∀ t, h < t → D.Agree N x y h t

def P (N : ℕ) (x y : X) := D.Pass N x y ∧ D.Pass N y x
def Tail (x y : X) := ∃ N, 1 ≤ N ∧ D.P N x y

variable {D}
variable {x y z : X} {N M h t u n : ℕ} {g v : G}


theorem Full.center (hf : D.Full x t n) : D.onAt x t := by
  simpa only [one_smul] using hf 1 (by rw [D.L.len_one]; omega)

theorem Full.smaller (hf : D.Full x t n) (hm : M ≤ n) : D.Full x t M :=
  fun _ hv => hf _ (hv.trans hm)

theorem Full.translate (hf : D.Full x t n) (hm : M+D.L.len g ≤ n) :
    D.Full (g • x) t M := by
  intro v hv
  rw [smul_smul]
  exact hf _ ((D.L.len_mul _ _).trans (by omega))

theorem Full.hit (hf : D.Full x t n) (N h : ℕ) : D.Hit N x h t :=
  ⟨1,by rw [D.L.len_one]; simp,by simpa using hf.center⟩

theorem Block.last (hb : D.Block x t n M) (hp : 1 ≤ n) : D.Full x t M :=
  hb _ (by omega) le_rfl

theorem Block.part {r l : ℕ} (hb : D.Block x t n M) (hr : r ≤ M)
    (hu : u ≤ t) (hl : l+t ≤ n+u) : D.Block x u l r :=
  fun s hs ht => (hb s (by omega) (by omega)).smaller hr

theorem Block.translate (hb : D.Block x t n M) (hr : h+D.L.len g ≤ M) :
    D.Block (g • x) t n h :=
  fun s hs ht => (hb s hs ht).translate hr

theorem Opening.smaller (ho : D.Opening N x t) (hm : M ≤ N) :
    D.Opening M x t := ⟨by have := ho.1; omega,ho.2.part hm le_rfl (by omega)⟩

theorem Hit.mono (hh : D.Hit N x h t) (hm : M ≤ N) (hu : h ≤ u) :
    D.Hit M x u t := by
  obtain ⟨v,hv,hb⟩ := hh
  exact ⟨v,(Nat.mul_le_mul_right _ hm).trans (hv.trans (Nat.pow_le_pow_left hu _)),hb⟩

theorem onAt.hit (hb : D.onAt x t) (N h : ℕ) : D.Hit N x h t :=
  ⟨1,by rw [D.L.len_one]; simp,by simpa using hb⟩

theorem Agree.onAt (ha : D.Agree N x y h t) (hv : N*D.L.len v ≤ h^2) :
    D.onAt (v • x) t ↔ D.onAt (v • y) t := by
  unfold Log.onAt
  rw [ha v hv 0 (Nat.zero_le _)]

theorem Agree.hit (ha : D.Agree N x y h t) (hx : D.Hit N x h t) : D.Hit N y h t := by
  obtain ⟨v,hv,hb⟩ := hx
  exact ⟨v,hv,(ha.onAt hv).mp hb⟩

theorem Agree.symm (ha : D.Agree N x y h t) : D.Agree N y x h t :=
  fun v hv j hj => (ha v hv j hj).symm

theorem Agree.weaken (ha : D.Agree N x y h t) (hm : N ≤ M) (hu : u ≤ h) :
    D.Agree M x y u t :=
  fun v hv j hj => ha v
    ((Nat.mul_le_mul_right _ hm).trans (hv.trans (Nat.pow_le_pow_left hu _))) j (hj.trans hu)

theorem Agree.trans (ha : D.Agree N x y h t) (hb : D.Agree N y z h t) :
    D.Agree N x z h t :=
  fun v hv j hj => (ha v hv j hj).trans (hb v hv j hj)

theorem Agree.blank (hx : ¬D.Hit N x h t) (hy : ¬D.Hit N y h t) :
    D.Agree N x y h t := by
  intro v hv j _
  rw [D.default _ _ (fun b => hx ⟨v,hv,b⟩), D.default _ _ (fun b => hy ⟨v,hv,b⟩)]

theorem Reach.min (hr : D.Reach N x h) : 2*N ≤ h := by
  induction hr with
  | start ho => exact ho.1
  | renew _ ht _ ih => omega

theorem Reach.smaller (hr : D.Reach N x h) (hm : M ≤ N) : D.Reach M x h := by
  induction hr with
  | start ho => exact .start (ho.smaller hm)
  | renew _ ht hh ih => exact .renew ih ht (hh.mono hm le_rfl)

theorem Reach.active (hr : D.Reach N x h) (hn : 1 ≤ N) : ∃ v : G, D.onAt (v • x) h := by
  cases hr with
  | start ho => exact ⟨1,by simpa using (ho.2.last hn).center⟩
  | renew _ _ hh => obtain ⟨v,_,hv⟩ := hh; exact ⟨v,hv⟩

theorem Pass.larger (hp : D.Pass N x y) (hm : N ≤ M) : D.Pass M x y :=
  fun _ hr _ ht => (hp _ (hr.smaller hm) _ ht).weaken hm le_rfl

theorem P.refl (D : Log G X) (N : ℕ) (x : X) : D.P N x x := by
  have hp : D.Pass N x x := fun _ _ _ _ _ _ _ _ => rfl
  exact ⟨hp,hp⟩

theorem P.symm (hp : D.P N x y) : D.P N y x := ⟨hp.2,hp.1⟩
theorem P.larger (hp : D.P N x y) (hm : N ≤ M) : D.P M x y :=
  ⟨hp.1.larger hm,hp.2.larger hm⟩

end Log
end SolvableHyperfinite
end
end

/- Source module SolvableProof.Transport -/
section
set_option maxHeartbeats 1100000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise
variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X] [MeasurableConstSMul G X]

namespace Log

variable {D : Log G X} {x y z : X} {N M h t u n : ℕ} {g v : G}

theorem base_ball (hu : N ≤ h) (hv : D.L.len v ≤ N) : N*D.L.len v ≤ h^2 := by
  rw [sq]
  exact Nat.mul_le_mul hu (hv.trans hu)

theorem Pass.open_later (hp : D.Pass N x y) (hr : D.Reach N x h)
    (hb : D.Block x t M N) (hm : N ≤ M) (ht : h+N ≤ t) :
    D.Opening N y t := by
  have hl := hr.min
  refine ⟨by omega,?_⟩
  intro s hs hu v hv
  exact ((hp _ hr _ (by omega : h < s)).onAt (base_ball (by omega) hv)).mp
    (hb s (by omega) hu v hv)

theorem Reach.cross (hr : D.Reach M x h) (hp : D.Pass N x y) (hm : 2*N ≤ M) :
    D.Reach N y h := by
  induction hr with
  | @start t ho =>
    have ht := ho.1
    have h₁ : D.Opening N x (t-N) :=
      ⟨by omega, ho.2.part (by omega) (by omega) (by omega)⟩
    exact .start (hp.open_later (.start h₁) (ho.2.part (by omega) le_rfl (by omega)
      : D.Block x t M N) (by omega) (by omega))
  | renew hr ht ha ih =>
    have he := hp _ (hr.smaller (by omega)) _ ht
    exact .renew ih ht (he.hit (ha.mono (by omega) le_rfl))

theorem Pass.comp (hp : D.Pass N x y) (hq : D.Pass N y z) (hm : 2*N ≤ M) :
    D.Pass M x z := by
  intro h hr t ht
  exact ((hp _ (hr.smaller (by omega)) _ ht).trans (hq _ (hr.cross hp hm) _ ht)).weaken
    (by omega) le_rfl

theorem P.comp (hp : D.P N x y) (hq : D.P N y z) : D.P (2*N) x z :=
  ⟨hp.1.comp hq.1 le_rfl, hq.2.comp hp.2 le_rfl⟩

theorem P.chain (hp : D.P N x y) (hq : D.P M y z) : D.P (2*max N M) x z :=
  (hp.larger (le_max_left _ _)).comp (hq.larger (le_max_right _ _))

theorem shifted_ball {a b : ℕ} (hh : 2*M ≤ h) (hM : 2*N+b ≤ M) (ha : M*a ≤ h^2) :
    N*(a+b) ≤ h^2 := by
  rcases le_total a b with hab|hab
  · rw [sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  · calc
      _ ≤ N*(a+a) := Nat.mul_le_mul_left N (by omega)
      _ = 2*N*a := by ring
      _ ≤ M*a := Nat.mul_le_mul_right a (by omega)
      _ ≤ h^2 := ha

theorem Reach.pull (hr : D.Reach M (g • x) h) (hm : 2*N+D.L.len g ≤ M) :
    D.Reach N x h := by
  induction hr with
  | @start t ho =>
    have hb := ho.2.translate (g := g⁻¹) (h := N) (by rw [D.L.len_inv]; omega)
    rw [inv_smul_smul] at hb
    exact .start ⟨by have := ho.1; omega,hb.part le_rfl le_rfl (by omega)⟩
  | @renew h t hr ht hh ih =>
    obtain ⟨v,hv,hb⟩ := hh
    rw [smul_smul] at hb
    exact .renew ih ht ⟨v*g,(Nat.mul_le_mul_left _ (D.L.len_mul _ _)).trans
      (shifted_ball hr.min hm hv),hb⟩

theorem Pass.shift (hp : D.Pass N x y) (hm : 2*N+D.L.len g ≤ M) :
    D.Pass M (g • x) (g • y) := by
  intro h hr t ht v hv j hj
  simp only [smul_smul]
  exact hp h (hr.pull hm) t ht (v*g)
    ((Nat.mul_le_mul_left _ (D.L.len_mul _ _)).trans (shifted_ball hr.min hm hv)) j hj

theorem P.shift (hp : D.P N x y) (g : G) :
    D.P (2*N+D.L.len g) (g • x) (g • y) :=
  ⟨hp.1.shift le_rfl,hp.2.shift le_rfl⟩

theorem P.tail (hp : D.P N x y) : D.Tail x y :=
  ⟨N+1,by omega,hp.larger (by omega)⟩

theorem Tail.refl (D : Log G X) (x : X) : D.Tail x x := (P.refl D 0 x).tail

theorem Tail.symm (hp : D.Tail x y) : D.Tail y x := by
  obtain ⟨_,_,hm⟩ := hp
  exact hm.symm.tail

theorem Tail.trans (hp : D.Tail x y) (hq : D.Tail y z) : D.Tail x z := by
  obtain ⟨_,_,hm⟩ := hp
  obtain ⟨_,_,hn⟩ := hq
  exact (hm.chain hn).tail

theorem Tail.shift (hp : D.Tail x y) (g : G) : D.Tail (g • x) (g • y) := by
  obtain ⟨_,_,hm⟩ := hp
  exact (hm.shift g).tail

theorem Recurs.shift (hr : D.Recurs x) (g : G) : D.Recurs (g • x) := by
  intro C l a
  obtain ⟨b,hb,h⟩ := hr (C+1) l (a+D.L.len g)
  refine ⟨b,by omega,?_⟩
  intro t ht hu
  exact (h _ ht hu).translate (by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) t])

theorem Recurs.full_late (hr : D.Recurs x) (R l a : ℕ) :
    ∃ b ≥ a, ∀ t, b < t → t ≤ b+l → D.Full x t R := by
  obtain ⟨b,hb,h⟩ := hr R l (a+1)
  refine ⟨b,by omega,?_⟩
  intro t ht hu
  apply (h _ ht hu).smaller
  exact Nat.le_mul_of_pos_right R (Nat.pow_pos (by omega))

end Log
end SolvableHyperfinite
end
end

/- Source module SolvableProof.Ambient -/
section
set_option maxHeartbeats 850000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

variable {X Z Y : Type*} [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Y]

/-- Ambient countable equivalence used for Borel quantification. -/
structure Ambient (X : Type*) [MeasurableSpace X] where
  link : X → X → Prop
  equiv : Equivalence link
  move : ℕ → X → X
  bm_move : ∀ n, Measurable (move n)
  enum : ∀ x y, link x y ↔ ∃ n, move n x = y

abbrev PairRel (X : Type*) := X → X → Prop
abbrev BR (R : PairRel X) := BM (fun z : X × X => R z.1 z.2)

namespace BR

variable {R S : PairRel X} {f g : Z → X}

theorem pull (h : BR R) (hf : Measurable f) (hg : Measurable g) :
    BM (fun z => R (f z) (g z)) := BM.pull h (hf.prodMk hg)

theorem flip (h : BR R) : BR (fun x y => R y x) := h.pull measurable_snd measurable_fst

theorem diag [MeasurableEq X] : BR (Eq : PairRel X) := BM.eq measurable_fst measurable_snd

theorem both (h : BR R) (h' : BR S) : BR (fun x y => R x y ∧ S x y) := BM.conj h h'
theorem either (h : BR R) (h' : BR S) : BR (fun x y => R x y ∨ S x y) := BM.disj h h'

theorem ex {I : Type*} [Countable I] {p : I → PairRel X} (h : ∀ i, BR (p i)) :
    BR (fun x y => ∃ i, p i x y) := BM.ex h

theorem all {I : Type*} [Countable I] {p : I → PairRel X} (h : ∀ i, BR (p i)) :
    BR (fun x y => ∀ i, p i x y) := BM.all h

end BR

namespace Ambient

variable (A : Ambient X) {x y z : X}

theorem refl : A.link x x := A.equiv.refl x
theorem rev (h : A.link x y) : A.link y x := A.equiv.symm h
theorem join (h : A.link x y) (k : A.link y z) : A.link x z := A.equiv.trans h k
theorem moves (n) (x : X) : A.link x (A.move n x) := (A.enum _ _).mpr ⟨n,rfl⟩

theorem br [MeasurableEq X] : BR A.link :=
  (BM.ex (r := fun p : X × X => fun n => A.move n p.1 = p.2)
    (fun i => BM.eq ((A.bm_move i).comp measurable_fst) measurable_snd)).of_iff
      fun _ => (A.enum _ _).symm

/-- Borel existential quantification, also on a parameter space. -/
theorem ex {f : Z → X} {p : Z → X → Prop} (hf : Measurable f)
    (hp : ∀ g : Z → X, Measurable g → BM (fun z => p z (g z))) :
    BM (fun z => ∃ y, A.link (f z) y ∧ p z y) := by
  apply (BM.ex (r := fun z i => p z (A.move i (f z)))
    fun i => hp _ ((A.bm_move i).comp hf)).of_iff
  intro z
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨_,A.moves i _,hi⟩
  · rintro ⟨y,hy,h⟩
    obtain ⟨i,rfl⟩ := (A.enum _ _).mp hy
    exact ⟨i,h⟩

theorem exists_of {f : Z → X} {p : Z → X → Prop} (hf : Measurable f)
    (ha : ∀ z y, p z y → A.link (f z) y)
    (hp : ∀ g : Z → X, Measurable g → BM (fun z => p z (g z))) :
    BM (fun z => ∃ y, p z y) :=
  (A.ex hf hp).of_iff fun z =>
    ⟨fun ⟨y,_,h⟩ => ⟨y,h⟩,fun ⟨y,h⟩ => ⟨y,ha z y h,h⟩⟩

theorem all {f : Z → X} {p : Z → X → Prop} (hf : Measurable f)
    (hp : ∀ g : Z → X, Measurable g → BM (fun z => p z (g z))) :
    BM (fun z => ∀ y, A.link (f z) y → p z y) := by
  apply (BM.all (r := fun z i => p z (A.move i (f z)))
    fun i => hp _ ((A.bm_move i).comp hf)).of_iff
  intro z
  constructor
  · intro h y hy
    obtain ⟨i,rfl⟩ := (A.enum _ _).mp hy
    exact h i
  · exact fun h i => h _ (A.moves _ _)

theorem forall_of {f : Z → X} {p q : Z → X → Prop} (hf : Measurable f)
    (ha : ∀ z y, p z y → A.link (f z) y)
    (hp : ∀ g : Z → X, Measurable g → BM (fun z => p z (g z)))
    (hq : ∀ g : Z → X, Measurable g → BM (fun z => q z (g z))) :
    BM (fun z => ∀ y, p z y → q z y) :=
  (A.all hf (p := fun z y => p z y → q z y)
    (fun g hg => (hp _ hg).imp (hq _ hg))).of_iff fun z =>
      ⟨fun h y e => h y (ha _ _ e) e, fun h y _ => h y⟩

theorem prop {p : X → Prop} (hp : BM p) :
    BM (fun x => ∃ y, A.link x y ∧ p y) :=
  A.ex measurable_id fun _ h => hp.pull h

def ofMap {I : Type*} [Nonempty I] [Countable I] (R : PairRel X) (he : Equivalence R)
    (v : I → X → X) (hv : ∀ i, Measurable (v i))
    (hi : ∀ x y, R x y ↔ ∃ i, v i x = y) : Ambient X := by
  let e := (exists_surjective_nat I).choose
  have he' : Function.Surjective e := (exists_surjective_nat I).choose_spec
  refine ⟨R,he,fun n => v (e n),fun n => hv _,fun x y => ?_⟩
  rw [hi]
  constructor
  · rintro ⟨i,rfl⟩
    obtain ⟨n,rfl⟩ := he' i
    exact ⟨n,rfl⟩
  · exact fun ⟨n,h⟩ => ⟨e n,h⟩

end Ambient
end SolvableHyperfinite
end
end

/- Source module SolvableProof.LogBorel -/
section
set_option maxHeartbeats 1100000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise
variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X] [MeasurableConstSMul G X]

namespace Log


variable [Countable G] (D : Log G X)

theorem bm_onAt (t : ℕ) : BM (fun x => D.onAt x t) := BM.code (D.borel t 0) true

theorem bm_full (t r : ℕ) : BM (fun x => D.Full x t r) :=
  BM.all fun g => (BM.const _).imp ((D.bm_onAt t).pull (measurable_const_smul g))

theorem bm_block (t l R : ℕ) : BM (fun x => D.Block x t l R) :=
  BM.all fun s => (BM.const _).imp ((BM.const _).imp (D.bm_full s R))

theorem bm_recurs : BM D.Recurs :=
  BM.all fun _ => BM.all fun _ => BM.all fun _ => BM.ex fun _ =>
    (BM.const _).conj (BM.all fun _ => (BM.const _).imp ((BM.const _).imp (D.bm_full _ _)))

theorem bm_opening (N t : ℕ) : BM (fun x => D.Opening N x t) :=
  (BM.const _).conj (D.bm_block t N N)

theorem bm_hit (N h t : ℕ) : BM (fun x => D.Hit N x h t) :=
  BM.ex fun g => (BM.const _).conj ((D.bm_onAt t).pull (measurable_const_smul g))

theorem bm_reach (N t : ℕ) : BM (fun x => D.Reach N x t) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    have hb : BM (fun x => D.Opening N x t ∨
        ∃ a : Fin t, D.Reach N x a ∧ D.Hit N x a t) :=
      (D.bm_opening _ _).disj (BM.ex fun a => (ih a a.isLt).conj (D.bm_hit _ _ _))
    apply hb.of_iff
    intro x
    constructor
    · rintro (ho|⟨a,ha,hb⟩)
      · exact .start ho
      · exact .renew ha a.isLt hb
    · intro h
      cases h with
      | start ho => exact Or.inl ho
      | renew ha hlt hh => exact Or.inr ⟨⟨_,hlt⟩,ha,hh⟩

variable {Z : Type*} [MeasurableSpace Z] {f g : Z → X}

theorem bm_agree (hf : Measurable f) (hg : Measurable g) (N h t) :
    BM (fun z => D.Agree N (f z) (g z) h t) :=
  BM.all fun v => (BM.const _).imp (BM.all fun j => (BM.const _).imp
    (BM.eq ((D.borel t j).comp ((measurable_const_smul v).comp hf))
      ((D.borel t j).comp ((measurable_const_smul v).comp hg))))

theorem bm_pass (hf : Measurable f) (hg : Measurable g) (N) :
    BM (fun z => D.Pass N (f z) (g z)) :=
  BM.all fun h => ((D.bm_reach N h).pull hf).imp
    (BM.all fun t => (BM.const _).imp (D.bm_agree hf hg _ _ _))

theorem bm_p (hf : Measurable f) (hg : Measurable g) (N) :
    BM (fun z => D.P N (f z) (g z)) :=
  (D.bm_pass hf hg N).conj (D.bm_pass hg hf N)

theorem bm_tail (hf : Measurable f) (hg : Measurable g) :
    BM (fun z => D.Tail (f z) (g z)) :=
  BM.ex fun n => (BM.const _).conj (D.bm_p hf hg n)

end Log
end SolvableHyperfinite
end
end

/- Source module SolvableProof.System -/
section
set_option maxHeartbeats 1100000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  [MeasurableConstSMul G X]


/-- An ambient countable Borel relation containing the action, equipped with
equivariant recurrent activation data. -/
structure Sys (G X : Type*) [Group G] [MulAction G X] [MeasurableSpace X]
    extends Log G X, Ambient X where
  orbit : ∀ g : G, ∀ x : X, link x (g • x)
  live : ∀ x, toLog.Recurs x

namespace Sys

variable (D : Sys G X)

structure Move (N : ℕ) (x : X) (g : G) (y : X) : Prop where
  ambient : D.link x y
  pass : D.P N y (g • x)

structure Goes (x : X) (g : G) (y : X) : Prop where
  ambient : D.link x y
  pass : D.Tail y (g • x)

structure J (p : ℕ) (x : X) (g : G) (y : X) : Prop where
  front : D.Move (12^p) x g y
  back : D.Move (12^p) y g⁻¹ x
  len : D.L.len g ≤ p
  small : p = 0 → x = y ∧ g = 1

def U (p : ℕ) (x y : X) := ∃ g, D.J p x g y
def E (x y : X) := ∃ g, D.Goes x g y

variable {D : Sys G X} {x y z : X} {p q n m N M : ℕ} {a b g f s : G}

theorem Move.goes (h : D.Move N x g y) : D.Goes x g y := ⟨h.ambient,h.pass.tail⟩

theorem Move.refl (D : Sys G X) (x : X) (N) : D.Move N x 1 x :=
  ⟨D.refl,by rw [one_smul]; exact .refl _ _ _⟩

theorem Move.mono (h : D.Move N x g y) (hle : N ≤ M) : D.Move M x g y :=
  ⟨h.ambient,h.pass.larger hle⟩

theorem Move.rev (h : D.Move N x g y) : D.Move (2*N+D.L.len g) y g⁻¹ x := by
  have hp := h.pass.symm.shift g⁻¹
  rw [inv_smul_smul, D.L.len_inv] at hp
  exact ⟨D.toAmbient.rev h.ambient,hp⟩

theorem Move.join (h : D.Move N x g y) (k : D.Move M y f z) :
    D.Move (2 * max M (2*N+D.L.len f)) x (f*g) z := by
  refine ⟨D.toAmbient.join h.ambient k.ambient,?_⟩
  rw [mul_smul]
  exact k.pass.chain (h.pass.shift f)

theorem Goes.witness (h : D.Goes x g y) : ∃ n, D.Move n x g y := by
  obtain ⟨n,_,hn⟩ := h.pass
  exact ⟨n,h.ambient,hn⟩

theorem Goes.refl (D : Sys G X) (x : X) : D.Goes x 1 x := (Move.refl D x 1).goes

theorem Goes.rev (h : D.Goes x g y) : D.Goes y g⁻¹ x := by
  obtain ⟨n,hn⟩ := h.witness
  exact hn.rev.goes

theorem Goes.join (h : D.Goes x g y) (k : D.Goes y f z) : D.Goes x (f*g) z := by
  obtain ⟨n,hn⟩ := h.witness
  obtain ⟨m,hm⟩ := k.witness
  exact (hn.join hm).goes

theorem Move.j (h : D.Move N x g y) (hp : 1 ≤ p) (hl : 2*N+D.L.len g ≤ p) :
    D.J p x g y := by
  have hw : p ≤ 12^p := p.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide) _)
  exact ⟨h.mono (by omega),h.rev.mono (by omega),by omega,by omega⟩

theorem Goes.cost (h : D.Goes x g y) : ∃ p, D.J p x g y := by
  obtain ⟨n,hn⟩ := h.witness
  exact ⟨_,hn.j (p := 2*n+D.L.len g+1) (by omega) (by omega)⟩

theorem action (D : Sys G X) (g : G) (x : X) (N : ℕ) : D.Move N x g (g • x) :=
  ⟨D.orbit _ _,.refl _ _ _⟩

theorem J.refl (D : Sys G X) (x : X) (p : ℕ) : D.J p x 1 x := by
  refine ⟨Move.refl _ _ _,?_,by rw [D.L.len_one]; omega,fun _ => ⟨rfl,rfl⟩⟩
  rw [inv_one]
  exact Move.refl _ _ _

theorem J.rev (h : D.J p x g y) : D.J p y g⁻¹ x := by
  refine ⟨h.back, by rw [inv_inv]; exact h.front, by rw [D.L.len_inv]; exact h.len,?_⟩
  intro e
  exact ⟨(h.small e).1.symm,by rw [(h.small e).2,inv_one]⟩

theorem J.mono (h : D.J p x g y) (hp : p ≤ q) : D.J q x g y :=
  have hw := Nat.pow_le_pow_right (n := 12) (by decide) hp
  ⟨h.front.mono hw,h.back.mono hw,h.len.trans hp,fun _ => h.small (by omega)⟩

theorem J.product (hp : 1 ≤ p) (hq : 1 ≤ q) (h : D.J p x g y) (k : D.J q y f z) :
    D.Move (12^(p+q)) x (f*g) z := by
  let r := max p q
  have ht : r+1 ≤ p+q := by unfold r; omega
  have hu : 12^(r+1) ≤ (12:ℕ)^(p+q) := Nat.pow_le_pow_right (by decide) ht
  rw [pow_succ] at hu
  have hr : r ≤ 12^r := r.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide) _)
  have h₁ := h.mono (show p ≤ r from le_max_left _ _)
  have h₂ := k.mono (show q ≤ r from le_max_right _ _)
  have hl := h₂.len
  exact (h₁.front.join h₂.front).mono (by omega)

theorem J.join (h : D.J p x g y) (k : D.J q y f z) : D.J (p+q) x (f*g) z := by
  by_cases hp : p = 0
  · obtain ⟨rfl,rfl⟩ := h.small hp
    rw [hp,zero_add,mul_one]
    exact k
  by_cases hq : q = 0
  · obtain ⟨rfl,rfl⟩ := k.small hq
    rw [hq,add_zero,one_mul]
    exact h
  have hl := h.len
  have hr := k.len
  refine ⟨h.product (by omega) (by omega) k,?_,
    (D.L.len_mul _ _).trans (by omega),by omega⟩
  rw [mul_inv_rev,add_comm]
  exact k.rev.product (by omega) (by omega) h.rev

end Sys
end SolvableHyperfinite
end
end

/- Source module SolvableProof.WordTree -/
section
set_option maxHeartbeats 1200000
noncomputable section

namespace SolvableHyperfinite.Overlap
open scoped Classical

open LocalHirschHyperfinite.FiniteNeighborColoring

variable {p : ℕ}


abbrev Rows (p : ℕ) := ℕ → ℤ → Fin p

/-- Allowed translations between two systems of rows. -/
def Aligned (w w' : Rows p) (δ : ℤ) : Prop :=
  ∀ k : ℕ, ∀ a b : ℤ, a = b+δ → |a| ≤ 5*((k:ℤ)+1) → |b| ≤ 5*((k:ℤ)+1) →
    w k a = w' k b

def Change (w : Rows p) (k : ℕ) (j : ℤ) := w k j ≠ w k (j+1)

def Visible (w : Rows p) (k : ℕ) (r : ℤ) :=
  ∃ j, |j-r| ≤ (k:ℤ)+1 ∧ Change w k j

def rank (w : Rows p) (r : ℤ) (a : ℕ) :=
  first (fun k => a ≤ k ∧ Visible w k r)

def step (i : Fin 2) : ℤ := if i.val = 0 then 1 else -1

theorem steps (i : Fin 2) : step i = 1 ∨ step i = -1 := by
  unfold step
  split <;> simp

theorem step_exists {δ : ℤ} (h : δ = 1 ∨ δ = -1) : ∃ i, step i = δ := by
  rcases h with rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩

/-- Color a finite truncation of the visibility tree from the leaves up. -/
def paint (w : Rows p) : ℕ → ℤ → ℕ → Fin 3
  | 0, _, _ => 0
  | d+1, r, a =>
    let k := rank w r a
    freshColor (d := 2) fun i =>
      if Visible w k (r+step i) then 0 else paint w d (r+step i) (k+1)

variable {w w' : Rows p} {δ r r' : ℤ} {a b k l K : ℕ}

theorem Aligned.swap (h : Aligned w w' δ) : Aligned w' w (-δ) :=
  fun k a b e ha hb => (h k _ _ (by (simp only [abs_le] at * <;> omega)) hb ha).symm

theorem Aligned.change (h : Aligned w w' δ) (k : ℕ)
    (hr : r = r'+δ) (ha : |r| ≤ 3*((k:ℤ)+1)) (hb : |r'| ≤ 3*((k:ℤ)+1)) :
    Change w k r ↔ Change w' k r' := by
  unfold Change
  rw [h k r r' hr (by (simp only [abs_le] at * <;> omega)) (by (simp only [abs_le] at * <;> omega)), h k (r+1) (r'+1) (by (simp only [abs_le] at * <;> omega)) (by (simp only [abs_le] at * <;> omega)) (by (simp only [abs_le] at * <;> omega))]

theorem Aligned.visible (h : Aligned w w' δ) (k : ℕ)
    (hr : r = r'+δ) (ha : |r| ≤ (k:ℤ)+1) (hb : |r'| ≤ (k:ℤ)+1) :
    Visible w k r ↔ Visible w' k r' := by
  constructor
  · rintro ⟨j,hj,hc⟩
    exact ⟨j-δ,by (simp only [abs_le] at * <;> omega),(h.change k (show j = j-δ+δ by (simp only [abs_le] at * <;> omega)) (by (simp only [abs_le] at * <;> omega)) (by (simp only [abs_le] at * <;> omega))).mp hc⟩
  · rintro ⟨j,hj,hc⟩
    exact ⟨j+δ,by (simp only [abs_le] at * <;> omega),(h.change k rfl (by (simp only [abs_le] at * <;> omega)) (by (simp only [abs_le] at * <;> omega))).mpr hc⟩

theorem Aligned.same_rank (h : Aligned w w' δ) (hr : r = r'+δ)
    (ha : |r| ≤ (a:ℤ)+1) (hb : |r'| ≤ (a:ℤ)+1) : rank w r a = rank w' r' a := by
  apply congrArg first
  funext k
  exact propext (and_congr_right fun hk => h.visible k hr (by (simp only [abs_le] at * <;> omega)) (by (simp only [abs_le] at * <;> omega)))

theorem anchored (hw : Change w K 0) (ha : a ≤ K) (hr : |r| ≤ (a:ℤ)) :
    a ≤ rank w r a ∧ rank w r a ≤ K ∧ Visible w (rank w r a) r := by
  have h : a ≤ K ∧ Visible w K r := ⟨ha,0,by (simp only [abs_le] at * <;> omega),hw⟩
  have he := first_spec (p := fun k => a ≤ k ∧ Visible w k r) ⟨K,h⟩
  exact ⟨he.1,first_le (p := fun k => a ≤ k ∧ Visible w k r) h,he.2⟩

theorem paint_stable (hw : Change w K 0) (ha : a ≤ K) (hr : |r| ≤ (a:ℤ))
    (d e : ℕ) (hd : K < a+d) (he : K < a+e) :
    paint w d r a = paint w e r a := by
  induction d generalizing r a e with
  | zero => (simp only [abs_le] at * <;> omega)
  | succ d ih =>
    cases e with
    | zero => (simp only [abs_le] at * <;> omega)
    | succ e =>
      obtain ⟨h₁,h₂,_⟩ := anchored hw ha hr
      simp only [paint]
      apply congrArg freshColor
      funext i
      split
      · rfl
      · rename_i hn
        have hl : rank w r a < K := by
          by_contra! h
          have heq := le_antisymm h₂ h
          apply hn
          rw [heq]
          exact ⟨0,by rcases steps i with H|H <;> (simp only [abs_le] at * <;> omega), hw⟩
        exact ih (by (simp only [abs_le] at * <;> omega)) (by rcases steps i with H|H <;> (simp only [abs_le] at * <;> omega)) e (by (simp only [abs_le] at * <;> omega)) (by (simp only [abs_le] at * <;> omega))

theorem paint_equal (h : Aligned w w' δ) (hr : r = r'+δ)
    (hw : Change w K 0) {K' : ℕ} (hw' : Change w' K' 0)
    (ha : a ≤ K) (hb : b ≤ K') (hx : |r| ≤ (a:ℤ)) (hy : |r'| ≤ (b:ℤ))
    (hk : rank w r a = rank w' r' b) (n : ℕ) :
    paint w n r a = paint w' n r' b := by
  induction n generalizing r r' a b with
  | zero => rfl
  | succ n ih =>
    obtain ⟨hl,hu,_⟩ := anchored hw ha hx
    obtain ⟨hl',hu',_⟩ := anchored hw' hb hy
    simp only [paint,hk]
    apply congrArg freshColor
    funext i
    have he : r+step i = r'+step i+δ := by (simp only [abs_le] at * <;> omega)
    have hx' : |r+step i| ≤ (rank w' r' b : ℤ)+1 := by rcases steps i with H|H <;> (simp only [abs_le] at * <;> omega)
    have hy' : |r'+step i| ≤ (rank w' r' b : ℤ)+1 := by rcases steps i with H|H <;> (simp only [abs_le] at * <;> omega)
    have hv := h.visible _ he hx' hy'
    by_cases v : Visible w (rank w' r' b) (r+step i)
    · rw [if_pos v,if_pos (hv.mp v)]
    · rw [if_neg v,if_neg (mt hv.mpr v)]
      have hne : rank w' r' b ≠ K := by
        intro en
        apply v
        rw [en]
        exact ⟨0,by (simp only [abs_le] at * <;> omega),hw⟩
      have hne' : rank w' r' b ≠ K' := by
        intro en
        apply v
        apply hv.mpr
        rw [en]
        exact ⟨0,by (simp only [abs_le] at * <;> omega),hw'⟩
      exact ih he (by (simp only [abs_le] at * <;> omega)) (by (simp only [abs_le] at * <;> omega)) (by (simp only [abs_le] at * <;> omega)) (by (simp only [abs_le] at * <;> omega))
        (h.same_rank he (by (simp only [abs_le] at * <;> omega)) (by (simp only [abs_le] at * <;> omega)))

end SolvableHyperfinite.Overlap
end
end

/- Source module SolvableProof.WordColor -/
section
set_option maxHeartbeats 1200000
noncomputable section

namespace SolvableHyperfinite.Overlap
open scoped Classical

open LocalHirschHyperfinite.FiniteNeighborColoring

variable {p : ℕ}


def Active (w : Rows p) : Prop := ∃ K, Change w K 0
def height (w : Rows p) := first (fun K => Change w K 0)
def tree (w : Rows p) := paint w (height w+1) 0 0
def level (w : Rows p) := rank w 0 0

def distance (w : Rows p) (k : ℕ) :=
  first (fun m : ℕ => ∃ j : ℤ, |j| ≤ (m:ℤ) ∧ Change w k j)

def stripe (w : Rows p) (k : ℕ) : Bool × Bool × Fin p :=
  (decide (distance w k % 2 = 0), decide (Change w k (distance w k)), w k 0)

abbrev Ink (p : ℕ) := Bool × Fin 3 × (Bool × Bool × Fin p)

def ink (w : Rows p) : Ink p :=
  (decide (Active w),tree w,stripe w (level w))

variable {w w' : Rows p} {δ : ℤ} {k : ℕ}

theorem Active.anchor (h : Active w) : Change w (height w) 0 := first_spec h

theorem Active.sees (h : Active w) : Visible w (level w) 0 :=
  (anchored h.anchor (Nat.zero_le _) (r := 0) (by simp)).2.2

theorem tree_ne (h : Aligned w w' δ) (hd : δ = 1 ∨ δ = -1) (hw : Active w) (hw' : Active w')
    (hlt : level w < level w') : tree w ≠ tree w' := by
  obtain ⟨i,hi⟩ := step_exists hd
  have hv (l : ℕ) : Visible w l (0+step i) ↔ Visible w' l 0 :=
    h.visible l (by omega) (by simp only [abs_le]; omega) (by simp; omega)
  have hu : level w' ≤ height w := by
    apply first_le (p := fun k => 0 ≤ k ∧ Visible w' k 0)
    exact ⟨Nat.zero_le _, (hv _).mp ⟨0,by simp only [abs_le]; omega,hw.anchor⟩⟩
  have hn : ¬Visible w (rank w 0 0) (0+step i) := fun e =>
    (Nat.not_le_of_gt hlt) (first_le (p := fun k => 0 ≤ k ∧ Visible w' k 0)
      ⟨Nat.zero_le _,(hv _).mp e⟩)
  have hr : rank w (0+step i) (level w+1) = level w' := by
    apply le_antisymm
    · exact first_le (p := fun k => level w+1 ≤ k ∧ Visible w k (0+step i))
        ⟨hlt,(hv _).mpr hw'.sees⟩
    · have hc := anchored hw.anchor (a := level w+1) (r := 0+step i)
        (by omega) (by simp only [abs_le]; omega)
      exact first_le (p := fun k => 0 ≤ k ∧ Visible w' k 0)
        ⟨Nat.zero_le _,(hv _).mp hc.2.2⟩
  let n := height w + height w' + 1
  unfold tree
  rw [paint_stable hw.anchor (Nat.zero_le _) (r := 0) (by simp) _ (n+1)
        (by omega) (by unfold n; omega),
      paint_stable hw'.anchor (Nat.zero_le _) (r := 0) (by simp) _ n
        (by omega) (by unfold n; omega)]
  have he := paint_equal h (r := 0+step i) (r' := 0) (by omega)
      hw.anchor hw'.anchor (a := level w+1) (b := 0)
      (by omega) (Nat.zero_le _) (by simp only [abs_le]; omega) (by simp) hr n
  rw [← he,paint]
  exact fun e => (freshColor_ne (d := 2) (fun j =>
    if Visible w (rank w 0 0) (0+step j) then 0 else
      paint w n (0+step j) (rank w 0 0+1)) i) (by rw [if_neg hn]; exact e)

theorem dist_spec (h : Visible w k 0) :
    distance w k ≤ k+1 ∧ ∃ j : ℤ, |j| = (distance w k : ℤ) ∧ Change w k j := by
  obtain ⟨a,ha,hc⟩ := h
  let P := fun m : ℕ => ∃ j : ℤ, |j| ≤ (m:ℤ) ∧ Change w k j
  have hP : P (k+1) := ⟨a,by simpa using ha,hc⟩
  obtain ⟨j,hj,hj'⟩ := first_spec (p := P) ⟨_,hP⟩
  have hmin := first_le (p := P) (i := j.natAbs) ⟨j,by simp,hj'⟩
  refine ⟨first_le (p := P) hP, j, le_antisymm hj ?_, hj'⟩
  simpa [P,distance] using (Int.ofNat_le.mpr hmin)

theorem dist_le (h : Aligned w w' δ) (hd : δ = 1 ∨ δ = -1) (hw' : Visible w' k 0) :
    distance w k ≤ distance w' k + 1 := by
  obtain ⟨hb,j,hj,hc⟩ := dist_spec hw'
  have h1 := abs_le.mp (le_of_eq hj)
  refine first_le (p := fun m : ℕ => ∃ j : ℤ, |j| ≤ (m:ℤ) ∧ Change w k j)
    ⟨j+δ,by rw [abs_le]; omega,?_⟩
  exact (h.change k rfl (by rw [abs_le]; omega) (by rw [abs_le]; omega)).mpr hc

theorem stripe_ne (h : Aligned w w' 1) (hw : Visible w k 0) (hw' : Visible w' k 0) :
    stripe w k ≠ stripe w' k := by
  intro e
  simp only [stripe,Prod.mk.injEq,decide_eq_decide] at e
  have hl := dist_le h (Or.inl rfl) hw'
  have hr := dist_le h.swap (Or.inr rfl) hw
  have he : distance w k = distance w' k := by
    have hh := e.1
    omega
  obtain ⟨hb,j,hj,hc⟩ := dist_spec hw
  obtain ⟨hb',j',hj',hc'⟩ := dist_spec hw'
  by_cases h0 : distance w k = 0
  · rw [h0, Nat.cast_zero, abs_eq_zero] at hj
    subst j
    exact hc (e.2.2.trans (h k 1 0 (by decide) (by simp; omega) (by simp; omega)).symm)
  by_cases hp : Change w k (distance w k)
  · have hh := (h.change k (show (distance w k:ℤ) = ((distance w k:ℤ)-1)+1 by omega)
        (by rw [abs_le]; omega) (by rw [abs_le]; omega)).mp hp
    have hmin : distance w' k ≤ distance w k-1 :=
      first_le (p := fun m : ℕ => ∃ j : ℤ, |j| ≤ (m:ℤ) ∧ Change w' k j)
        ⟨(distance w k:ℤ)-1,by rw [abs_le]; omega,hh⟩
    omega
  · have hnp := mt e.2.1.mpr hp
    have hne : j' ≠ (distance w' k:ℤ) := by rintro rfl; contradiction
    have hneg : j' = -(distance w' k:ℤ) := by
      rcases le_total 0 j' with hj0|hj0
      · rw [abs_of_nonneg hj0] at hj'; contradiction
      · rw [abs_of_nonpos hj0] at hj'; omega
    have hh := (h.change k (r' := j') rfl
        (by rw [abs_le]; omega) (by rw [abs_le]; omega)).mpr hc'
    have hmin : distance w k ≤ distance w' k-1 :=
      first_le (p := fun m : ℕ => ∃ j : ℤ, |j| ≤ (m:ℤ) ∧ Change w k j)
        ⟨j'+1,by rw [abs_le]; omega,hh⟩
    omega

theorem ink_ne (h : Aligned w w' δ) (hd : δ = 1 ∨ δ = -1) (hw : Active w) :
    ink w ≠ ink w' := by
  intro e
  simp only [ink,Prod.mk.injEq,decide_eq_decide] at e
  have hw' := e.1.mp hw
  rcases lt_trichotomy (level w) (level w') with hl|hl|hl
  · exact tree_ne h hd hw hw' hl e.2.1
  · have ee := e.2.2
    rw [hl] at ee
    have hv := hw.sees
    rw [hl] at hv
    rcases hd with rfl|rfl
    · exact stripe_ne h hv hw'.sees ee
    · exact stripe_ne (by simpa using h.swap) hw'.sees hv ee.symm
  · exact tree_ne h.swap (by omega) hw' hw hl e.2.1.symm

end SolvableHyperfinite.Overlap
end
end

/- Source module SolvableProof.Words -/
section
set_option maxHeartbeats 1200000
noncomputable section

namespace SolvableHyperfinite.Overlap
open scoped Classical

open LocalHirschHyperfinite.FiniteNeighborColoring

variable {p : ℕ}


variable {X : Type*} [MeasurableSpace X] {w : X → Rows p}

/-- Entrywise Borel rows. -/
def BRows (w : X → Rows p) := ∀ k j, Measurable (fun x => w x k j)

theorem BRows.change (hw : BRows w) (k j) : BM (fun x => Change (w x) k j) :=
  (BM.eq (hw k _) (hw k _)).neg

theorem BRows.visible (hw : BRows w) (k r) : BM (fun x => Visible (w x) k r) :=
  BM.ex fun _ => (BM.const _).conj (hw.change k _)

theorem BRows.rank (hw : BRows w) (r a) : Measurable (fun x => Overlap.rank (w x) r a) :=
  first_meas fun k => (BM.const _).conj (hw.visible k r)

theorem BRows.paint (hw : BRows w) (d : ℕ) (r a) :
    Measurable (fun x => Overlap.paint (w x) d r a) := by
  induction d generalizing r a with
  | zero => simp only [Overlap.paint]; exact measurable_const
  | succ d ih =>
    simp only [Overlap.paint]
    apply count_map _ (freshColor (d := 2))
    apply measurable_pi_lambda
    intro i
    apply pick_meas (g := fun x k =>
        if Visible (w x) k (r+step i) then (0 : Fin 3)
        else Overlap.paint (w x) d (r+step i) (k+1)) (hw.rank r a)
    intro k
    exact Measurable.ite (hw.visible k _) measurable_const (ih _ _)

theorem BRows.stripe (hw : BRows w) (k) : Measurable (fun x => Overlap.stripe (w x) k) := by
  have hd : Measurable (fun x => distance (w x) k) :=
    first_meas fun _ => BM.ex fun _ => (BM.const _).conj (hw.change k _)
  have hc : BM (fun x => Change (w x) k (distance (w x) k)) :=
    BM.index (r := fun x (a : ℕ) => Change (w x) k a) hd (fun _ => hw.change _ _)
  exact (BM.test hd (fun n => n % 2 = 0)).bool.prodMk (hc.bool.prodMk (hw k 0))

theorem BRows.ink (hw : BRows w) : Measurable (fun x => Overlap.ink (w x)) := by
  have ha : BM (fun x => Active (w x)) := BM.ex fun k => hw.change k 0
  have hh : Measurable (fun x => height (w x)) := first_meas fun k => hw.change k 0
  have ht : Measurable (fun x => tree (w x)) :=
    pick_meas (g := fun x d => Overlap.paint (w x) (d+1) 0 0)
      hh (fun _ => hw.paint _ _ _)
  exact ha.bool.prodMk (ht.prodMk
    (pick_meas (g := fun x k => Overlap.stripe (w x) k) (hw.rank 0 0) hw.stripe))

/-- Only a linear window of each row is supplied to the coloring rule. -/
def trim (w : Rows p) : Rows p := fun k j =>
  if |j| ≤ 5*((k:ℤ)+1) then w k j else w k 0

def color (w : Rows p) : Ink p := ink (trim w)

theorem BRows.color (hw : BRows w) : Measurable (fun x => Overlap.color (w x)) := by
  apply BRows.ink (w := fun x => trim (w x))
  intro k j
  by_cases he : |j| ≤ 5*((k:ℤ)+1) <;> simp only [trim,he,↓reduceIte] <;> exact hw _ _

theorem color_congr {w w' : Rows p} (h : Aligned w w' 0) : color w = color w' := by
  apply congrArg ink
  funext k j
  unfold trim
  split
  · exact h _ _ _ (by simp) (by assumption) (by assumption)
  · exact h _ _ _ (by simp) (by simp; omega) (by simp; omega)

/-- Overlap coloring lemma with a finite Borel palette, including the case of
    finitely many changes at the origin. -/
theorem color_ne {w w' : Rows p} {δ : ℤ} (h : Aligned w w' δ)
    (hd : δ = 1 ∨ δ = -1) (hw : Active w) : color w ≠ color w' := by
  apply ink_ne _ hd
  · obtain ⟨k,hk⟩ := hw
    refine ⟨k,?_⟩
    have ha : |(0:ℤ)| ≤ 5*((k:ℤ)+1) := by simp; omega
    have hb : |(0:ℤ)+1| ≤ 5*((k:ℤ)+1) := by rw [abs_le]; omega
    simpa only [Change,trim, if_pos ha, if_pos hb] using hk
  · intro k a b e ha hb
    simp only [trim, if_pos ha, if_pos hb]
    exact h k a b e ha hb

end SolvableHyperfinite.Overlap
end
end

/- Source module SolvableProof.Strip -/
section
set_option maxHeartbeats 1200000
noncomputable section

namespace SolvableHyperfinite.Strip
open scoped Classical

open LocalHirschHyperfinite.FiniteNeighborColoring
variable {p m R n : ℕ}


abbrev Line (m : ℕ) := ℤ → Fin m

/-- A translation-invariant one-sided code on words. -/
structure Code (m R : ℕ) where
  f : Line m → Line 16
  keep : ∀ q r, q r ≠ q (r+1) → f q r ≠ f q (r+1)
  agree : ∀ q q' r r', (∀ n : ℕ, n ≤ R → q (r+n) = q' (r'+n)) → f q r = f q' r'

def simple (h : m ≤ 16) (R : ℕ) : Code m R where
  f q r := Fin.castLE h (q r)
  keep _ _ hn he := hn (Fin.ext (congrArg (@Fin.val 16) he))
  agree _ _ _ _ he := congrArg (Fin.castLE h) (by simpa using he 0 (Nat.zero_le _))

def round (q : Line m) : Line (bitPalette 1 m) :=
  bitCompress (fun (_ : Fin 1) r => r+1) q

theorem round_ne {q : Line m} {r : ℤ} (hn : q r ≠ q (r+1)) :
    round q r ≠ round q (r+1) := by
  intro h
  have he := congrFun ((tupleCode 1 m).injective h) 0
  have hi : bitPosition (q r) (q (r+1)) = bitPosition (q (r+1)) (q (r+1+1)) :=
    congrArg Prod.fst he
  have hv : (q r).val.testBit (bitPosition (q r) (q (r+1))).val =
      (q (r+1)).val.testBit (bitPosition (q (r+1)) (q (r+1+1))).val :=
    congrArg Prod.snd he
  rw [← hi] at hv
  exact bitPosition_works hn hv

def add (C : Code (bitPalette 1 m) R) : Code m (R+1) where
  f q := C.f (round q)
  keep _ r hn := C.keep _ r (round_ne hn)
  agree q q' r r' he := by
    apply C.agree
    intro n hn
    have h₀ := he n (by omega)
    have h₁ : q (r+n+1) = q' (r'+n+1) := by
      simpa only [Nat.cast_add,Nat.cast_one,add_assoc] using he (n+1) (by omega)
    unfold round bitCompress
    simp only [h₀,h₁]

theorem poly (hn : 4 ≤ n) : 2*n+4 ≤ 2^n := by
  induction n,hn using Nat.le_induction with
  | base => decide
  | succ n _ ih => rw [pow_succ]; omega

theorem shrink (h : 16 < m) : bitPalette 1 m < m := by
  simp only [bitPalette,pow_one,binaryWidth]
  have ha : 4 < Nat.clog 2 m := by
    by_contra! hle
    have := (Nat.clog_le_iff_le_pow Nat.one_lt_two).mp hle
    norm_num at this
    omega
  have hb : 2^(Nat.clog 2 m-1) < m := by
    by_contra! hle
    have := Nat.clog_le_of_le_pow hle
    omega
  have := poly (n := Nat.clog 2 m-1) (by omega)
  omega

theorem any_code (h : m ≤ R) : Nonempty (Code m R) := by
  induction R generalizing m with
  | zero => exact ⟨simple (by omega) _⟩
  | succ R ih =>
    by_cases hm : m ≤ 16
    · exact ⟨simple hm _⟩
    have hs := shrink (not_le.mp hm)
    obtain ⟨C⟩ := ih (m := bitPalette 1 m) (by omega)
    exact ⟨add C⟩

def radius (m : ℕ) := if m ≤ 16 then 0 else compressedRadius 1 m

def code (m : ℕ) : Code m (radius m) := by
  unfold radius
  split
  · exact simple (by assumption) 0
  · exact add (add (add (Classical.choice (any_code le_rfl))))

theorem Code.measurable (C : Code m R) {X : Type*} [MeasurableSpace X] {q : X → Line m}
    (hq : ∀ r, Measurable (fun x => q x r)) (r : ℤ) :
    Measurable (fun x => C.f (q x) r) := by
  let v : X → Fin (R+1) → Fin m := fun x i => q x (r+i.val)
  have hv : Measurable v := measurable_pi_lambda _ (fun _ => hq _)
  apply measurable_by_fibers
  intro b
  let B := {a | ∃ x, v x = a ∧ C.f (q x) r = b}
  apply (BM.test hv (fun a => a ∈ B)).of_iff
  intro x
  constructor
  · rintro ⟨y,hy,he⟩
    rw [← he]
    apply C.agree
    intro n hn
    exact congrFun hy.symm ⟨n,by omega⟩
  · exact fun he => ⟨x,rfl,he⟩

theorem round_size (h : m ≤ 2^n) : bitPalette 1 m ≤ 2*(n+1) := by
  simp only [bitPalette,pow_one,binaryWidth]
  have := Nat.clog_le_of_le_pow h
  omega

theorem twice_shift (n : ℕ) : 2*(2^n+1) ≤ 2^(n+2) := by
  have : 0 < 2^n := by positivity
  rw [pow_add]
  norm_num
  omega

theorem radius_le (h : m ≤ MetabelianHyperfinite.PaletteScale.tripleExp n) : radius m ≤ 2*n+13 := by
  have ha : bitPalette 1 m ≤ 2^(2^n+2) := (round_size h).trans (twice_shift _)
  have hb : bitPalette 1 (bitPalette 1 m) ≤ 2^(n+3) := by
    apply le_trans (round_size ha)
    rw [pow_add]
    have : 0 < 2^n := by positivity
    norm_num
    omega
  have hc := round_size hb
  unfold radius compressedRadius
  split <;> omega

end SolvableHyperfinite.Strip
end
end

/- Source module SolvableProof.Sizes -/
section
set_option maxHeartbeats 1200000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open MetabelianHyperfinite.PaletteScale

variable {G : Type*} [Group G]

def disk (L : ProperIntegerLength G) (r : ℕ) : Finset G := (L.finite_ball r).toFinset

@[simp] theorem mem_disk (L : ProperIntegerLength G) (r : ℕ) (g : G) :
    g ∈ disk L r ↔ L.len g ≤ r := Set.Finite.mem_toFinset _

theorem disk_card (L : ProperIntegerLength G) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ r : ℕ, (disk L r).card ≤ K ^ (r+1) := by
  obtain ⟨K,hK,h⟩ := L.exponential_ball
  refine ⟨K,hK,fun r => ?_⟩
  have hsub : (disk L r : Set G) ⊆ {g : G | L.len g ≤ r} := fun _ hg => (mem_disk _ _ _).mp hg
  have hle := (Set.encard_mono hsub).trans (h r)
  have hcast : ((disk L r).card : ℕ∞) ≤ (K : ℕ∞) ^ (r+1) := by simpa using hle
  exact_mod_cast hcast

theorem disk_grows (L : ProperIntegerLength G) {r t : ℕ} (h : r ≤ t) :
    disk L r ⊆ disk L t :=
  fun _ hv => (mem_disk _ _ _).mpr (((mem_disk _ _ _).mp hv).trans h)

theorem length_pow (L : ProperIntegerLength G) (s : G) (n : ℕ) :
    L.len (s^n) ≤ n*L.len s := by
  induction n with
  | zero => simp [L.len_one]
  | succ n ih =>
    rw [pow_succ,Nat.succ_mul]
    exact (L.len_mul _ _).trans (Nat.add_le_add_right ih _)

theorem length_zpow (L : ProperIntegerLength G) (s : G) (n : ℤ) :
    L.len (s^n) ≤ n.natAbs*L.len s := by
  cases n with
  | ofNat n => simpa using length_pow L s n
  | negSucc n => simpa [zpow_negSucc,L.len_inv] using length_pow L s (n+1)

theorem encode_size {K h b : ℕ} (hb : b ≤ K^(h^2+1)) :
    (2^(h+1))^b ≤ tripleExp (K+1+2*h) := by
  have hk : K ≤ 2^K := K.lt_two_pow_self.le
  have hc : b ≤ 2^(K*(h^2+1)) := by
    rw [pow_mul]
    exact hb.trans (Nat.pow_le_pow_left hk _)
  have hd : h+1 ≤ 2^h := h.lt_two_pow_self
  have he : h+K*(h^2+1) ≤ 2^(K+1+2*h) := by
    calc
      _ ≤ (K+1)*(h+1)^2 := by nlinarith
      _ ≤ 2^(K+1)*(2^h)^2 := Nat.mul_le_mul (K+1).lt_two_pow_self.le (Nat.pow_le_pow_left hd _)
      _ = _ := by rw [← pow_mul,← pow_add,Nat.mul_comm h 2]
  unfold tripleExp
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ ≤ 2^h * 2^(K*(h^2+1)) := Nat.mul_le_mul hd hc
    _ = 2^(h+K*(h^2+1)) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) he

def region (L : ProperIntegerLength G) (N h : ℕ) := disk L (h^2/(8*N))
theorem mem_region {L : ProperIntegerLength G} {N h : ℕ} {v : G} (hn : 1 ≤ N) :
    v ∈ region L N h ↔ 8*N*L.len v ≤ h^2 := by
  rw [region,mem_disk,Nat.le_div_iff_mul_le (by omega),mul_comm (L.len v)]

def width (L : ProperIntegerLength G) (N h : ℕ) :=
  if h = 0 then 1 else (2^(h+1))^(region L N h).card

theorem width_linear (L : ProperIntegerLength G) : ∃ C : ℕ, ∀ N h,
    Strip.radius (width L N h) ≤ C+4*h := by
  obtain ⟨K,hK,hb⟩ := disk_card L
  refine ⟨2*(K+1)+13,fun N h => ?_⟩
  by_cases hh : h = 0
  · simp [width,hh,Strip.radius]
  rw [width, if_neg hh]
  have hr : (region L N h).card ≤ K^(h^2+1) :=
    (hb _).trans (Nat.pow_le_pow_right hK (Nat.add_le_add_right (Nat.div_le_self _ _) _))
  exact (Strip.radius_le (encode_size hr)).trans (by omega)

end SolvableHyperfinite
end
end

/- Source module SolvableProof.Bounds -/
section
set_option maxHeartbeats 1100000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  [MeasurableConstSMul G X]

namespace Sys
variable {D : Sys G X} {x y z : X} {p q n m N M : ℕ} {a b g f s : G}

theorem J.goes (h : D.J p x g y) : D.Goes x g y := h.front.goes
theorem Goes.e (h : D.Goes x g y) : D.E x y := ⟨g,h⟩
theorem J.u (h : D.J p x g y) : D.U p x y := ⟨g,h⟩
theorem U.e (h : D.U p x y) : D.E x y := by obtain ⟨g,h⟩ := h; exact h.goes.e

theorem E.ambient (h : D.E x y) : D.link x y := by obtain ⟨g,h⟩ := h; exact h.ambient
theorem U.ambient (h : D.U p x y) : D.link x y := h.e.ambient

theorem E.cost (h : D.E x y) : ∃ p, D.U p x y := by
  obtain ⟨g,hg⟩ := h
  obtain ⟨p,hp⟩ := hg.cost
  exact ⟨_,hp.u⟩

theorem U.refl (D : Sys G X) (p : ℕ) (x : X) : D.U p x x := (J.refl D x p).u

theorem U.zero (h : D.U 0 x y) : x = y := by
  obtain ⟨_,h⟩ := h
  exact (h.small rfl).1

theorem U.rev (h : D.U p x y) : D.U p y x := by
  obtain ⟨_,h⟩ := h
  exact h.rev.u

theorem U.mono (h : D.U p x y) (hp : p ≤ q) : D.U q x y := by
  obtain ⟨_,h⟩ := h
  exact (h.mono hp).u

theorem U.join (h : D.U p x y) (k : D.U q y z) : D.U (p+q) x z := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,k⟩ := k
  exact (h.join k).u

theorem E.refl (D : Sys G X) (x : X) : D.E x x := (Goes.refl D x).e
theorem E.rev (h : D.E x y) : D.E y x := by obtain ⟨_,h⟩ := h; exact h.rev.e
theorem E.join (h : D.E x y) (k : D.E y z) : D.E x z := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,k⟩ := k
  exact (h.join k).e

theorem e_equiv (D : Sys G X) : Equivalence D.E :=
  ⟨E.refl D,fun h => h.rev,fun h k => h.join k⟩

theorem moves_bounded (D : Sys G X) (F : Finset G) (N) :
    ∃ p, ∀ ⦃x g y⦄, g ∈ F → D.Move N x g y → D.J p x g y := by
  refine ⟨2*N+F.sup D.L.len+1,?_⟩
  intro x g y hg h
  exact h.j (by omega) (Nat.le_succ_of_le (Nat.add_le_add_left
    (Finset.le_sup (f := D.L.len) hg) _))

theorem J.disk (h : D.J p x g y) : g ∈ disk D.L p := (mem_disk _ _ _).mpr h.len

variable [Countable G] [MeasurableEq X] (D)

theorem br_move (N : ℕ) (g : G) : BR (fun x y => D.Move N x g y) :=
  (D.toAmbient.br.conj (D.toLog.bm_p measurable_snd
    ((measurable_const_smul g).comp measurable_fst) N)).of_iff
    fun _ => ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.ambient,h.pass⟩⟩

theorem br_goes (g : G) : BR (fun x y => D.Goes x g y) :=
  (D.toAmbient.br.conj (D.toLog.bm_tail measurable_snd
    ((measurable_const_smul g).comp measurable_fst))).of_iff
    fun _ => ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.ambient,h.pass⟩⟩

theorem br_j (p : ℕ) (g : G) : BR (fun x y => D.J p x g y) := by
  have hc : BR (fun x y : X => p = 0 → x = y ∧ g = 1) :=
    (BM.const _).imp (BR.diag.conj (BM.const _))
  apply ((D.br_move (12^p) g).conj ((D.br_move (12^p) g⁻¹).flip.conj
    ((BM.const (D.L.len g ≤ p)).conj hc))).of_iff
  exact fun _ => ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩,
    fun h => ⟨h.front,h.back,h.len,h.small⟩⟩

theorem br_u (p) : BR (D.U p) := BM.ex (r := fun z : X × X => fun g => D.J p z.1 g z.2)
  (D.br_j p)

theorem br_e : BR D.E := BM.ex (r := fun z : X × X => fun g => D.Goes z.1 g z.2) D.br_goes

end Sys
end SolvableHyperfinite
end
end

/- Source module SolvableProof.Part -/
section
set_option maxHeartbeats 850000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

variable {X Z Y : Type*} [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Y]

/-- Total Borel equivalence inside the countable ambient relation. -/
structure Part (A : Ambient X) where
  rel : PairRel X
  br : BR rel
  ambient : ∀ ⦃x y⦄, rel x y → A.link x y
  equiv : Equivalence rel

namespace Part
variable {A : Ambient X} {R S : Part A} {x y z : X}

instance : CoeFun (Part A) (fun _ => X → X → Prop) := ⟨Part.rel⟩

theorem refl (R : Part A) (x : X) : R x x := R.equiv.refl _
theorem rev (R : Part A) (h : R x y) : R y x := R.equiv.symm h
theorem join (R : Part A) (h : R x y) (k : R y z) : R x z := R.equiv.trans h k
theorem change (R : Part A) (h : R x y) : R x z ↔ R y z :=
  ⟨R.join (R.rev h),R.join h⟩

def diag [MeasurableEq X] (A : Ambient X) : Part A where
  rel := Eq
  br := BR.diag
  ambient _ _ h := by subst_vars; exact A.refl
  equiv := ⟨fun _ => rfl,Eq.symm,Eq.trans⟩

def full [MeasurableEq X] (A : Ambient X) : Part A where
  rel := A.link
  br := A.br
  ambient _ _ h := h
  equiv := A.equiv

def meet (R S : Part A) : Part A where
  rel x y := R x y ∧ S x y
  br := R.br.both S.br
  ambient _ _ h := R.ambient h.1
  equiv := ⟨fun _ => ⟨R.refl _,S.refl _⟩,fun h => ⟨R.rev h.1,S.rev h.2⟩,
    fun h k => ⟨R.join h.1 k.1,S.join h.2 k.2⟩⟩

def nest (R S : Part A) := ∀ ⦃x y⦄, R x y → S x y

theorem nest.refl (R : Part A) : R.nest R := fun _ _ h => h
theorem nest.trans {T : Part A} (h : R.nest S) (k : S.nest T) : R.nest T :=
  fun _ _ a => k (h a)

def tail (F : ℕ → Part A) (k : ℕ) : Part A where
  rel x y := ∀ n, k ≤ n → F n x y
  br := BM.all fun n => (BM.const _).imp (F n).br
  ambient _ _ h := (F _).ambient (h k le_rfl)
  equiv := ⟨fun _ n _ => (F n).refl _, fun h n hn => (F n).rev (h n hn),
    fun h k n hn => (F n).join (h n hn) (k n hn)⟩

theorem tail_mono (F : ℕ → Part A) {k l} (h : k ≤ l) : (tail F k).nest (tail F l) :=
  fun _ _ a n hn => a n (h.trans hn)

theorem bm_ex (R : Part A) {f : Z → X} {p : Z → X → Prop} (hf : Measurable f)
    (hp : ∀ g : Z → X, Measurable g → BM (fun z => p z (g z))) :
    BM (fun z => ∃ y, R (f z) y ∧ p z y) :=
  A.exists_of hf (p := fun z y => R (f z) y ∧ p z y)
    (fun _ _ h => R.ambient h.1) (fun _ hg => (R.br.pull hf hg).conj (hp _ hg))

theorem bm_all (R : Part A) {f : Z → X} {p : Z → X → Prop} (hf : Measurable f)
    (hp : ∀ g : Z → X, Measurable g → BM (fun z => p z (g z))) :
    BM (fun z => ∀ y, R (f z) y → p z y) :=
  A.forall_of hf (p := fun z y => R (f z) y)
    (fun _ _ h => R.ambient h) (fun _ hg => R.br.pull hf hg) hp

def sat (R : Part A) (V : X → Prop) (x : X) := ∃ y, R x y ∧ V y

theorem sat_iff (R : Part A) {V : X → Prop} (h : R x y) : R.sat V x ↔ R.sat V y :=
  exists_congr fun _ => and_congr (R.change h) Iff.rfl

theorem bm_sat (R : Part A) {V : X → Prop} (h : BM V) : BM (R.sat V) :=
  R.bm_ex (p := fun _ y => V y) measurable_id (fun _ hg => h.pull hg)

def byLabel [MeasurableEq X] [MeasurableEq Y] (A : Ambient X) (f : X → Y)
    (hf : Measurable f) : Part A where
  rel x y := A.link x y ∧ f x = f y
  br := A.br.conj (BM.eq (hf.comp measurable_fst) (hf.comp measurable_snd))
  ambient _ _ h := h.1
  equiv := ⟨fun _ => ⟨A.refl,rfl⟩,fun h => ⟨A.rev h.1,h.2.symm⟩,
    fun h k => ⟨A.join h.1 k.1,h.2.trans k.2⟩⟩

end Part
end SolvableHyperfinite
end
end

/- Source module SolvableProof.Tower -/
section
set_option maxHeartbeats 1100000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  [MeasurableConstSMul G X]

namespace Sys

/-- Regular exhaustion on the classes that it captures. -/
structure Tower (D : Sys G X) where
  row : ℕ → Part D.toAmbient
  mono : ∀ ⦃n m⦄, n ≤ m → (row n).nest (row m)
  bound : ∀ ⦃n x y⦄, row n x y → D.U n x y

def Tower.captures {D : Sys G X} (F : Tower D) (x : X) :=
  ∀ y, D.E x y → ∃ n, F.row n x y

def Small (D : Sys G X) (P : X → Prop) :=
  ∃ F : Tower D, ∀ x, P x → F.captures x

def Regular (D : Sys G X) := D.Small (fun _ => True)
def Inv (D : Sys G X) (P : X → Prop) := ∀ ⦃x y⦄, D.E x y → P x → P y

def Limited (D : Sys G X) (R : PairRel X) :=
  ∀ x, ∃ n, ∀ y, R x y → D.U n x y

variable {D : Sys G X} {x y z : X} {p q n m N M : ℕ} {a b g f s : G}
variable [Countable G] [MeasurableEq X] {P Q : X → Prop}

theorem Tower.inv (F : Tower D) : D.Inv F.captures := by
  intro x y e h z k
  obtain ⟨n,hn⟩ := h _ e
  obtain ⟨m,hm⟩ := h _ (e.join k)
  exact ⟨max n m,(F.row _).join ((F.row _).rev (F.mono (le_max_left _ _) hn))
    (F.mono (le_max_right _ _) hm)⟩

theorem Inv.iff (h : D.Inv P) (e : D.E x y) : P x ↔ P y := ⟨h e,h e.rev⟩

theorem Inv.neg (h : D.Inv P) : D.Inv (fun x => ¬P x) := fun _ _ e => mt (h e.rev)

theorem Tower.bm (F : Tower D) : BM F.captures :=
  D.toAmbient.forall_of (p := D.E) (q := fun x y => ∃ n, F.row n x y)
    measurable_id (fun _ _ h => h.ambient)
    (fun _ hf => D.br_e.pull measurable_id hf)
    (fun _ hf => BM.ex fun n => (F.row n).br.pull measurable_id hf)

def Tower.empty (D : Sys G X) : Tower D where
  row _ := Part.diag _
  mono _ _ _ := Part.nest.refl _
  bound n x y h := by
    change x = y at h
    rw [h]
    exact .refl _ _ _

theorem Small.empty (D : Sys G X) : D.Small (fun _ => False) :=
  ⟨.empty D,fun _ h => h.elim⟩

theorem Small.sub (hp : D.Small P) (h : ∀ x, Q x → P x) : D.Small Q := by
  obtain ⟨F,hp⟩ := hp
  exact ⟨F,fun x hx => hp x (h x hx)⟩

theorem Small.hull (hp : D.Small P) :
    ∃ Q, BM Q ∧ D.Inv Q ∧ D.Small Q ∧ ∀ x, P x → Q x := by
  obtain ⟨F,h⟩ := hp
  exact ⟨_,F.bm,F.inv,⟨F,fun _ e => e⟩,h⟩

variable {R : Part D.toAmbient}

def fits (D : Sys G X) (R : Part D.toAmbient) (m : ℕ) (x : X) :=
  ∀ y, R x y → ∀ z, R x z → D.U m y z

theorem fits.move (hf : D.fits R m x) (h : R x y) : D.fits R m y :=
  fun _ hz _ hw => hf _ (R.join h hz) _ (R.join h hw)

theorem fits.mono (hf : D.fits R n x) (h : n ≤ m) : D.fits R m x :=
  fun _ hz _ hw => (hf _ hz _ hw).mono h

theorem bm_fits (R : Part D.toAmbient) (m : ℕ) : BM (D.fits R m) :=
  R.bm_all (p := fun x y => ∀ z, R x z → D.U m y z) measurable_id
    (fun _ hy => R.bm_all (p := fun _ z => D.U m _ z) measurable_id
      (fun _ hz => (D.br_u m).pull hy hz))

theorem Limited.fits {R : Part D.toAmbient} (h : D.Limited R.rel) (x) :
    ∃ n, D.fits R n x := by
  obtain ⟨n,hn⟩ := h x
  exact ⟨n+n, fun _ hy _ hz => (hn _ hy).rev.join (hn _ hz)⟩

/-- At a fixed radius take the union of all nested tail classes that fit. -/
def clip (D : Sys G X) (R : ℕ → Part D.toAmbient) (m : ℕ) : Part D.toAmbient where
  rel x y := x = y ∨ ∃ k, Part.tail R k x y ∧ D.fits (Part.tail R k) m x
  br := BR.diag.disj (BM.ex fun k => (Part.tail R k).br.conj
    ((bm_fits (Part.tail R k) m).pull measurable_fst))
  ambient x y h := by
    rcases h with rfl|⟨k,h,_⟩
    · exact D.refl
    · exact (Part.tail R k).ambient h
  equiv := by
    refine ⟨fun _ => Or.inl rfl,?_,?_⟩
    · rintro x y (rfl|⟨k,h,hf⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨k,(Part.tail R k).rev h,hf.move h⟩
    · intro x y z h k
      rcases h with rfl|⟨i,h,hf⟩
      · exact k
      rcases k with rfl|⟨j,k,hg⟩
      · exact Or.inr ⟨i,h,hf⟩
      rcases le_total i j with hl|hl
      · have h' := Part.tail_mono R hl h
        exact Or.inr ⟨j,(Part.tail R j).join h' k,hg.move ((Part.tail R j).rev h')⟩
      · exact Or.inr ⟨i,(Part.tail R i).join h (Part.tail_mono R hl k),hf⟩

def clipTower (D : Sys G X) (R : ℕ → Part D.toAmbient) : Tower D where
  row := D.clip R
  mono _ _ h _ _ hxy := by
    rcases hxy with e|⟨k,hk,hf⟩
    · exact Or.inl e
    · exact Or.inr ⟨k,hk,hf.mono h⟩
  bound m x y h := by
    rcases h with rfl|⟨k,hk,hf⟩
    · exact .refl _ _ _
    · exact hf _ ((Part.tail R k).refl x) _ hk

theorem small_approx (R : ℕ → Part D.toAmbient) (hb : ∀ n, D.Limited (R n).rel)
    (hc : ∀ x, P x → ∀ y, D.E x y → ∃ k, ∀ n ≥ k, R n x y) :
    D.Small P := by
  refine ⟨D.clipTower R,?_⟩
  intro x hx y hy
  obtain ⟨k,hk⟩ := hc _ hx _ hy
  obtain ⟨n,hf⟩ := (hb k).fits x
  exact ⟨n,Or.inr ⟨k,hk,fun z h w g => hf z (h _ le_rfl) w (g _ le_rfl)⟩⟩

end Sys
end SolvableHyperfinite
end
end

/- Source module SolvableProof.Small -/
section
set_option maxHeartbeats 1100000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  [MeasurableConstSMul G X]

namespace Sys
variable {D : Sys G X} {x y z : X} {p q n m N M : ℕ} {a b g f s : G}
variable [Countable G] [MeasurableEq X] {P Q : X → Prop}

def firstGood (F : ℕ → Tower D) (x : X) := first fun k => (F k).captures x

theorem firstGood_same (F : ℕ → Tower D) (hx : D.E x y) : firstGood F x = firstGood F y :=
  congrArg first (funext fun k => propext ((F k).inv.iff hx))

theorem bm_firstGood (F : ℕ → Tower D) : Measurable (firstGood F) :=
  first_meas (r := fun x k => (F k).captures x) fun k => (F k).bm

def combine (F : ℕ → Tower D) : Tower D where
  row m :=
    { rel := fun x y => (F (firstGood F x)).row m x y
      br := BM.index (r := fun z : X × X => fun i => (F i).row m z.1 z.2)
        ((bm_firstGood F).comp measurable_fst) fun i => ((F i).row m).br
      ambient := fun _ _ h => ((F _).row m).ambient h
      equiv := by
        refine ⟨fun _ => ((F _).row _).refl _,?_,?_⟩
        · intro x y h
          have e := firstGood_same F ((F _).bound h).e
          rw [← e]
          exact ((F _).row _).rev h
        · intro x y z h k
          have e := firstGood_same F ((F _).bound h).e
          rw [← e] at k
          exact ((F _).row _).join h k }
  mono _ _ h x _ k := (F (firstGood F x)).mono h k
  bound _ x _ h := (F (firstGood F x)).bound h

theorem Small.count {I : Type*} [Countable I] {p : I → X → Prop}
    (h : ∀ i, D.Small (p i)) : D.Small (fun x => ∃ i, p i x) := by
  cases isEmpty_or_nonempty I with
  | inl hI => exact (Small.empty D).sub fun _ ⟨i,_⟩ => isEmptyElim i
  | inr hI =>
    obtain ⟨e,he⟩ := exists_surjective_nat I
    choose F hF using fun n => h (e n)
    refine ⟨combine F,?_⟩
    rintro x ⟨i,hi⟩
    obtain ⟨k,rfl⟩ := he i
    have hx : (F (firstGood F x)).captures x :=
      first_spec (p := fun n => (F n).captures x) ⟨k,hF k x hi⟩
    exact fun y hy => hx _ hy

theorem Small.or (hp : D.Small P) (hq : D.Small Q) :
    D.Small (fun x => P x ∨ Q x) := by
  let V := fun i : Bool => if i then P else Q
  have hv (i : Bool) : D.Small (V i) := by cases i; exact hq; exact hp
  apply (Small.count hv).sub
  rintro x (h|h)
  · exact ⟨true,h⟩
  · exact ⟨false,h⟩

theorem Small.none (h : ∀ x, ¬P x) : D.Small P :=
  (Small.empty D).sub fun _ hp => h _ hp

theorem Small.cover (hp : D.Small P) (hq : D.Small Q) (h : ∀ x, P x ∨ Q x) :
    D.Regular := (hp.or hq).sub fun x _ => h x

theorem small_increasing (R : ℕ → Part D.toAmbient)
    (hm : ∀ ⦃i j⦄, i ≤ j → (R i).nest (R j)) (hb : ∀ n, D.Limited (R n).rel)
    (hc : ∀ x, P x → ∀ y, D.E x y → ∃ k, R k x y) :
    D.Small P :=
  small_approx R hb (fun x hx y hy => by
    obtain ⟨k,hk⟩ := hc x hx y hy
    exact ⟨k,fun _ hn => hm hn hk⟩)

theorem small_uniform (R : ℕ → Part D.toAmbient)
    (hm : ∀ ⦃i j⦄, i ≤ j → (R i).nest (R j))
    (hb : ∀ n, ∃ p, ∀ ⦃x y⦄, R n x y → D.U p x y)
    (hc : ∀ x, P x → ∀ y, D.E x y → ∃ k, R k x y) :
    D.Small P :=
  small_increasing R hm (fun n x => by
    obtain ⟨p,hp⟩ := hb n
    exact ⟨p,fun _ e => hp e⟩) hc

end Sys
end SolvableHyperfinite
end
end

/- Source module SolvableProof.Test -/
section
set_option maxHeartbeats 900000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

variable {X Z Y : Type*} [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Y]

variable {A : Ambient X} {x y z u v : X} {m n k : ℕ}

/-- Reflexive symmetric Borel tests in one ambient equivalence. -/
structure Test (A : Ambient X) where
  rel : PairRel X
  br : BR rel
  ambient : ∀ ⦃x y⦄, rel x y → A.link x y
  self : ∀ x, rel x x
  rev : ∀ ⦃x y⦄, rel x y → rel y x

namespace Test

instance : CoeFun (Test A) (fun _ => X → X → Prop) := ⟨Test.rel⟩

instance : Preorder (Test A) where
  le R S := ∀ ⦃x y⦄, R x y → S x y
  le_refl _ _ _ h := h
  le_trans _ _ _ h k _ _ e := k (h e)

variable {R S T : Test A}

def sum (R S : Test A) : Test A where
  rel x y := R x y ∨ S x y
  br := R.br.either S.br
  ambient _ _ h := h.elim (fun e => R.ambient e) (fun e => S.ambient e)
  self _ := Or.inl (R.self _)
  rev _ _ h := h.imp (fun e => R.rev e) (fun e => S.rev e)

theorem left (R S : Test A) : R ≤ R.sum S := fun _ _ h => Or.inl h
theorem right (R S : Test A) : S ≤ R.sum S := fun _ _ h => Or.inr h

theorem sum_le (h : R ≤ T) (k : S ≤ T) : R.sum S ≤ T :=
  fun _ _ e => e.elim (fun e => h e) (fun e => k e)

def via (R S : Test A) : Test A where
  rel x y := ∃ u v, R x u ∧ S u v ∧ R v y
  br := by
    apply A.exists_of (f := Prod.fst) measurable_fst
    · exact fun _ _ ⟨_,h,_⟩ => R.ambient h
    intro f hf
    apply A.exists_of hf
    · exact fun _ _ h => S.ambient h.2.1
    intro g hg
    exact (R.br.pull measurable_fst hf).conj
      ((S.br.pull hf hg).conj (R.br.pull hg measurable_snd))
  ambient _ _ h := by
    obtain ⟨_,_,h,k,l⟩ := h
    exact A.join (R.ambient h) (A.join (S.ambient k) (R.ambient l))
  self _ := ⟨_,_,R.self _,S.self _,R.self _⟩
  rev _ _ h := by
    obtain ⟨_,_,h,k,l⟩ := h
    exact ⟨_,_,R.rev l,S.rev k,R.rev h⟩

theorem via_outer (R S : Test A) : R ≤ R.via S :=
  fun _ _ h => ⟨_,_,h,S.self _,R.self _⟩

theorem via_inner (R S : Test A) : S ≤ R.via S :=
  fun _ _ h => ⟨_,_,R.self _,h,R.self _⟩

theorem via_mono {U : Test A} (h : R ≤ S) (k : T ≤ U) : R.via T ≤ S.via U := by
  rintro _ _ ⟨_,_,h₁,h₂,h₃⟩
  exact ⟨_,_,h h₁,k h₂,h h₃⟩

def path (R : Test A) : ℕ → PairRel X
  | 0 => Eq
  | n+1 => fun x y => ∃ z, R x z ∧ path R n z y

theorem path_zero (h : R.path 0 x y) : x = y := h

theorem path_self (R : Test A) (n : ℕ) (x) : R.path n x x := by
  induction n with
  | zero => rfl
  | succ n ih => exact ⟨_,R.self _,ih⟩

theorem path_ambient (h : R.path n x y) : A.link x y := by
  induction n generalizing x with
  | zero => rw [path_zero h]; exact A.refl
  | succ n ih =>
    obtain ⟨_,h,k⟩ := h
    exact A.join (R.ambient h) (ih k)

theorem path_add (h : R.path m x y) (k : R.path n y z) : R.path (m+n) x z := by
  induction m generalizing x with
  | zero => rw [zero_add,path_zero h]; exact k
  | succ m ih =>
    obtain ⟨u,h,l⟩ := h
    rw [Nat.succ_add]
    exact ⟨_,h,ih l⟩

theorem path_split (h : R.path (m+n) x y) : ∃ z, R.path m x z ∧ R.path n z y := by
  induction m generalizing x with
  | zero => rw [zero_add] at h; exact ⟨_,rfl,h⟩
  | succ m ih =>
    rw [Nat.succ_add] at h
    obtain ⟨u,h,k⟩ := h
    obtain ⟨z,l,r⟩ := ih k
    exact ⟨z,⟨u,h,l⟩,r⟩

theorem step (h : R x y) : R.path 1 x y := ⟨_,h,rfl⟩

theorem path_rev (h : R.path n x y) : R.path n y x := by
  induction n generalizing x with
  | zero => exact (path_zero h).symm
  | succ n ih =>
    obtain ⟨_,h,l⟩ := h
    exact path_add (ih l) (step (R.rev h))

theorem path_mono (h : R.path m x y) (hle : m ≤ n) : R.path n x y := by
  rw [← Nat.add_sub_of_le hle]
  exact path_add h (R.path_self _ _)

theorem path_map (h : R.path n x y) (hle : R ≤ S) : S.path n x y := by
  induction n generalizing x with
  | zero => exact path_zero h
  | succ n ih =>
    obtain ⟨_,h,l⟩ := h
    exact ⟨_,hle h,ih l⟩

theorem br_path [MeasurableEq X] (R : Test A) (n : ℕ) : BR (R.path n) := by
  induction n with
  | zero => exact BR.diag
  | succ n ih =>
    rw [path]
    apply A.exists_of (f := Prod.fst) measurable_fst
    · exact fun _ _ h => R.ambient h.1
    intro g hg
    exact (R.br.pull measurable_fst hg).conj (ih.pull hg measurable_snd)

variable [MeasurableEq X]

def power (R : Test A) (n : ℕ) : Test A where
  rel := R.path n
  br := R.br_path n
  ambient _ _ h := path_ambient h
  self := R.path_self n
  rev _ _ h := path_rev h

theorem le_power (R : Test A) (h : 1 ≤ n) : R ≤ R.power n :=
  fun _ _ a => path_mono (step a) h

theorem power_le (h : R ≤ S) (hl : n ≤ m) : R.power n ≤ S.power m :=
  fun _ _ e => path_mono (path_map e h) hl

theorem via_power (h : R ≤ T.power m) (k : S ≤ T.power n) :
    R.via S ≤ T.power (m+n+m) := by
  rintro _ _ ⟨_,_,a,b,c⟩
  exact path_add (path_add (h a) (k b)) (h c)

theorem power_power (h : R ≤ S.power m) (n : ℕ) : R.power n ≤ S.power (n*m) := by
  intro x y e
  induction n generalizing x with
  | zero => rw [zero_mul]; exact path_zero (R := R) e
  | succ n ih =>
    obtain ⟨z,hz,hk⟩ := e
    rw [Nat.succ_mul,add_comm]
    exact path_add (h hz) (ih hk)

end Test

def Part.test (R : Part A) : Test A where
  rel := R.rel
  br := R.br
  ambient := R.ambient
  self := R.refl
  rev := fun _ _ h => R.rev h

end SolvableHyperfinite
end
end

/- Source module SolvableProof.Home -/
section
set_option maxHeartbeats 1100000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  [MeasurableConstSMul G X]

namespace Sys

/-- Auxiliary increasing equivalences may link points outside E.
They partition the space into classes on which planning data are bounded. -/
structure Home (D : Sys G X) where
  row : ℕ → Part D.toAmbient
  mono : ∀ ⦃n m⦄, n ≤ m → (row n).nest (row m)
  cover : ∀ ⦃x y⦄, D.E x y → ∃ n, row n x y

variable {D : Sys G X} {x y z : X} {p q n m N M : ℕ} {a b g f s : G}
variable [Countable G] [MeasurableEq X] {P Q : X → Prop}
variable {H : Home D} {R S T : Test D.toAmbient}

namespace Home

def trivial (D : Sys G X) : Home D where
  row _ := Part.full _
  mono _ _ _ := Part.nest.refl _
  cover _ _ h := ⟨0,h.ambient⟩

def ball (H : Home D) (p : ℕ) : Test D.toAmbient where
  rel x y := D.U p x y ∧ H.row p x y
  br := (D.br_u p).both (H.row p).br
  ambient _ _ h := h.1.ambient
  self _ := ⟨U.refl _ _ _, (H.row p).refl _⟩
  rev _ _ h := ⟨h.1.rev,(H.row p).rev h.2⟩

theorem up (H : Home D) (h : n ≤ m) : H.ball n ≤ H.ball m :=
  fun _ _ e => ⟨e.1.mono h,H.mono h e.2⟩

theorem add (H : Home D) (h : H.ball n x y) (k : H.ball m y z) :
    H.ball (n+m) x z :=
  ⟨h.1.join k.1,(H.row _).join (H.mono (by omega) h.2) (H.mono (by omega) k.2)⟩

theorem zero (H : Home D) (h : H.ball 0 x y) : x = y := h.1.zero

theorem cost (H : Home D) (h : D.E x y) : ∃ n, H.ball n x y := by
  obtain ⟨n,hn⟩ := h.cost
  obtain ⟨m,hm⟩ := H.cover h
  exact ⟨n+m,hn.mono (by omega),H.mono (by omega) hm⟩

theorem along (H : Home D) (h : (H.ball p).path n x y) : H.ball (n*p) x y := by
  induction n generalizing x with
  | zero => rw [Test.path_zero h]; exact (H.ball _).self _
  | succ n ih =>
    obtain ⟨u,hu,hv⟩ := h
    rw [Nat.succ_mul,add_comm]
    exact H.add hu (ih hv)

theorem power_le (H : Home D) (n p : ℕ) :
    (H.ball p).power n ≤ H.ball (n*p) := fun _ _ h => H.along h

/-- Control of images of individual bounded sets. -/
def Controls (H : Home D) (R : Test D.toAmbient) :=
  ∀ x p, ∃ m, ∀ ⦃y z⦄, H.ball p x y → R y z → H.ball m x z

theorem Controls.limited (h : H.Controls R) : D.Limited R.rel := by
  intro x
  obtain ⟨m,hm⟩ := h x 0
  exact ⟨m,fun _ e => (hm ((H.ball 0).self _) e).1⟩

theorem Controls.e (h : H.Controls R) (hxy : R x y) : D.E x y := by
  obtain ⟨_,hk⟩ := h.limited x
  exact (hk _ hxy).e

theorem Controls.sub (h : H.Controls R) (k : S ≤ R) : H.Controls S := by
  intro x p
  obtain ⟨n,hn⟩ := h x p
  exact ⟨n,fun _ _ a b => hn a (k b)⟩

theorem controls_ball (H : Home D) (n) : H.Controls (H.ball n) :=
  fun _ p => ⟨p+n,fun _ _ h k => H.add h k⟩

theorem controls_diag (H : Home D) : H.Controls (Part.diag D.toAmbient).test :=
  (H.controls_ball 0).sub (fun x y h => by
    change x = y at h
    rw [h]
    exact (H.ball _).self _)

theorem Controls.sum (h : H.Controls R) (k : H.Controls S) : H.Controls (R.sum S) := by
  intro x p
  obtain ⟨n,hn⟩ := h x p
  obtain ⟨m,hm⟩ := k x p
  refine ⟨max n m,?_⟩
  rintro y z a (b|b)
  · exact H.up (le_max_left _ _) (hn a b)
  · exact H.up (le_max_right _ _) (hm a b)

theorem Controls.via (h : H.Controls R) (k : H.Controls S) : H.Controls (R.via S) := by
  intro x p
  obtain ⟨n,hn⟩ := h x p
  obtain ⟨m,hm⟩ := k x n
  obtain ⟨q,hq⟩ := h x m
  refine ⟨q,?_⟩
  rintro y z a ⟨u,v,e,f,g⟩
  exact hq (hm (hn a e) f) g

theorem Controls.power (h : H.Controls R) (n : ℕ) : H.Controls (R.power n) := by
  induction n with
  | zero => exact H.controls_diag
  | succ n ih =>
    intro x p
    obtain ⟨m,hm⟩ := h x p
    obtain ⟨q,hq⟩ := ih x m
    refine ⟨q,?_⟩
    rintro y z a ⟨u,e,f⟩
    exact hq (hm a e) f

theorem Controls.finite {I : Type*} (F : Finset I) (T : I → Test D.toAmbient)
    (h : ∀ i ∈ F, H.Controls (T i))
    (hu : ∀ ⦃x y⦄, R x y → x = y ∨ ∃ i ∈ F, T i x y) : H.Controls R := by
  intro x p
  choose b hb using fun i : F => h i i.property x p
  refine ⟨p+Finset.univ.sup b,?_⟩
  intro y z a e
  rcases hu e with rfl|⟨i,hi,he⟩
  · exact H.up (by omega) a
  · have hm := Finset.le_sup (f := b) (Finset.mem_univ (⟨i,hi⟩ : F))
    exact H.up (Nat.le_add_left_of_le hm) (hb ⟨i,hi⟩ a he)

end Home

end Sys
end SolvableHyperfinite
end
end

/- Source module SolvableProof.Cell -/
section
set_option maxHeartbeats 900000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

variable {X Z Y : Type*} [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Y]

variable {A : Ambient X} {x y z u v : X} {m n k : ℕ}

/-- A Borel family of cells. The domain is given by the diagonal. -/
structure Cell (A : Ambient X) where
  rel : PairRel X
  br : BR rel
  ambient : ∀ ⦃x y⦄, rel x y → A.link x y
  rev : ∀ ⦃x y⦄, rel x y → rel y x
  join : ∀ ⦃x y z⦄, rel x y → rel y z → rel x z

namespace Cell

instance : CoeFun (Cell A) (fun _ => PairRel X) := ⟨Cell.rel⟩

def dom (C : Cell A) (x : X) := C x x
def Apart (C : Cell A) (R : PairRel X) :=
  ∀ ⦃x y⦄, C.dom x → C.dom y → R x y → C x y

variable (C : Cell A) {R S : Test A}

theorem src (h : C x y) : C.dom x := C.join h (C.rev h)
theorem dst (h : C x y) : C.dom y := C.src (C.rev h)

theorem bm : BM C.dom := C.br.pull measurable_id measurable_id

def empty (A : Ambient X) : Cell A where
  rel _ _ := False
  br := BM.const _
  ambient _ _ h := h.elim
  rev _ _ h := h
  join _ _ _ h _ := h

def cut {P : X → Prop} (hp : BM P) : Cell A where
  rel x y := P x ∧ P y ∧ C x y
  br := (hp.pull measurable_fst).conj ((hp.pull measurable_snd).conj C.br)
  ambient _ _ h := C.ambient h.2.2
  rev _ _ h := ⟨h.2.1,h.1,C.rev h.2.2⟩
  join _ _ _ h k := ⟨h.1,k.2.1,C.join h.2.2 k.2.2⟩

theorem cut_dom {P : X → Prop} (hp : BM P) : (C.cut hp).dom x ↔ P x ∧ C.dom x :=
  ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,h.1,h.2⟩⟩

def label [MeasurableEq X] [MeasurableEq Y] (A : Ambient X)
    {P : X → Prop} (hp : BM P) {f : X → Y} (hf : Measurable f) : Cell A where
  rel x y := P x ∧ P y ∧ A.link x y ∧ f x = f y
  br := (hp.pull measurable_fst).conj ((hp.pull measurable_snd).conj
    (A.br.conj (BM.eq (hf.comp measurable_fst) (hf.comp measurable_snd))))
  ambient _ _ h := h.2.2.1
  rev _ _ h := ⟨h.2.1,h.1,A.rev h.2.2.1,h.2.2.2.symm⟩
  join _ _ _ h k := ⟨h.1,k.2.1,A.join h.2.2.1 k.2.2.1,h.2.2.2.trans k.2.2.2⟩

def test [MeasurableEq X] : Test A where
  rel x y := x = y ∨ C x y
  br := BR.diag.either C.br
  ambient _ _ h := by rcases h with rfl|e; exact A.refl; exact C.ambient e
  self _ := Or.inl rfl
  rev _ _ h := h.imp Eq.symm (fun e => C.rev e)

def Near (R : Test A) (x : X) := ∃ y, R x y ∧ C.dom y

theorem bm_near (R : Test A) : BM (C.Near R) :=
  A.exists_of (p := fun x y => R x y ∧ C.dom y) measurable_id
    (fun _ _ h => R.ambient h.1)
    (fun _ h => (R.br.pull measurable_id h).conj (C.bm.pull h))

/-- Separation in a double neighborhood makes the expansion functional. -/
def expand (R : Test A) (h : ∀ ⦃x y z⦄, C.dom x → C.dom y → R x z → R z y → C x y) :
    Cell A where
  rel x y := ∃ u v, R x u ∧ C u v ∧ R v y
  br := by
    apply A.exists_of (f := Prod.fst) measurable_fst
    · exact fun _ _ ⟨_,h,_⟩ => R.ambient h
    intro f hf
    apply A.exists_of hf
    · exact fun _ _ h => C.ambient h.2.1
    intro g hg
    exact (R.br.pull measurable_fst hf).conj
      ((C.br.pull hf hg).conj (R.br.pull hg measurable_snd))
  ambient _ _ e := by
    obtain ⟨_,_,a,b,c⟩ := e
    exact A.join (R.ambient a) (A.join (C.ambient b) (R.ambient c))
  rev _ _ e := by
    obtain ⟨_,_,a,b,c⟩ := e
    exact ⟨_,_,R.rev c,C.rev b,R.rev a⟩
  join _ _ _ e f := by
    obtain ⟨_,_,a,b,c⟩ := e
    obtain ⟨_,_,d,j,k⟩ := f
    exact ⟨_,_,a,C.join (C.join b (h (C.dst b) (C.src j) c d)) j,k⟩

theorem expand_dom {h} : (C.expand R h).dom x ↔ C.Near R x := by
  constructor
  · rintro ⟨_,_,a,b,c⟩
    exact ⟨_,a,C.src b⟩
  · rintro ⟨_,a,b⟩
    exact ⟨_,_,a,b,R.rev a⟩

theorem expand_bound [MeasurableEq X] {h} : (C.expand R h).test ≤ R.via C.test := by
  rintro _ _ (rfl|⟨_,_,a,b,c⟩)
  · exact (R.via C.test).self _
  · exact ⟨_,_,a,Or.inr b,c⟩

def Stable (R : Part A) := ∀ ⦃x y⦄, C.dom x → R x y → C x y

/-- Replace each old class that meets the family by its unique containing cell. -/
def absorb (R : Part A) (h : C.Stable R) : Part A where
  rel x y := C x y ∨ (¬ C.dom x ∧ R x y)
  br := C.br.disj ((C.bm.neg.pull measurable_fst).conj R.br)
  ambient _ _ e := e.elim (fun h => C.ambient h) (fun h => R.ambient h.2)
  equiv := by
    constructor
    · intro x
      by_cases a : C.dom x
      · exact Or.inl a
      · exact Or.inr ⟨a,R.refl _⟩
    · rintro x y (a|⟨a,b⟩)
      · exact Or.inl (C.rev a)
      · exact Or.inr ⟨fun e => a (C.dst (h e (R.rev b))),R.rev b⟩
    · rintro x y z (a|⟨a,b⟩) (d|⟨d,e⟩)
      · exact Or.inl (C.join a d)
      · exact (d (C.dst a)).elim
      · exact (a (C.dst (h (C.src d) (R.rev b)))).elim
      · exact Or.inr ⟨a,R.join b e⟩

theorem absorb_nest (R : Part A) (h : C.Stable R) : R.nest (C.absorb R h) := by
  intro x y e
  by_cases a : C.dom x
  · exact Or.inl (h a e)
  · exact Or.inr ⟨a,e⟩

end Cell

end SolvableHyperfinite
end
end

/- Source module SolvableProof.Batch -/
section
set_option maxHeartbeats 900000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

variable {X Z Y : Type*} [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Y]

variable {A : Ambient X} {x y z u v : X} {m n k : ℕ}

/-- Finitely many families with their indices kept separate. -/
structure Batch (A : Ambient X) (n : ℕ) where
  atI : Fin n → Cell A

namespace Batch

variable (F : Batch A n) {R : Test A}

def dom (x : X) := ∃ i, (F.atI i).dom x
def Apart (R : PairRel X) := ∀ i, (F.atI i).Apart R

theorem bm : BM F.dom := BM.ex fun i => (F.atI i).bm

def empty (A : Ambient X) (n : ℕ) : Batch A n := ⟨fun _ => .empty A⟩

def cut {P : X → Prop} (h : BM P) : Batch A n := ⟨fun i => (F.atI i).cut h⟩

theorem cut_dom {P : X → Prop} (h : BM P) : (F.cut h).dom x ↔ P x ∧ F.dom x := by
  simp only [dom,cut,Cell.cut_dom,exists_and_left]

theorem cut_apart {P : X → Prop} (h : BM P) {T : PairRel X} (hs : F.Apart T) :
    (F.cut h).Apart T := by
  intro i x y hx hy e
  exact ⟨hx.1,hy.1,hs i hx.2.2 hy.2.2 e⟩

def expand (R : Test A) (h : ∀ i, ∀ ⦃x y z⦄, (F.atI i).dom x → (F.atI i).dom y →
    R x z → R z y → F.atI i x y) : Batch A n := ⟨fun i => (F.atI i).expand R (h i)⟩

theorem expand_dom {h} : (F.expand R h).dom x ↔ ∃ y, R x y ∧ F.dom y := by
  simp only [dom,expand,Cell.expand_dom,Cell.Near]
  constructor
  · rintro ⟨i,y,a,b⟩
    exact ⟨y,a,i,b⟩
  · rintro ⟨y,a,i,b⟩
    exact ⟨i,y,a,b⟩

def wins (i : Fin n) (x : X) := (F.atI i).dom x ∧ ∀ j, j < i → ¬(F.atI j).dom x

theorem bm_wins (i : Fin n) : BM (F.wins i) :=
  (F.atI i).bm.conj (BM.all fun j => (BM.const _).imp (F.atI j).bm.neg)

theorem winner (h : F.dom x) : ∃ i, F.wins i x := by
  let S := Finset.univ.filter fun i => (F.atI i).dom x
  obtain ⟨i,hi⟩ := h
  have hs : S.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  refine ⟨S.min' hs,(Finset.mem_filter.mp (S.min'_mem hs)).2,?_⟩
  intro j hj h
  exact (not_le_of_gt hj) (S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))

theorem unique {i j : Fin n} (h : F.wins i x) (k : F.wins j x) : i = j :=
  le_antisymm (le_of_not_gt fun e => h.2 _ e k.1) (le_of_not_gt fun e => k.2 _ e h.1)

variable [MeasurableEq X]

def test : Test A where
  rel x y := x = y ∨ ∃ i, F.atI i x y
  br := BR.diag.disj (BM.ex fun i => (F.atI i).br)
  ambient _ _ h := by rcases h with rfl|⟨i,e⟩; exact A.refl; exact (F.atI i).ambient e
  self _ := Or.inl rfl
  rev _ _ h := by rcases h with rfl|⟨i,e⟩; exact Or.inl rfl; exact Or.inr ⟨i,(F.atI i).rev e⟩

theorem cut_le {P : X → Prop} (h : BM P) : (F.cut h).test ≤ F.test := by
  rintro _ _ (rfl|⟨i,e⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨i,e.2.2⟩

theorem expand_le {h} : (F.expand R h).test ≤ R.via F.test := by
  rintro _ _ (rfl|⟨i,a,b,hx,hy,hz⟩)
  · exact (R.via F.test).self _
  · exact ⟨a,b,hx,Or.inr ⟨i,hy⟩,hz⟩

theorem test_le (h : ∀ i, ∀ ⦃x y⦄, F.atI i x y → R x y) : F.test ≤ R := by
  rintro _ _ (rfl|⟨i,e⟩)
  · exact R.self _
  · exact h i e

def select : Part A where
  rel x y := x = y ∨ ∃ i, F.wins i x ∧ F.wins i y ∧ F.atI i x y
  br := BR.diag.disj (BM.ex fun i =>
    ((F.bm_wins i).pull measurable_fst).conj
      (((F.bm_wins i).pull measurable_snd).conj (F.atI i).br))
  ambient _ _ h := by rcases h with rfl|⟨i,_,_,e⟩; exact A.refl; exact (F.atI i).ambient e
  equiv := by
    refine ⟨fun _ => Or.inl rfl,?_,?_⟩
    · rintro _ _ (rfl|⟨i,h,k,e⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨i,k,h,(F.atI i).rev e⟩
    · intro x y z h k
      rcases h with rfl|⟨i,a,b,c⟩
      · exact k
      rcases k with rfl|⟨j,d,e,f⟩
      · exact Or.inr ⟨_,a,b,c⟩
      obtain rfl := F.unique b d
      exact Or.inr ⟨i,a,e,(F.atI i).join c f⟩

theorem select_le : F.select.test ≤ F.test := by
  rintro x y (rfl|⟨i,_,_,h⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨i,h⟩

theorem split (hx : F.dom x) (hy : F.dom y) (e : ¬ F.select x y) :
    ∃ i, ((F.atI i).dom x ∨ (F.atI i).dom y) ∧ ¬F.atI i x y := by
  obtain ⟨i,hi⟩ := F.winner hx
  obtain ⟨j,hj⟩ := F.winner hy
  rcases lt_trichotomy i j with h|rfl|h
  · exact ⟨i,Or.inl hi.1,fun k => hj.2 _ h ((F.atI i).dst k)⟩
  · exact ⟨i,Or.inl hi.1,fun k => e (Or.inr ⟨i,hi,hj,k⟩)⟩
  · exact ⟨j,Or.inr hj.1,fun k => hi.2 _ h ((F.atI j).src k)⟩

end Batch

end SolvableHyperfinite
end
end

/- Source module SolvableProof.DivisionLayer -/
section
set_option maxHeartbeats 900000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

variable {X Z Y : Type*} [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Y]

variable {A : Ambient X} {x y z u v : X} {m n k : ℕ}

variable [MeasurableEq X]

namespace Division

def screen (T : Test A) (R : Part A) (j : ℕ) := R.test.via (T.power (2*j))

variable {T : Test A} {R : Part A} {d b q : ℕ}

theorem screen_le (hr : R.test ≤ T) (d : ℕ) :
    screen T R d ≤ T.power (2*d+2) := by
  have hr' := le_trans hr (T.le_power (n := 1) le_rfl)
  have he := Test.via_power hr' (show T.power (2*d) ≤ T.power (2*d) from le_rfl)
  rw [show 1+2*d+1 = 2*d+2 by omega] at he
  exact he

theorem screen_left (h : screen T R d x u) (e : R y x) : screen T R d y u := by
  obtain ⟨v,w,h₁,h₂,h₃⟩ := h
  exact ⟨v,w,R.join e h₁,h₂,h₃⟩

theorem screen_next (hr : R.test ≤ T) (h : screen T R d x u)
    (e : T y x) (hl : d < b) : screen T R b y u := by
  obtain ⟨v,w,h₁,h₂,h₃⟩ := h
  refine ⟨y,w,R.refl _,?_,h₃⟩
  have h' : T.path (1+1+2*d) y w :=
    Test.path_add (Test.path_add (Test.step e) (Test.step (hr h₁))) h₂
  exact Test.path_mono h' (by omega)

structure Round (A : Ambient X) (n q : ℕ) where
  T : Test A
  input : Fin n → Part A
  leT : ∀ i, (input i).test ≤ T
  source : Batch A n
  sep : source.Apart (T.power (4*q+4)).rel

namespace Round

variable (L : Round A n q)

def bound := (L.T.power (2*q+2)).via L.source.test

theorem double (i : Fin n) (d : Fin (q+1)) :
    ∀ ⦃x y z⦄, (L.source.atI i).dom x → (L.source.atI i).dom y →
    screen L.T (L.input i) d x z → screen L.T (L.input i) d z y → L.source.atI i x y := by
  intro x y z hx hy h k
  have hh := screen_le (L.leT i) d
  exact L.sep i hx hy (Test.path_mono (Test.path_add (hh h) (hh k)) (by omega))

def layer (d : Fin (q+1)) : Batch A n :=
  ⟨fun i => (L.source.atI i).expand (screen L.T (L.input i) d) (L.double i d)⟩

def out (d : Fin (q+1)) := (L.layer d).select

theorem near (d : Fin (q+1)) (i : Fin n) :
    ((L.layer d).atI i).dom x ↔
    ∃ y, screen L.T (L.input i) d x y ∧ (L.source.atI i).dom y :=
  (L.source.atI i).expand_dom (h := L.double i d)

theorem covers (d : Fin (q+1)) (hx : L.source.dom x) : (L.layer d).dom x := by
  obtain ⟨i,hi⟩ := hx
  exact ⟨i,(L.near d i).mpr ⟨x,(screen _ _ _).self _,hi⟩⟩

theorem out_le (d) : (L.out d).test ≤ L.bound := by
  refine le_trans (L.layer d).select_le ((L.layer d).test_le ?_)
  intro i x y h
  obtain ⟨a,b,ha,hb,hc⟩ := h
  have ht : screen L.T (L.input i) d ≤ L.T.power (2*q+2) :=
    le_trans (screen_le (L.leT i) d) (Test.power_le le_rfl (by omega))
  exact ⟨a,b,ht ha,Or.inr ⟨i,hb⟩,ht hc⟩

theorem saturated (d) (i : Fin n) : ((L.layer d).atI i).Stable (L.input i) := by
  intro x y h e
  obtain ⟨u,hu,hc⟩ := (L.near d i).mp h
  exact ⟨u,u,hu,hc,(screen _ _ _).rev (screen_left hu ((L.input i).rev e))⟩

theorem later {j k : Fin (q+1)} (hjk : j < k) (i : Fin n)
    (h : ((L.layer j).atI i).dom x) (e : L.T x y) : (L.layer k).atI i x y := by
  obtain ⟨v,hv,hc⟩ := (L.near j i).mp h
  exact ⟨v,v,screen_next (L.leT i) hv (L.T.self _) hjk,hc,
    (screen _ _ _).rev (screen_next (L.leT i) hv (L.T.rev e) hjk)⟩

def Charge (x y : X) (j : Fin (q+1)) (i : Fin n) :=
  (((L.layer j).atI i).dom x ∨ ((L.layer j).atI i).dom y) ∧ ¬(L.layer j).atI i x y

theorem charged (hx : L.source.dom x) (hy : L.source.dom y) {j : Fin (q+1)}
    (e : ¬L.out j x y) : ∃ i, L.Charge x y j i :=
  (L.layer j).split (L.covers j hx) (L.covers j hy) e

theorem incoming {j : Fin (q+1)} {i : Fin n} (h : L.Charge x y j i) :
    ¬L.input i x y := by
  intro e
  apply h.2
  rcases h.1 with hx|hy
  · exact L.saturated j i hx e
  · exact ((L.layer j).atI i).rev (L.saturated j i hy ((L.input i).rev e))

theorem one_charge {i : Fin n} {j k : Fin (q+1)} (e : L.T x y)
    (h : L.Charge x y j i) (g : L.Charge x y k i) : j = k := by
  have aux (a b : Fin (q+1)) (ha : L.Charge x y a i) (hb : L.Charge x y b i)
      (hl : a < b) : False := by
    apply hb.2
    rcases ha.1 with hx|hy
    · exact L.later hl i hx e
    · exact ((L.layer b).atI i).rev (L.later hl i hy (L.T.rev e))
  exact le_antisymm (le_of_not_gt (aux _ _ g h)) (le_of_not_gt (aux _ _ h g))

end Round
end Division

end SolvableHyperfinite
end
end

/- Source module SolvableProof.Division -/
section
set_option maxHeartbeats 900000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

variable {X Z Y : Type*} [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Y]

variable {A : Ambient X} {x y z u v : X} {m n k : ℕ}

namespace Division

variable [MeasurableEq X] {q : ℕ}

/-- The number of labels separating a fixed pair. -/
def score (R : Fin n → Part A) (x y : X) : ℕ :=
  ∑ i, if R i x y then 0 else 1

theorem score_card (R : Fin n → Part A) (x y : X) :
    score R x y = Fintype.card {i // ¬R i x y} := by
  rw [Fintype.card_subtype]
  calc
    _ = ∑ i, if ¬R i x y then (1:ℕ) else 0 := by simp [score]
    _ = _ := by rw [Finset.sum_boole]; simp

theorem Round.score_le (L : Round A n q) (hx : L.source.dom x) (hy : L.source.dom y)
    (e : L.T x y) :
    (if L.out 0 x y then 0 else 1) + score (fun i : Fin q => L.out i.succ) x y ≤
      score L.input x y := by
  have h : score L.out x y ≤ score L.input x y := by
    rw [score_card,score_card]
    let I := {j : Fin (q+1) // ¬L.out j x y}
    choose f hf using fun j : I => L.charged hx hy j.property
    let g : I → {i // ¬L.input i x y} := fun j => ⟨f j,L.incoming (hf j)⟩
    apply Fintype.card_le_of_injective g
    intro a b he
    have ha : f a = f b := congrArg Subtype.val he
    have hc := hf a
    rw [ha] at hc
    exact Subtype.ext (L.one_charge e hc (hf b))
  unfold score at *
  rwa [Fin.sum_univ_succ] at h

/-- All decisions, including the next stage's number of incoming partitions,
may be specified in advance using upper bounds. -/
structure Plan (A : Ambient X) (k : ℕ → ℕ) [MeasurableEq X] where
  B : ℕ → Test A
  T : ℕ → Test A
  families : ∀ n, Batch A (k n)
  old : ∀ n, B n ≤ T n
  diameter : ∀ n, ((T n).power (2*k (n+1)+2)).via (families n).test ≤ B (n+1)
  apart : ∀ n, (families n).Apart ((T n).power (4*k (n+1)+4)).rel

namespace Plan

variable {k : ℕ → ℕ} (P : Plan A k)

def Input (n : ℕ) := {f : Fin (k n) → Part A // ∀ i, (f i).test ≤ P.B n}

def make (n : ℕ) (I : P.Input n) : Round A (k n) (k (n+1)) where
  T := P.T n
  input := I.val
  leT i := le_trans (I.property i) (P.old n)
  source := P.families n
  sep := P.apart n

def wire : ∀ n, P.Input n
  | 0 => ⟨fun _ => Part.diag A,fun _ _ _ h => by
      change _ = _ at h
      rw [h]; exact (P.B _).self _⟩
  | n+1 => ⟨fun i => (P.make n (wire n)).out i.succ,
      fun i => le_trans ((P.make n (wire n)).out_le i.succ) (P.diameter n)⟩

def round (n : ℕ) := P.make n (P.wire n)
def output (n : ℕ) := (P.round n).out 0

theorem output_le (n : ℕ) : (P.output n).test ≤ P.B (n+1) :=
  le_trans ((P.round n).out_le 0) (P.diameter n)

theorem count (hn : (P.families n).dom x) (hm : (P.families n).dom y) (e : P.T n x y) :
    (if P.output n x y then 0 else 1) + score (P.wire (n+1)).val x y ≤
      score (P.wire n).val x y := by
  rw [wire]
  exact (P.round n).score_le hn hm e

theorem eventual (h : ∃ m, ∀ n ≥ m,
    (P.families n).dom x ∧ (P.families n).dom y ∧ P.T n x y) :
    ∃ m, ∀ n ≥ m, P.output n x y := by
  obtain ⟨a,ha⟩ := h
  let s := fun n => score (P.wire n).val x y
  have he : ∃ i, ∃ n ≥ a, s n = i := ⟨s a,a,le_rfl,rfl⟩
  obtain ⟨b,hb,hmin⟩ := Nat.find_spec he
  have lower (n : ℕ) (hn : a ≤ n) : s b ≤ s n := by
    rw [hmin]
    exact Nat.find_min' he ⟨n,hn,rfl⟩
  have upper (n : ℕ) (hn : b ≤ n) : s n ≤ s b := by
    induction n,hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      obtain ⟨hx,hy,hxy⟩ := ha n (by omega)
      exact le_trans (le_trans (Nat.le_add_left _ _) (P.count hx hy hxy)) ih
  refine ⟨b,?_⟩
  intro n hn
  obtain ⟨hx,hy,hxy⟩ := ha n (by omega)
  by_contra h
  have hl : 1+s (n+1) ≤ s n := by simpa only [if_neg h] using P.count hx hy hxy
  have := lower (n+1) (by omega)
  have := upper n hn
  omega

end Plan
end Division

end SolvableHyperfinite
end
end

/- Source module SolvableProof.Divide -/
section
set_option maxHeartbeats 1100000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  [MeasurableConstSMul G X]

namespace Sys
variable {D : Sys G X} {x y z : X} {p q n m N M : ℕ} {a b g f s : G}
variable [Countable G] [MeasurableEq X] {P Q : X → Prop}
variable {H : Home D} {R S T : Test D.toAmbient}

/-- A count of divisions may also be used with nonuniform local bounds. -/
theorem divide {k : ℕ → ℕ} (L : Division.Plan D.toAmbient k) (H : Home D)
    (hb : ∀ n, D.Limited (L.B n).rel)
    (ht : ∀ n, H.ball n ≤ L.T n)
    (hc : ∀ x, P x → ∀ y, D.E x y → ∃ m, ∀ n ≥ m, (L.families n).dom y) :
    D.Small P := by
  apply small_approx L.output
  · intro n x
    obtain ⟨m,hm⟩ := hb (n+1) x
    exact ⟨m,fun _ e => hm _ (L.output_le n e)⟩
  intro x hx y e
  obtain ⟨a,ha⟩ := hc _ hx x (.refl _ _)
  obtain ⟨b,hb⟩ := hc _ hx y e
  obtain ⟨p,hp⟩ := H.cost e
  exact L.eventual ⟨a+b+p,fun n hn =>
    ⟨ha _ (by omega), hb _ (by omega), ht n (H.up (by omega) hp)⟩⟩

namespace Home

variable {k : ℕ → ℕ}

def cap (H : Home D) (F : ∀ n, Batch D.toAmbient (k n)) : ℕ → Test D.toAmbient
  | 0 => (Part.diag _).test
  | n+1 => (( (H.ball n).sum (cap H F n)).power (2*k (n+1)+2)).via (F n).test

def target (H : Home D) (F : ∀ n, Batch D.toAmbient (k n)) (n : ℕ) :=
  ((H.ball n).sum (H.cap F n)).power (4*k (n+1)+4)

theorem cap_control (H : Home D) {F : ∀ n, Batch D.toAmbient (k n)}
    (h : ∀ n, H.Controls (F n).test) (n : ℕ) : H.Controls (H.cap F n) := by
  induction n with
  | zero => exact H.controls_diag
  | succ n ih => exact (((H.controls_ball n).sum ih).power _).via (h n)

theorem divide_control (H : Home D) (F : ∀ n, Batch D.toAmbient (k n))
    (h : ∀ n, H.Controls (F n).test)
    (hs : ∀ n, (F n).Apart (H.target F n).rel)
    (hc : ∀ x, P x → ∀ y, D.E x y → ∃ m, ∀ n ≥ m, (F n).dom y) :
    D.Small P := by
  let L : Division.Plan D.toAmbient k := {
    B := H.cap F
    T := fun n => (H.ball n).sum (H.cap F n)
    families := F
    old := fun _ => Test.right _ _
    diameter := fun n => by rw [cap]
    apart := hs }
  exact divide L H (fun n => (H.cap_control h n).limited) (fun _ => Test.left _ _) hc

end Home

end Sys
end SolvableHyperfinite
end
end

/- Source module SolvableProof.Visits -/
section
set_option maxHeartbeats 1100000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  [MeasurableConstSMul G X]

namespace Sys
variable {D : Sys G X} {x y z : X} {p q n m N M : ℕ} {a b g f s : G}
variable [Countable G] [MeasurableEq X] {P Q : X → Prop}
variable {H : Home D} {R S T : Test D.toAmbient}

namespace Visits

variable {k : ℕ} (V : ℕ → Test D.toAmbient) (F : ℕ → Batch D.toAmbient k)

/-- A bound independent of the family index. -/
def bound : ℕ → Test D.toAmbient
  | 0 => (Part.diag _).test
  | n+1 => ((bound n).via (V n)).via (F n).test

def shell (n : ℕ) := (bound V F n).via (V n)

theorem control (hv : ∀ n, H.Controls (V n)) (hf : ∀ n, H.Controls (F n).test)
    (n) : H.Controls (bound V F n) := by
  induction n with
  | zero => exact H.controls_diag
  | succ n ih => exact (ih.via (hv n)).via (hf n)

def Far : Prop := ∀ n, (F n).Apart ((shell V F n).power 2).rel

def State (n : ℕ) := {R : Part D.toAmbient // R.test ≤ bound V F n}

variable (hs : Far V F)

def zone (I : State V F n) := I.val.test.via (V n)

theorem zone_le (I : State V F n) : zone V F I ≤ shell V F n :=
  Test.via_mono I.property le_rfl

include hs in
theorem sep (I : State V F n) (i : Fin k) :
    ∀ ⦃x y z⦄, ((F n).atI i).dom x → ((F n).atI i).dom y →
      zone V F I x z → zone V F I z y → (F n).atI i x y :=
  fun _ _ _ hx hy h g => hs n i hx hy
    (Test.path_add (Test.step (zone_le V F I h)) (Test.step (zone_le V F I g)))

def wide (hs : Far V F) (I : State V F n) (i : Fin k) :=
  ((F n).atI i).expand (zone V F I) (sep V F hs I i)

include hs in
theorem stable (I : State V F n) (i : Fin k) : (wide V F hs I i).Stable I.val := by
  intro x y hx e
  obtain ⟨u,v,h,k,l⟩ := hx
  obtain ⟨a,b,ha,hb,hc⟩ := l
  exact ⟨u,v,h,k,a,b,ha,hb,I.val.join hc e⟩

def advance (hs : Far V F) (I : State V F n) (i : Fin k) : State V F (n+1) := by
  refine ⟨(wide V F hs I i).absorb _ (stable V F hs I i),?_⟩
  intro x y h
  rw [bound]
  rcases h with ⟨a,b,ha,hb,hc⟩ | ⟨_,h⟩
  · exact ⟨a,b,zone_le V F I ha,Or.inr ⟨i,hb⟩,zone_le V F I hc⟩
  · exact Test.via_outer _ _ (Test.via_outer _ _ (I.property h))

def run (hs : Far V F) (i : Fin k) : ∀ n, State V F n
  | 0 => ⟨Part.diag _,le_refl _⟩
  | n+1 => advance V F hs (run hs i n) i

include hs in
theorem nested (i : Fin k) (hn : n ≤ m) : (run V F hs i n).val.nest (run V F hs i m).val := by
  induction m,hn using Nat.le_induction with
  | base => exact Part.nest.refl _
  | succ m _ ih =>
    apply ih.trans
    rw [run]
    exact Cell.absorb_nest _ _ (stable V F hs (run V F hs i m) i)

include hs in
theorem captures (i : Fin k) (u : X) (hu : ((F n).atI i).dom u)
    (hx : V n u x) (hy : V n u y) : (run V F hs i (n+1)).val x y := by
  rw [run]
  let I := run V F hs i n
  have hv : V n ≤ zone V F I := Test.via_inner _ _
  exact Or.inl ⟨u,u,hv ((V n).rev hx),hu,hv hy⟩

def Solved (x : X) := ∃ i, ∀ y, D.E x y → ∃ n u,
  ((F n).atI i).dom u ∧ V n u x ∧ V n u y

include hs in
theorem small (hv : ∀ n, H.Controls (V n)) (hf : ∀ n, H.Controls (F n).test) :
    D.Small (Solved V F) := by
  apply Small.count
  intro i
  apply small_increasing (fun n => (run V F hs i n).val) (fun _ _ h => nested V F hs i h)
  · exact fun n => ((control V F hv hf n).sub (run V F hs i n).property).limited
  intro x h y e
  obtain ⟨n,u,hu,hx,hy⟩ := h _ e
  exact ⟨_,captures V F hs i u hu hx hy⟩

end Visits

end Sys
end SolvableHyperfinite
end
end

/- Source module SolvableProof.Height -/
section
set_option maxHeartbeats 1100000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  [MeasurableConstSMul G X]

namespace Sys
variable {D : Sys G X} {x y z : X} {p q n m N M : ℕ} {a b g f s : G}
variable [Countable G] [MeasurableEq X] {P Q : X → Prop}
variable {H : Home D} {R S T : Test D.toAmbient}

namespace Home

def step (H : Home D) (R : Test D.toAmbient) (s : ℕ) := (H.ball s).sum R
def travel (H : Home D) (R : Test D.toAmbient) (s : ℕ) := (H.step R s).power s

theorem grow (H : Home D) (R : Test D.toAmbient) (h : n ≤ m) : H.step R n ≤ H.step R m :=
  Test.sum_le (le_trans (H.up h) (Test.left _ _)) (Test.right _ _)

theorem farther (H : Home D) (R : Test D.toAmbient) (h : n ≤ m) : H.travel R n ≤ H.travel R m :=
  Test.power_le (H.grow R h) h

theorem triangle (H : Home D) {R : Test D.toAmbient}
    (h : H.travel R p x y) (k : H.travel R q y z) : H.travel R (p+q) x z :=
  Test.path_add (Test.path_map (R := H.step R p) h (H.grow R (by omega)))
    (Test.path_map (R := H.step R q) k (H.grow R (by omega)))

theorem reach (H : Home D) (R : Test D.toAmbient) (h : D.E x y) :
    ∃ n, H.travel R n x y := by
  obtain ⟨n,hn⟩ := H.cost h
  exact ⟨n+1, (H.step R (n+1)).le_power (by omega)
    (Or.inl (H.up (Nat.le_succ _) hn))⟩

theorem edge (H : Home D) (R : Test D.toAmbient) (h : H.step R p x y) :
    H.travel R (p+1) x y :=
  (H.step R (p+1)).le_power (by omega) (H.grow R (Nat.le_succ _) h)

variable (H R) (Z : ℕ → X → Prop)

def Ceiling (x : X) (a : ℕ) : Prop :=
  ∀ p s : ℕ, ∀ u : X, H.travel R s x u → Z p u → p < a+s

def high (x : X) := ¬∃ a, H.Ceiling R Z x a
def height (x : X) := first (H.Ceiling R Z x)

theorem bm_ceiling (hZ : ∀ p, BM (Z p)) (a : ℕ) : BM (fun x => H.Ceiling R Z x a) := by
  apply BM.all
  intro p
  apply BM.all
  intro s
  apply D.toAmbient.forall_of (f := id) measurable_id
  · exact fun _ _ h => (H.travel R s).ambient h
  · exact fun _ h => (H.travel R s).br.pull measurable_id h
  · exact fun _ h => ((hZ p).pull h).imp (BM.const _)

theorem bm_height (hZ : ∀ p, BM (Z p)) : Measurable (H.height R Z) :=
  first_meas (r := H.Ceiling R Z) (H.bm_ceiling R Z hZ)

variable {H R Z}

theorem Ceiling.move (h : H.Ceiling R Z x n) (e : H.travel R p x y) :
    H.Ceiling R Z y (n+p) := by
  intro q s u hu hz
  have hh := h q (p+s) u (H.triangle e hu) hz
  omega

theorem height_le (e : H.travel R p x y) (Z : ℕ → X → Prop) :
    H.height R Z y ≤ H.height R Z x + p := by
  by_cases he : ∃ a, H.Ceiling R Z x a
  · exact first_le (p := H.Ceiling R Z y) ((first_spec he).move e)
  · have hn : ¬∃ a, H.Ceiling R Z y a := fun ⟨_,h⟩ =>
      he ⟨_,h.move ((H.travel _ _).rev e)⟩
    rw [height, first,dif_neg hn]
    omega

theorem height_avoids (h : ¬H.high R Z x) (e : Z p x) : p < H.height R Z x := by
  have hc : H.Ceiling R Z x (H.height R Z x) := first_spec (not_not.mp h)
  exact hc p 0 x ((H.travel R 0).self _) e

theorem high.visits (h : H.high R Z x) (m : ℕ) :
    ∃ p ≥ m, ∃ u, Z p u ∧ H.travel R p x u := by
  have hn : ¬H.Ceiling R Z x m := fun hh => h ⟨m,hh⟩
  unfold Ceiling at hn
  push Not at hn
  obtain ⟨p,s,u,hu,hz,hp⟩ := hn
  exact ⟨p,by omega,u,hz,H.farther R (by omega) hu⟩

end Home

end Sys
end SolvableHyperfinite
end
end

/- Source module SolvableProof.Rare -/
section
set_option maxHeartbeats 1100000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  [MeasurableConstSMul G X]

namespace Sys
variable {D : Sys G X} {x y z : X} {p q n m N M : ℕ} {a b g f s : G}
variable [Countable G] [MeasurableEq X] {P Q : X → Prop}
variable {H : Home D} {R S T : Test D.toAmbient}

namespace Home

theorem finite_frequent {I : Type*} [Finite I] {P : I → ℕ → Prop}
    (h : ∀ m, ∃ n ≥ m, ∃ i, P i n) : ∃ i, ∀ m, ∃ n ≥ m, P i n := by
  by_contra! hneg
  choose a ha using hneg
  letI := Fintype.ofFinite I
  obtain ⟨n,hn,i,hi⟩ := h (Finset.univ.sup a)
  exact ha i n ((Finset.le_sup (f := a) (Finset.mem_univ i)).trans hn) hi

def trial {k : ℕ} (h : X → ℕ) (F : ℕ → Batch D.toAmbient k) (p : ℕ) (x : X) :=
  h x ≤ p ∧ (F p).dom x

theorem bm_trial {k : ℕ} {h : X → ℕ} (hh : Measurable h)
    (F : ℕ → Batch D.toAmbient k) (p : ℕ) : BM (trial h F p) :=
  (BM.test hh (· ≤ p)).conj (F p).bm

theorem small_high {k : ℕ} {h : X → ℕ} {F : ℕ → Batch D.toAmbient k}
    {V : ℕ → Test D.toAmbient} (hv : ∀ n, H.Controls (V n))
    (hf : ∀ n, H.Controls (F n).test) (hs : Visits.Far V F)
    (he : ∀ p, ∀ ⦃x y⦄, h x ≤ p → H.travel R (2*p) x y → V p x y) :
    D.Small (H.high R (trial h F)) := by
  apply (Visits.small V F hs hv hf).sub
  intro x hx
  have ha : ∀ m, ∃ p ≥ m, ∃ i, ∃ u, h u ≤ p ∧ ((F p).atI i).dom u ∧ H.travel R p x u := by
    intro m
    obtain ⟨p,hp,u,⟨hu,i,hi⟩,he⟩ := hx.visits m
    exact ⟨p,hp,i,u,hu,hi,he⟩
  obtain ⟨i,hi⟩ := finite_frequent (P := fun i p =>
    ∃ u, h u ≤ p ∧ ((F p).atI i).dom u ∧ H.travel R p x u) ha
  refine ⟨i,?_⟩
  intro y e
  obtain ⟨n,hn⟩ := H.reach R e
  obtain ⟨p,hp,u,hu,hi,ht⟩ := hi n
  have hm := (H.travel R p).rev ht
  exact ⟨p,u,hi,he p hu (H.farther _ (by omega) hm),
    he p hu (H.farther _ (by omega) (H.triangle hm hn))⟩

end Home

end Sys
end SolvableHyperfinite
end
end

/- Source module SolvableProof.Speed -/
section
set_option maxHeartbeats 1100000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  [MeasurableConstSMul G X]

namespace Sys
variable {D : Sys G X} {x y z : X} {p q n m N M : ℕ} {a b g f s : G}
variable [Countable G] [MeasurableEq X] {P Q : X → Prop}
variable {H : Home D} {R S T : Test D.toAmbient}

namespace Home

/-- A uniform multiplicative height bound on one elementary move. -/
structure Speed (H : Home D) (R : Test D.toAmbient) (K : ℕ) (h : X → ℕ) : Prop where
  pos : 1 ≤ K
  low : ∀ x, 1 ≤ h x
  bm : Measurable h
  gain : ∀ s, ∀ ⦃x y⦄, H.step R s x y → h y ≤ K*(s+1)*h x

def stretch (K d : ℕ) := (K*(d+1))^d
def base (K d : ℕ) := stretch K d + 2
def band (K d u : ℕ) := Nat.log (base K d) u
def choice (K d u : ℕ) := base K d ^ (band K d u + 1)
def stripe (K d u : ℕ) := decide (band K d u % 2 = 0)

variable {K d : ℕ} {h : X → ℕ}

theorem base_pos (K d) : 1 < base K d := by unfold base; omega

theorem choice_high (K d u) : u < choice K d u :=
  Nat.lt_pow_succ_log_self (base_pos K d) u

theorem choice_le (K d) {u : ℕ} (h : 1 ≤ u) : choice K d u ≤ base K d*u := by
  rw [choice,pow_succ',band]
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))

theorem band_next (K d) {u v : ℕ} (h : v ≤ stretch K d * u) :
    band K d v ≤ band K d u + 1 := by
  by_cases hv : v = 0
  · simp [band,hv]
  have hs : base K d * u < base K d * choice K d u :=
    Nat.mul_lt_mul_of_pos_left (choice_high K d u) (by have := base_pos K d; omega)
  by_contra! hl
  have ha := Nat.pow_le_pow_right (n := base K d) (by have := base_pos K d; omega)
    (show (band K d u+1)+1 ≤ band K d v by omega)
  have hb := ha.trans (Nat.pow_log_le_self (base K d) hv)
  rw [pow_succ'] at hb
  have hc : stretch K d * u ≤ base K d * u :=
    Nat.mul_le_mul_right _ (by unfold base; omega)
  exact (not_le_of_gt hs) (hb.trans (h.trans hc))

theorem Speed.along (a : H.Speed R K h) (he : H.travel R d x y) :
    h y ≤ stretch K d*h x := by
  suffices aux : ∀ m x, (H.step R d).path m x y → h y ≤ (K*(d+1))^m * h x from aux _ _ he
  intro m x e
  induction m generalizing x with
  | zero => simp [Test.path_zero e]
  | succ m ih =>
    obtain ⟨z,hz,hk⟩ := e
    rw [pow_succ,mul_assoc]
    exact (ih z hk).trans (Nat.mul_le_mul_left _ (a.gain _ hz))

theorem Speed.band_eq (a : H.Speed R K h) (he : H.travel R d x y)
    (hc : stripe K d (h x) = stripe K d (h y)) : band K d (h x) = band K d (h y) := by
  have hx := band_next K d (a.along he)
  have hy := band_next K d (a.along ((H.travel R d).rev he))
  simp only [stripe,decide_eq_decide] at hc
  omega

theorem Speed.raise (a : H.Speed R K h) {Z : ℕ → X → Prop} (hb : ∀ p, BM (Z p)) :
    H.Speed R (K+2) (fun x => max (h x) (H.height R Z x)) := by
  refine ⟨by omega,fun x => le_trans (a.low x) (le_max_left _ _),
    count_map₂ a.bm (H.bm_height R Z hb) max,?_⟩
  intro s x y e
  let v := max (h x) (H.height R Z x)
  have hv : 1 ≤ v := le_trans (a.low x) (le_max_left _ _)
  have ht : H.height R Z y ≤ v + (s+1) :=
    (height_le (H.edge _ e) Z).trans (Nat.add_le_add_right (le_max_right _ _) _)
  apply max_le
  · exact (a.gain s e).trans
      (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (le_max_left _ _))
  · apply ht.trans
    calc
      v+(s+1) ≤ (s+1)*v+(s+1)*v :=
        Nat.add_le_add (Nat.le_mul_of_pos_left _ (by omega)) (Nat.le_mul_of_pos_right _ hv)
      _ = 2*(s+1)*v := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

theorem Speed.update (a : H.Speed R K h) (d : ℕ)
    (he : ∀ ⦃x y⦄, S x y → R x y ∨ band K d (h x) = band K d (h y)) :
    H.Speed S (K+base K d) h := by
  refine ⟨by have := a.pos; omega,a.low,a.bm,?_⟩
  intro s x y e
  have hs (f : H.step R s x y) : h y ≤ (K+base K d)*(s+1)*h x :=
    (a.gain _ f).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
  rcases e with e|e
  · exact hs (Or.inl e)
  rcases he e with g|g
  · exact hs (Or.inr g)
  have h₀ : choice K d (h x) = choice K d (h y) := by unfold choice; rw [g]
  exact (choice_high K d (h y)).le.trans (h₀.ge.trans ((choice_le K d (a.low x)).trans
    (Nat.mul_le_mul_right _ (le_trans (Nat.le_add_left _ _)
      (Nat.le_mul_of_pos_right _ (by omega))))))

theorem Speed.initial (H : Home D) (R : Test D.toAmbient) :
    H.Speed R 1 (fun _ => 1) :=
  ⟨le_rfl,fun _ => le_rfl,measurable_const,fun _ _ _ _ => by simp⟩

end Home

end Sys
end SolvableHyperfinite
end
end

/- Source module SolvableProof.Walk -/
section
set_option maxHeartbeats 1200000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open scoped Pointwise
variable {G X : Type*} [Group G]

structure Scale (G : Type*) [Group G] where
  ok : Set G → Prop
  finite : ∀ ⦃S⦄, Set.Finite S → ok S
  sub : ∀ ⦃S T⦄, S ⊆ T → ok T → ok S
  union : ∀ ⦃S T⦄, ok S → ok T → ok (S ∪ T)
  mul : ∀ ⦃S T⦄, ok S → ok T → ok (S*T)

namespace Scale

def bottom (G : Type*) [Group G] : Scale G where
  ok := Set.Finite
  finite _ h := h
  sub _ _ h k := k.subset h
  union _ _ h k := h.union k
  mul _ _ h k := h.mul k

theorem unions (B : Scale G) {I : Type*} [Finite I] {S : I → Set G}
    (h : ∀ i, B.ok (S i)) : B.ok (⋃ i, S i) := by
  letI := Fintype.ofFinite I
  suffices aux : ∀ t : Finset I, B.ok (⋃ i ∈ t, S i) by simpa using aux Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty => simpa using B.finite Set.finite_empty
  | @insert i t hi ih => simpa using B.union (h i) ih

theorem power (B : Scale G) {S : Set G} (h : B.ok S) (n : ℕ) : B.ok (S^n) := by
  induction n with
  | zero => rw [pow_zero]; exact B.finite (Set.finite_singleton _)
  | succ n ih => rw [pow_succ]; exact B.mul ih h

end Scale

abbrev Trace (G X : Type*) := X → G → X → Prop

/-- A path labelled by the product of its chosen witnesses. -/
inductive Walk (P : Trace G X) : ℕ → X → G → X → Prop
  | nil (x : X) : Walk P 0 x 1 x
  | more {k : ℕ} {x y z : X} {f g : G} (prior : Walk P k x f y)
      (last : P y g z) : Walk P (k+1) x (g*f) z

namespace Walk

variable {P Q : Trace G X} {x y z : X} {f g : G} {n m : ℕ}

theorem labels (h : Walk P n x g y) {B : Set G}
    (ha : ∀ ⦃x a y⦄, P x a y → a ∈ B) : g ∈ B^n := by
  induction h with
  | nil => simp
  | more _ e ih => rw [pow_succ']; exact Set.mul_mem_mul (ha e) ih

theorem change (h : Walk P n x g y)
    (ht : ∀ ⦃k f u a v⦄, k < n → Walk P k x f u → P u a v → Q u a v) :
    Walk Q n x g y := by
  induction h with
  | nil => exact .nil _
  | more h e ih =>
    exact .more (ih fun _ _ _ _ _ hk => ht (by omega)) (ht (by omega) h e)

theorem map (h : Walk P n x g y) (ht : ∀ ⦃x a y⦄, P x a y → Q x a y) :
    Walk Q n x g y := h.change fun _ _ _ _ _ _ _ => fun h => ht h

theorem inside [MeasurableSpace X] {A : Ambient X} {R : Part A}
    (h : Walk P n x g y) (ht : ∀ ⦃x a y⦄, P x a y → R x y) : R x y := by
  induction h with
  | nil => exact R.refl _
  | more _ e ih => exact R.join ih (ht e)

theorem path [MeasurableSpace X] {A : Ambient X} {T : Test A}
    (h : Walk P n x g y) (ht : ∀ ⦃x a y⦄, P x a y → T x y) : T.path n x y := by
  induction h with
  | nil => rfl
  | more _ e ih => exact Test.path_add ih (Test.step (ht e))

theorem lift [MeasurableSpace X] {A : Ambient X} {T : Test A}
    (h : T.path n x y) (ht : ∀ ⦃x y⦄, T x y → ∃ a, P x a y) :
    ∃ g, Walk P n x g y := by
  induction n generalizing y with
  | zero => rw [Test.path_zero h]; exact ⟨_,.nil _⟩
  | succ n ih =>
    obtain ⟨z,a,b⟩ := Test.path_split (m := n) (n := 1) h
    obtain ⟨u,hu,hv⟩ := b
    rw [Test.path_zero hv] at hu
    obtain ⟨_,hw⟩ := ih a
    obtain ⟨_,he⟩ := ht hu
    exact ⟨_,.more hw he⟩

variable [MulAction G X] [MeasurableSpace X] [MeasurableConstSMul G X]

theorem cost (D : Sys G X) (B : Set G) (hb : B.Finite) (n m : ℕ) :
    ∃ L, ∀ ⦃P : Trace G X⦄, (∀ ⦃x a y⦄, P x a y → a ∈ B ∧ D.Move m x a y) →
      ∀ ⦃x g y⦄, Walk P n x g y → D.Move L x g y := by
  induction n with
  | zero =>
    refine ⟨0,?_⟩
    intro P h x g y hh
    cases hh
    exact .refl _ _ _
  | succ n ih =>
    obtain ⟨L,hL⟩ := ih
    refine ⟨2*max m (2*L+hb.toFinset.sup D.L.len),?_⟩
    intro P h x g y hh
    cases hh with
    | @more _ _ _ _ f g k e =>
      have hv := Finset.le_sup (f := D.L.len) (hb.mem_toFinset.mpr (h e).1)
      exact ((hL h k).join (h e).2).mono (by omega)

end Walk
end SolvableHyperfinite
end
end

/- Source module SolvableProof.Admissible -/
section
set_option maxHeartbeats 1100000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  [MeasurableConstSMul G X]

namespace Sys
variable {D : Sys G X} {x y z : X} {p q n m N M : ℕ} {a b g f s : G}
variable [Countable G] [MeasurableEq X] {P Q : X → Prop}
variable {H : Home D} {R S T : Test D.toAmbient}

namespace Home

structure Adm (H : Home D) (f : X → ℕ) : Prop where
  bm : Measurable f
  bounded : ∀ p x, ∃ b, ∀ y, H.row p x y → f y ≤ b

def maximum (H : Home D) (m : ℕ) (f : X → ℕ) (x : X) :=
  first fun b => ∀ y, H.row m x y → f y ≤ b

structure Tag (H : Home D) (m : ℕ) where
  val : X → ℕ
  adm : H.Adm val
  same : ∀ ⦃x y⦄, H.row m x y → val x = val y

instance : CoeFun (Tag H m) (fun _ => X → ℕ) := ⟨Tag.val⟩

theorem finite_bound {I : Type*} [Finite I] {p : I → ℕ → Prop}
    (h : ∀ i, ∃ n, p i n) (hu : ∀ i n m, p i n → n ≤ m → p i m) :
    ∃ n, ∀ i, p i n := by
  letI := Fintype.ofFinite I
  choose b hb using h
  exact ⟨Finset.univ.sup b,fun i => hu i _ _ (hb i) (Finset.le_sup (Finset.mem_univ i))⟩

variable {f g : X → ℕ}

theorem Adm.const (H : Home D) (n : ℕ) : H.Adm (fun _ => n) :=
  ⟨measurable_const,fun _ _ => ⟨n,fun _ _ => le_rfl⟩⟩

theorem Adm.image (ha : H.Adm f) (g : ℕ → ℕ) : H.Adm (fun x => g (f x)) := by
  refine ⟨count_map ha.bm g,?_⟩
  intro p x
  obtain ⟨n,hn⟩ := ha.bounded p x
  exact ⟨(Finset.range (n+1)).sup g,fun y e =>
    Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le (hn y e)))⟩

theorem Adm.select (ha : H.Adm f) {g : ℕ → X → ℕ}
    (hg : ∀ i, H.Adm (g i)) : H.Adm (fun x => g (f x) x) := by
  refine ⟨pick_meas (g := fun x i => g i x) ha.bm (fun i => (hg i).bm),?_⟩
  intro p x
  obtain ⟨n,hn⟩ := ha.bounded p x
  choose a h using fun i => (hg i).bounded p x
  exact ⟨(Finset.range (n+1)).sup a,fun y e =>
    (h _ _ e).trans (Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le (hn y e))))⟩

theorem Adm.pair (ha : H.Adm f) (hb : H.Adm g) (op : ℕ → ℕ → ℕ) :
    H.Adm (fun x => op (f x) (g x)) :=
  ha.select (g := fun i x => op i (g x)) (fun i => hb.image _)

theorem Adm.sup {I : Type*} (F : Finset I) {a : I → X → ℕ}
    (h : ∀ i, H.Adm (a i)) : H.Adm (fun x => F.sup fun i => a i x) := by
  induction F using Finset.induction_on with
  | empty => simpa using Adm.const H 0
  | @insert i F hi ih =>
    simp only [Finset.sup_insert]
    exact (h i).pair ih max

theorem Adm.max_le (ha : H.Adm f) (e : H.row m x y) : f y ≤ H.maximum m f x :=
  first_spec (ha.bounded m x) _ e

theorem Adm.above (ha : H.Adm f) (m x) : f x ≤ H.maximum m f x :=
  ha.max_le ((H.row m).refl x)

theorem max_same (e : H.row m x y) (f : X → ℕ) :
    H.maximum m f x = H.maximum m f y := by
  apply congrArg first
  funext b
  exact propext (forall_congr' fun z => imp_congr ((H.row _).change e) Iff.rfl)

theorem Adm.major (ha : H.Adm f) (m : ℕ) : H.Adm (H.maximum m f) := by
  constructor
  · apply first_meas (r := fun x b => ∀ y, H.row m x y → f y ≤ b)
    intro b
    exact (H.row m).bm_all (p := fun _ y => f y ≤ b) measurable_id
      (fun _ h => BM.test (ha.bm.comp h) (· ≤ b))
  · intro p x
    obtain ⟨n,hn⟩ := ha.bounded (p+m) x
    refine ⟨n,fun y e => first_le (p := fun b => ∀ z, H.row m y z → f z ≤ b) ?_⟩
    exact fun z g => hn z ((H.row _).join (H.mono (by omega) e) (H.mono (by omega) g))

def Adm.tag (ha : H.Adm f) (m : ℕ) : H.Tag m :=
  ⟨_,ha.major m,fun _ _ e => max_same e f⟩

def Tag.const (H : Home D) (m n : ℕ) : H.Tag m :=
  ⟨_,.const H n,fun _ _ _ => rfl⟩

def Tag.pair (a : H.Tag m) (b : ℕ → H.Tag m) : H.Tag m where
  val x := Nat.pair (a x) (b (a x) x)
  adm := a.adm.pair (a.adm.select (g := fun i => (b i).val) (fun i => (b i).adm)) Nat.pair
  same x y e := by rw [a.same e,(b _).same e]

theorem Tag.unpair (a : H.Tag m) (b : ℕ → H.Tag m) (x : X) :
    (a.pair b x).unpair = (a x,b (a x) x) := by simp [Tag.pair]

end Home

end Sys
end SolvableHyperfinite
end
end

/- Source module SolvableProof.Serial -/
section
set_option maxHeartbeats 1200000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

/-- A countable list of tasks with a finite past at each task. -/
structure Serial (I : Type) where
  num : I → ℕ
  inj : Function.Injective num

namespace Serial
variable {I : Type} (s : Serial I)

def Before (i j : I) := s.num i < s.num j

theorem wf : WellFounded s.Before := InvImage.wf s.num Nat.lt_wfRel.wf

def prev (j : I) : Finset I :=
  (Set.finite_lt_nat (s.num j) |>.preimage s.inj.injOn).toFinset

@[simp] theorem mem {i j : I} : i ∈ s.prev j ↔ s.Before i j := Set.Finite.mem_toFinset _

theorem trans {a b c : I} (h : s.Before a b) (k : s.Before b c) :
    s.Before a c := Nat.lt_trans h k

theorem greatest (j : I) (h : (s.prev j).Nonempty) :
    ∃ i, s.Before i j ∧ ∀ k, s.Before k j → k = i ∨ s.Before k i := by
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image (s.prev j) s.num h
  refine ⟨i,s.mem.mp hi,?_⟩
  intro k hk
  rcases (hm k (s.mem.mpr hk)).eq_or_lt with e|e
  · exact Or.inl (s.inj e)
  · exact Or.inr e

def nat : Serial ℕ := ⟨id,fun _ _ e => e⟩

/-- Recursively solve constraints with access only to the preceding answers. -/
theorem fill {A : I → Type*}
    (OK : ∀ i, (∀ j, s.Before j i → A j) → A i → Prop)
    (can : ∀ i (old : ∀ j, s.Before j i → A j),
      (∀ j (hj : s.Before j i), OK j (fun k hk => old k (s.trans hk hj)) (old j hj)) →
      ∃ a, OK i old a) :
    ∃ a : ∀ i, A i, ∀ i, OK i (fun j _ => a j) (a i) := by
  have localSol : ∀ i, ∃ a : ∀ j, s.num j ≤ s.num i → A j,
      ∀ j (hj : s.num j ≤ s.num i),
        OK j (fun k hk => a k (le_trans (Nat.le_of_lt hk) hj)) (a j hj) := by
    intro i
    induction i using s.wf.induction with
    | h i ih =>
      by_cases h : (s.prev i).Nonempty
      · obtain ⟨j,hj,hg⟩ := s.greatest i h
        obtain ⟨b,hb⟩ := ih j hj
        have le (k) (hk : s.Before k i) : s.num k ≤ s.num j :=
          (hg k hk).elim (fun e => by rw [e]) Nat.le_of_lt
        obtain ⟨c,hc⟩ := can i (fun k hk => b k (le k hk))
          (fun k hk => hb k (le k hk))
        let a : ∀ k, s.num k ≤ s.num i → A k := fun k hk =>
          if e : k = i then e.symm ▸ c else b k (le k (lt_of_le_of_ne hk (mt (fun e => s.inj e) e)))
        have eq (k) (hk : s.Before k i) (hl) : a k hl = b k (le k hk) :=
          dif_neg (show k ≠ i by intro e; subst k; exact Nat.lt_irrefl _ hk)
        refine ⟨a,?_⟩
        intro k hk
        by_cases he : k = i
        · subst k
          have ee : a i hk = c := by simp [a]
          rw [ee]
          convert hc using 1
          funext j hj
          exact eq j hj (Nat.le_of_lt hj)
        · have hl : s.Before k i := lt_of_le_of_ne hk (mt (fun e => s.inj e) he)
          rw [eq _ hl hk]
          convert hb k (le k hl) using 1
          funext l hm
          exact eq l (s.trans hm hl) (Nat.le_of_lt (s.trans hm hl))
      · have hn (j) (hj : s.Before j i) : False := h ⟨j,s.mem.mpr hj⟩
        obtain ⟨a,ha⟩ := can i (fun j h => (hn j h).elim) (fun j h => (hn j h).elim)
        have eq (j) (hj : s.num j ≤ s.num i) : j = i :=
          s.inj (le_antisymm hj (le_of_not_gt (hn j)))
        refine ⟨fun j h => (eq j h).symm ▸ a,?_⟩
        intro j hj
        obtain rfl := eq j hj
        convert ha using 1
        funext k hk
        exact (hn k hk).elim
  let default : ∀ i, A i := fun i => (localSol i).choose i le_rfl
  let step := fun i (b : ∀ j, s.Before j i → A j) =>
    if h : ∃ a, OK i b a then h.choose else default i
  let out := s.wf.fix step
  refine ⟨out,?_⟩
  intro i
  induction i using s.wf.induction with
  | h i ih =>
    have h := can i (fun j _ => out j) ih
    have e : out i = step i (fun j _ => out j) := WellFounded.fix_eq _ _ _
    rw [e]
    simpa only [step,dif_pos h] using h.choose_spec

end Serial
end SolvableHyperfinite
end
end

/- Source module SolvableProof.Numbering -/
section
set_option maxHeartbeats 1200000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

namespace Serial
variable {I : Type} (s : Serial I)

def Ordered (b : I → ℕ → ℕ) (t : Serial (I × ℕ)) :=
  (∀ i u j v, s.Before j i → v ≤ b i u → t.Before (j,v) (i,u)) ∧
  ∀ i u v, v < u → t.Before (i,v) (i,u)

/-- Refine a countable task order with countably many copies of each task,
respecting all requested finite prefixes. -/
theorem numbering (b : I → ℕ → ℕ) : ∃ t, s.Ordered b t := by
  let spec (i : I) (f : ∀ j, s.Before j i → ℕ → ℕ) (g : ℕ → ℕ) : Prop :=
    (∀ u, ∃ k, g u = Nat.pair (Nat.pair (s.num i) u) k) ∧
    StrictMono g ∧ ∀ u j hj v, v ≤ b i u → f j hj v < g u
  have step : ∀ i (f : ∀ j, s.Before j i → ℕ → ℕ), ∃ g, spec i f g := by
    intro i f
    let B := fun u => (s.prev i).attach.sup fun j =>
      (Finset.range (b i u+1)).sup (f j.val (s.mem.mp j.property))
    have hb (u j hj v) (h : v ≤ b i u) : f j hj v ≤ B u := by
      have he := Finset.le_sup (f := fun j : s.prev i =>
        (Finset.range (b i u+1)).sup (f j.val (s.mem.mp j.property)))
        (Finset.mem_attach (s.prev i) ⟨j,s.mem.mpr hj⟩)
      exact le_trans (Finset.le_sup (f := f j hj)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le h))) he
    let g : ℕ → ℕ := Nat.rec (Nat.pair (Nat.pair (s.num i) 0) (B 0+1))
      (fun u v => Nat.pair (Nat.pair (s.num i) (u+1)) (v+B (u+1)+1))
    refine ⟨g,?_,strictMono_nat_of_lt_succ ?_,?_⟩
    · intro u
      cases u <;> exact ⟨_,rfl⟩
    · intro u
      exact lt_of_lt_of_le (show g u < g u+B (u+1)+1 by omega) (Nat.right_le_pair _ _)
    · intro u j hj v hv
      apply lt_of_le_of_lt (hb u j hj v hv)
      cases u with
      | zero => exact lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.right_le_pair _ _)
      | succ u => exact lt_of_lt_of_le (show B (u+1) < g u+B (u+1)+1 by omega) (Nat.right_le_pair _ _)
  obtain ⟨a,ha⟩ := s.fill (A := fun _ => ℕ → ℕ) spec (fun i f _ => step i f)
  have hinj : Function.Injective (fun p : I × ℕ => a p.1 p.2) := by
    rintro ⟨i,u⟩ ⟨j,v⟩ h
    change a i u = a j v at h
    obtain ⟨k,hk⟩ := (ha i).1 u
    obtain ⟨l,hl⟩ := (ha j).1 v
    rw [hk,hl,Nat.pair_eq_pair,Nat.pair_eq_pair] at h
    exact Prod.ext (s.inj h.1.1) h.1.2
  exact ⟨⟨_,hinj⟩, fun i u j v hj hv => (ha i).2.2 u j hj v hv,
    fun i _ _ h => (ha i).2.1 h⟩

end Serial

end SolvableHyperfinite
end
end

/- Source module SolvableProof.Jobs -/
section
set_option maxHeartbeats 1200000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  [MeasurableConstSMul G X]

namespace Sys

namespace Merge
open Home
variable {D : Sys G X} {x y z : X} {p q n m d b c : ℕ} {g : G}
variable [Countable G] [MeasurableEq X] {H : Home D}
variable {I J : Type}

/-- A finite game state. The current and earlier levels use one common
index type. No ordering on those levels is needed. -/
structure Job (D : Sys G X) (I : Type) where
  dom : X → Prop
  bm : BM dom
  count : I → ℕ
  area : I → Part D.toAmbient
  allow : I → Set G
  keep : I → Set G

def Job.refine (Q : Job D I) (H : Home D) (m : ℕ) (C L : Set G)
    (t : H.Tag m) (u : ℕ) : Job D I where
  dom x := Q.dom x ∧ t x = u
  bm := Q.bm.conj (BM.code t.adm.bm u)
  count := Q.count
  area i := (Q.area i).meet (H.row m)
  allow i := Q.allow i ∩ C
  keep i := Q.keep i ∩ L

def Job.add (Q : Job D I) (c : ℕ) : Job D (Option I) where
  dom := Q.dom
  bm := Q.bm
  count := fun i => i.elim c Q.count
  area := fun i => i.elim (Part.full _) Q.area
  allow := fun i => i.elim Set.univ Q.allow
  keep := fun i => i.elim Set.univ Q.keep

/-- Each pair in a cell carries at least one permitted translation.
The translation witnesses themselves need not be chosen measurably. -/
structure Layer (D : Sys G X) (n : ℕ) where
  F : Batch D.toAmbient n
  cert : Trace G X
  occurs : ∀ ⦃x g y⦄, cert x g y → ∃ i, F.atI i x y
  enough : ∀ i, ∀ ⦃x y⦄, F.atI i x y → ∃ g, cert x g y
  goes : ∀ ⦃x g y⦄, cert x g y → D.Goes x g y

structure Answer (Q : Job D I) (b : ℕ) where
  layer : ∀ i, Layer D (b * Q.count i)
  here : ∀ i, ∀ ⦃x⦄, (layer i).F.dom x → Q.dom x
  area : ∀ i, ∀ ⦃x g y⦄, (layer i).cert x g y → Q.area i x y
  keep : ∀ i, ∀ ⦃x g y⦄, (layer i).cert x g y → g ∈ Q.keep i

variable {Q : Job D I}

namespace Answer

def Uses (Y : Answer Q b) (x : X) (g : G) (y : X) := ∃ i, (Y.layer i).cert x g y
def covers (Y : Answer Q b) (x : X) := ∃ i, (Y.layer i).F.dom x

def Covers (Y : Answer Q b) := D.Small (fun x => Q.dom x ∧ ¬Y.covers x)
def Control (Y : Answer Q b) (H : Home D) := ∀ i, H.Controls (Y.layer i).F.test
def Budget (Y : Answer Q b) (M : ℕ) :=
  ∀ ⦃x g y⦄, Y.Uses x g y → D.Move M x g y

def Separates (Y : Answer Q b) (P : Trace G X) :=
  ∀ i, ∀ j, ∀ ⦃x g y⦄, ((Y.layer i).F.atI j).dom x → ((Y.layer i).F.atI j).dom y →
    P x g y → g ∈ Q.allow i → Q.area i x y → (Y.layer i).F.atI j x y

def Valid (Y : Answer Q b) (H : Home D) (P : Trace G X) :=
  Y.Control H ∧ Y.Covers ∧ Y.Separates P

theorem in_area (Y : Answer Q b) (i : I) (h : (Y.layer i).F.test x y) : Q.area i x y := by
  rcases h with rfl|⟨j,h⟩
  · exact (Q.area _).refl _
  obtain ⟨g,hg⟩ := (Y.layer i).enough _ h
  exact Y.area _ hg

theorem used (Y : Answer Q b) (h : Y.Uses x g y) : D.Goes x g y := by
  obtain ⟨_,h⟩ := h
  exact (Y.layer _).goes h

theorem controlled {L C : Set G} {t : H.Tag m} {u N : ℕ}
    {Y : Answer (Q.refine H m C L t u) b} (hL : L.Finite) (h : Y.Budget N) :
    Y.Control H := by
  obtain ⟨p,hp⟩ := D.moves_bounded hL.toFinset N
  intro i
  apply (H.controls_ball (m+p)).sub
  apply Batch.test_le
  intro j x y e
  obtain ⟨g,hg⟩ := (Y.layer i).enough j e
  have hu := (hp (hL.mem_toFinset.mpr (Y.keep i hg).2) (h ⟨i,hg⟩)).u
  exact ⟨hu.mono (by omega),H.mono (by omega) (Y.area _ hg).2⟩

end Answer

/-- Finite-stage strategy, with the last stage making actual Borel cells.
Only one common group bound is needed at any round. -/
def Plays (H : Home D) : List (Scale G) → {I : Type} → Job D I → Prop
  | [], _, Q => ∀ (m : ℕ) (C : Set G), C.Finite → ∀ N : ℕ,
      ∃ t : H.Tag m, ∀ u : ℕ, ∃ L : Set G, L.Finite ∧
      ∃ Y : Answer (Q.refine H m C L t u) 1, (∃ M, Y.Budget M) ∧
        Y.Covers ∧ Y.Separates (D.Move N)
  | B :: tail, _, Q => ∀ (m : ℕ) (C : Set G), B.ok C →
      ∃ t : H.Tag m, ∀ u : ℕ, ∃ L : Set G, B.ok L ∧ ∃ c : ℕ,
        Plays H tail ((Q.refine H m C L t u).add c)

end Merge

end Sys
end SolvableHyperfinite
end
end

/- Source module MetabelianProof.PaletteExtension -/
section
namespace LocalHirschHyperfinite.FiniteNeighborColoring

variable {X : Type*} {d p : ℕ}

/-- A coloring is proper on a domain when it separates every edge inside that domain. -/
def ProperOn (edge : Fin d → X → X) (D : Set X) (q : X → Fin p) : Prop :=
  ∀ i x, x ∈ D → edge i x ∈ D → edge i x ≠ x → q x ≠ q (edge i x)

private theorem exists_fresh (hp : d + 1 ≤ p) (f : Fin d → Fin p) :
    ∃ c : Fin p, ∀ i, c ≠ f i := by
  classical
  by_contra! h
  have hsub : (Finset.univ : Finset (Fin p)) ⊆ Finset.univ.image f := by
    intro c _
    obtain ⟨i, hi⟩ := h c
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi.symm⟩
  have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
  simp only [Finset.card_univ, Fintype.card_fin] at hcard
  omega

private theorem extend_one (edge : Fin d → X → X) (hs : Symmetric edge)
    (hp : d + 1 ≤ p) (D : Set X) (q : X → Fin p) (hq : ProperOn edge D q)
    (z : X) : ∃ q' : X → Fin p, ProperOn edge (insert z D) q' ∧
      ∀ x ∈ D, q' x = q x := by
  classical
  by_cases hz : z ∈ D
  · exact ⟨q, by simpa only [Set.insert_eq_of_mem hz] using hq, fun _ _ => rfl⟩
  obtain ⟨c, hc⟩ := exists_fresh hp (fun i => q (edge i z))
  let q' := Function.update q z c
  have hz' : q' z = c := Function.update_self _ _ _
  have hne (x : X) (hx : x ≠ z) : q' x = q x := Function.update_of_ne hx _ _
  refine ⟨q', ?_, fun x hx => hne x (fun h => hz (h ▸ hx))⟩
  intro i x hx hix hi
  by_cases hxz : x = z
  · subst x
    rw [hz', hne _ hi]
    exact hc i
  by_cases hixz : edge i x = z
  · obtain ⟨j, hj⟩ := hs i x hi
    rw [hixz] at hj
    rw [hixz, hz', hne _ hxz]
    exact ((hc j : c ≠ q (edge j z)).trans_eq (congrArg q hj)).symm
  · rw [hne _ hxz, hne _ hixz]
    exact hq i x ((Set.mem_insert_iff.mp hx).resolve_left hxz)
      ((Set.mem_insert_iff.mp hix).resolve_left hixz) hi

/-- Extend a proper partial coloring of a countable graph using one more color
than the maximum number of neighbors. -/
theorem extend_properOn [Countable X] [Nonempty X]
    (edge : Fin d → X → X) (hs : Symmetric edge) (hp : d + 1 ≤ p)
    (D : Set X) (q : X → Fin p) (hq : ProperOn edge D q) :
    ∃ q' : X → Fin p, Proper edge q' ∧ ∀ x ∈ D, q' x = q x := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat X
  let Stage := {s : Set X × (X → Fin p) // ProperOn edge s.1 s.2}
  let s₀ : Stage := ⟨(D, q), hq⟩
  let step (n : ℕ) (s : Stage) := extend_one edge hs hp s.val.1 s.val.2 s.prop (e n)
  let next (n : ℕ) (s : Stage) : Stage :=
    ⟨(insert (e n) s.val.1, (step n s).choose), (step n s).choose_spec.1⟩
  let S : ℕ → Stage := Nat.rec s₀ next
  have hDomain (n : ℕ) : (S (n+1)).val.1 = insert (e n) (S n).val.1 := rfl
  have hStable (n : ℕ) (v : X) (hv : v ∈ (S n).val.1) :
      (S (n+1)).val.2 v = (S n).val.2 v := (step n (S n)).choose_spec.2 v hv
  have hDom : Monotone (fun n => (S n).val.1) :=
    monotone_nat_of_le_succ fun n => by
      change (S n).val.1 ⊆ (S (n+1)).val.1
      rw [hDomain]
      exact Set.subset_insert _ _
  have hEq (n m : ℕ) (hnm : n ≤ m) (v : X) (hv : v ∈ (S n).val.1) :
      (S m).val.2 v = (S n).val.2 v :=
    Nat.le_induction rfl (fun r hnr ih => (hStable r v (hDom hnr hv)).trans ih) m hnm
  have occurs (v : X) : ∃ n, v ∈ (S n).val.1 := by
    obtain ⟨n, rfl⟩ := he v
    exact ⟨n+1, by rw [hDomain]; exact Set.mem_insert _ _⟩
  let q' (v : X) := (S (occurs v).choose).val.2 v
  have hq' (n : ℕ) (v : X) (hv : v ∈ (S n).val.1) : q' v = (S n).val.2 v := by
    let m := max n (occurs v).choose
    exact (hEq _ m (le_max_right _ _) v (occurs v).choose_spec).symm.trans
      (hEq n m (le_max_left _ _) v hv)
  refine ⟨q', ?_, fun v hv => hq' 0 v hv⟩
  intro i v hi
  let m := max (occurs v).choose (occurs (edge i v)).choose
  have hv : v ∈ (S m).val.1 := hDom (le_max_left _ _) (occurs v).choose_spec
  have hiv : edge i v ∈ (S m).val.1 := hDom (le_max_right _ _) (occurs (edge i v)).choose_spec
  rw [hq' m v hv, hq' m (edge i v) hiv]
  exact (S m).prop i v hv hiv hi

end LocalHirschHyperfinite.FiniteNeighborColoring
end

/- Source module MetabelianProof.PaletteLocality -/
section
noncomputable section

namespace LocalHirschHyperfinite.FiniteNeighborColoring

variable {X Y : Type*} {d p : ℕ}

/-- Four bit-compression rounds followed by greedy coloring on the compressed palette. -/
def fourRoundColor (edge : Fin d → X → X) (q : X → Fin p) : X → Fin (d+1) :=
  compress edge (bitCompress edge q)

def localRadius (d p : ℕ) : ℕ := compressedRadius d (bitPalette d p) + 1

theorem fourRoundColor_proper (edge : Fin d → X → X) (hs : Symmetric edge)
    {q : X → Fin p} (hq : Proper edge q) : Proper edge (fourRoundColor edge q) :=
  compress_proper edge hs (bitCompress_proper edge hq)

theorem fourRoundColor_local {edge : Fin d → X → X} {edge' : Fin d → Y → Y}
    {q : X → Fin p} {q' : Y → Fin p} {x : X} {y : Y}
    (h : AgreeOnBall edge edge' q q' x y (localRadius d p)) :
    fourRoundColor edge q x = fourRoundColor edge' q' y :=
  compress_local edge edge' _ _ x y (agree_bitCompress h)

theorem fourRoundColor_measurable_family {A : Type*} [MeasurableSpace A]
    (edge : Fin d → X → X) {q : A → X → Fin p}
    (hq : ∀ x, Measurable (fun a => q a x)) (x : X) :
    Measurable (fun a => fourRoundColor edge (q a) x) :=
  compress_measurable_family edge (bitCompress_measurable_family edge hq) x

end LocalHirschHyperfinite.FiniteNeighborColoring

namespace MetabelianHyperfinite

open LocalHirschHyperfinite.FiniteNeighborColoring

variable {G : Type*} [Group G] {p : ℕ}

/-- Fixed enumeration of the moves for a Cayley graph layer. -/
def layerEnum (U : Finset G) : Fin U.card ≃ U :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm

def layerEdge (U : Finset G) (i : Fin U.card) (x : G) : G := (layerEnum U i).val * x

theorem layerEdge_symmetric (U : Finset G) (hU : ∀ a ∈ U, a⁻¹ ∈ U) :
    Symmetric (layerEdge U) := by
  intro i x _
  let a := layerEnum U i
  let j := (layerEnum U).symm ⟨a.val⁻¹, hU _ a.prop⟩
  refine ⟨j, ?_⟩
  unfold layerEdge
  rw [Equiv.apply_symm_apply]
  exact inv_mul_cancel_left a.val x

/-- Normalize a chart layer with a rule commuting with right translation. -/
def layerNormalize (U : Finset G) (q : G → Fin p) : G → Fin (U.card+1) :=
  fourRoundColor (layerEdge U) q

theorem follow_layerEdge (U : Finset G) (w : List (Fin U.card)) :
    ∃ t, PaletteWord.IsWord U w.length t ∧ ∀ x, follow (layerEdge U) w x = t*x := by
  induction w with
  | nil => exact ⟨1, PaletteWord.word_one U 0, fun x => (one_mul x).symm⟩
  | cons i w ih =>
    obtain ⟨t, ht, hx⟩ := ih
    let a := layerEnum U i
    have ha : PaletteWord.IsWord U 1 a.val :=
      ⟨[a.val], by simp, by simp [a.prop], by simp⟩
    exact ⟨t*a.val, PaletteWord.word_mul ht ha,
      fun x => by rw [follow, hx, layerEdge, mul_assoc]⟩

theorem layerNormalize_agree (U : Finset G) (q q' : G → Fin p) (x y : G)
    (h : ∀ t ∈ PaletteWord.ball U (localRadius U.card p), q (t*x) = q' (t*y)) :
    layerNormalize U q x = layerNormalize U q' y := by
  apply fourRoundColor_local
  intro w hw
  obtain ⟨t, ht, hx⟩ := follow_layerEdge U w
  rw [hx, hx]
  exact h t ((PaletteWord.mem_ball _ _ _).mpr (PaletteWord.word_mono (fun _ h => h) hw ht))

theorem layerNormalize_right_mul (U : Finset G) (q : G → Fin p) (x g : G) :
    layerNormalize U (fun t => q (t*g)) x = layerNormalize U q (x*g) :=
  layerNormalize_agree U _ _ _ _ (fun t _ => congrArg q (mul_assoc t x g))

theorem layerNormalize_measurable_family {A : Type*} [MeasurableSpace A]
    (U : Finset G) {q : A → G → Fin p}
    (hq : ∀ x, Measurable (fun a => q a x)) (x : G) :
    Measurable (fun a => layerNormalize U (q a) x) :=
  fourRoundColor_measurable_family (layerEdge U) hq x

theorem layerProperOn_iff (U : Finset G) (D : Set G) (q : G → Fin p) :
    ProperOn (layerEdge U) D q ↔
      ∀ a ∈ U, a ≠ 1 → ∀ x ∈ D, a*x ∈ D → q x ≠ q (a*x) := by
  constructor
  · intro h a ha ha1 x hx hax
    let i := (layerEnum U).symm ⟨a,ha⟩
    have hi : layerEdge U i x = a*x := by simp [layerEdge, i]
    have hn : a*x ≠ x := fun e => ha1 (mul_right_cancel (e.trans (one_mul x).symm))
    exact hi ▸ h i x hx (hi.symm ▸ hax) (hi.symm ▸ hn)
  · intro h i x hx hix hi
    let a := layerEnum U i
    have ha : a.val ≠ 1 := by
      intro hh
      exact hi (show a.val*x = x by rw [hh, one_mul])
    exact h a.val a.prop ha x hx hix

/-- The output chart separates edges whose endpoints have all necessary input
coordinates in the proper part of the chart. -/
theorem layerNormalize_proper_on [Countable G] (U : Finset G)
    (hU : ∀ a ∈ U, a⁻¹ ∈ U) (hp : U.card+1 ≤ p)
    (D : Set G) (q : G → Fin p) (hq : ProperOn (layerEdge U) D q)
    {a x : G} (ha : a ∈ U) (ha1 : a ≠ 1)
    (hx : ∀ t ∈ PaletteWord.ball U (localRadius U.card p), t*x ∈ D)
    (hax : ∀ t ∈ PaletteWord.ball U (localRadius U.card p), t*(a*x) ∈ D) :
    layerNormalize U q x ≠ layerNormalize U q (a*x) := by
  have hs := layerEdge_symmetric U hU
  obtain ⟨q', hq', hEq⟩ := extend_properOn (layerEdge U) hs hp D q hq
  rw [layerNormalize_agree U q q' x x (fun t ht => (hEq _ (hx t ht)).symm),
      layerNormalize_agree U q q' (a*x) (a*x) (fun t ht => (hEq _ (hax t ht)).symm)]
  have hProper := fourRoundColor_proper (layerEdge U) hs hq'
  let i := (layerEnum U).symm ⟨a,ha⟩
  have hi : layerEdge U i x = a*x := by simp [layerEdge, i]
  have hn : a*x ≠ x := fun e => ha1 (mul_right_cancel (e.trans (one_mul x).symm))
  exact hi ▸ hProper i x (hi.symm ▸ hn)

end MetabelianHyperfinite
end
end

/- Source module MetabelianProof.PaletteRadius -/
section
namespace LocalHirschHyperfinite.FiniteNeighborColoring

private theorem n_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    omega

private theorem square_le_two_pow {n : ℕ} (hn : 4 ≤ n) : n*n ≤ 2^n := by
  refine Nat.le_induction (by decide) (fun k hk ih => ?_) n hn
  rw [pow_succ]
  have hmul : 3*k ≤ k*k := Nat.mul_le_mul_right k (by omega)
  calc
    (k+1)*(k+1) = k*k+(k+k+1) := by ring
    _ ≤ k*k+k*k := Nat.add_le_add_left (by omega) _
    _ = (k*k)*2 := by ring
    _ ≤ 2^k*2 := Nat.mul_le_mul_right 2 ih

private theorem step_of_exp_bound {m n : ℕ} (d : ℕ) (h : m ≤ 2^n) :
    bitPalette d m ≤ ((n+1)*2)^d := by
  simp only [bitPalette, binaryWidth]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_right 2
    (Nat.add_le_add_right (Nat.clog_le_of_le_pow h) 1)) _

private theorem twice_power_succ (n : ℕ) : (2^n + 1)*2 ≤ 2^(n+2) := by
  have hpos : 0 < 2^n := by positivity
  rw [pow_add]
  change (2^n+1)*2 ≤ 2^n*4
  omega

set_option maxHeartbeats 1500000 in
/-- The local rule reads fewer than R+1 layers of the chart for a suitable
radius R whenever the initial palettes have a uniform double-exponential bound. -/
theorem exists_radius_for_double_exp (d b : ℕ) (M : ℕ → ℕ)
    (hM : ∀ R, M R ≤ 2^(2^(b*(R+1)))) :
    ∃ R : ℕ, compressedRadius d (M R) ≤ R := by
  let B₀ := 2*b+2
  let B₁ := (d*B₀+1)*2
  let B₂ := (d*(B₁+1)+1)*2
  let a := 4*(d+B₂+2)
  let t := 2^a
  let R := 2^t
  have ht : 1 ≤ t := Nat.succ_le_of_lt (Nat.pow_pos (by decide : 0 < (2 : ℕ)))
  have hR : 1 ≤ R := Nat.succ_le_of_lt (Nat.pow_pos (by decide : 0 < (2 : ℕ)))
  let L := b*(R+1)
  have hL : L+2 ≤ B₀*R := by
    dsimp [L,B₀]
    calc
      b*(R+1)+2 ≤ b*(R+R)+2*R :=
        Nat.add_le_add (Nat.mul_le_mul_left b (by omega)) (by omega)
      _ = (2*b+2)*R := by ring
  have h₁ : bitPalette d (M R) ≤ 2^(d*(L+2)) := by
    calc
      _ ≤ ((2^L+1)*2)^d := step_of_exp_bound d (hM R)
      _ ≤ (2^(L+2))^d := Nat.pow_le_pow_left (twice_power_succ L) _
      _ = 2^(d*(L+2)) := by rw [← pow_mul, Nat.mul_comm (L+2) d]
  have h₁a : (d*(L+2)+1)*2 ≤ 2^(B₁+t) := by
    calc
      _ ≤ (d*(B₀*R)+R)*2 :=
        Nat.mul_le_mul_right 2 (Nat.add_le_add (Nat.mul_le_mul_left d hL) hR)
      _ = B₁*R := by dsimp [B₁]; ring
      _ ≤ 2^B₁*2^t := Nat.mul_le_mul ((n_le_two_pow _).trans' (Nat.le_succ _)) le_rfl
      _ = _ := (pow_add _ _ _).symm
  have h₂ : bitPalette d (bitPalette d (M R)) ≤ 2^(d*(B₁+t)) := by
    calc
      _ ≤ ((d*(L+2)+1)*2)^d := step_of_exp_bound d h₁
      _ ≤ (2^(B₁+t))^d := Nat.pow_le_pow_left h₁a _
      _ = 2^(d*(B₁+t)) := by rw [← pow_mul, Nat.mul_comm (B₁+t) d]
  have h₂a : (d*(B₁+t)+1)*2 ≤ 2^(B₂+a) := by
    have hbt : B₁+t ≤ (B₁+1)*t := by
      have hh := Nat.mul_le_mul_left B₁ ht
      rw [Nat.mul_one] at hh
      rw [Nat.add_mul, one_mul]
      omega
    calc
      _ ≤ (d*((B₁+1)*t)+t)*2 :=
        Nat.mul_le_mul_right 2 (Nat.add_le_add (Nat.mul_le_mul_left d hbt) ht)
      _ = B₂*t := by dsimp [B₂]; ring
      _ ≤ 2^B₂*2^a := Nat.mul_le_mul ((n_le_two_pow _).trans' (Nat.le_succ _)) le_rfl
      _ = _ := (pow_add _ _ _).symm
  have h₃ : bitPalette d (bitPalette d (bitPalette d (M R))) ≤ 2^(d*(B₂+a)) := by
    calc
      _ ≤ ((d*(B₁+t)+1)*2)^d := step_of_exp_bound d h₂
      _ ≤ (2^(B₂+a))^d := Nat.pow_le_pow_left h₂a _
      _ = 2^(d*(B₂+a)) := by rw [← pow_mul, Nat.mul_comm (B₂+a) d]
  have ha : d*(B₂+a)+2 ≤ t := by
    have hd : d+d+1 ≤ a := by dsimp [a]; omega
    have hb : B₂ ≤ a := by dsimp [a]; omega
    have ha₂ : 2 ≤ a := by dsimp [a]; omega
    have ha₄ : 4 ≤ a := by dsimp [a]; omega
    calc
      d*(B₂+a)+2 ≤ d*(a+a)+a :=
        Nat.add_le_add (Nat.mul_le_mul_left d (Nat.add_le_add_right hb _)) ha₂
      _ = (d+d+1)*a := by ring
      _ ≤ a*a := Nat.mul_le_mul_right a hd
      _ ≤ t := square_le_two_pow ha₄
  refine ⟨R,?_⟩
  let n := d*(B₂+a)
  have hplus : 2^n+3 ≤ 2^(n+2) := by
    have hpos : 0 < 2^n := by positivity
    rw [pow_add]
    change 2^n+3 ≤ 2^n*4
    omega
  calc
    compressedRadius d (M R) ≤ 2^n+3 := Nat.add_le_add_right h₃ _
    _ ≤ 2^(n+2) := hplus
    _ ≤ R := Nat.pow_le_pow_right (by decide) ha

theorem bitPalette_mono {d e p q : ℕ} (hd : d ≤ e) (hp : p ≤ q) :
    bitPalette d p ≤ bitPalette e q := by
  unfold bitPalette binaryWidth
  exact (Nat.pow_le_pow_left
    (Nat.mul_le_mul_right 2 (Nat.add_le_add_right (Nat.clog_mono_right 2 hp) 1)) d).trans
    (Nat.pow_le_pow_right (by positivity) hd)

theorem localRadius_mono {d e p q : ℕ} (hd : d ≤ e) (hp : p ≤ q) :
    localRadius d p ≤ localRadius e q := by
  unfold localRadius compressedRadius
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (bitPalette_mono hd (bitPalette_mono hd (bitPalette_mono hd (bitPalette_mono hd hp)))) 3) 1

open MetabelianHyperfinite.PaletteScale (tripleExp)

private theorem bitPalette_tripleExp_bound {m L : ℕ} (d : ℕ) (hm : m ≤ tripleExp L) :
    bitPalette d m ≤ 2^(2^(d+L+2)) := by
  have hsum : 2^L + 2 ≤ (2 : ℕ)^(L+2) := by
    have hpos : 1 ≤ (2 : ℕ)^L := Nat.one_le_pow _ _ (by decide)
    rw [pow_add]
    omega
  have hmul : d*(2^L+2) ≤ (2 : ℕ)^(d+L+2) := by
    calc
      _ ≤ 2^d*2^(L+2) := Nat.mul_le_mul ((Nat.le_succ d).trans (n_le_two_pow d)) hsum
      _ = _ := by rw [← pow_add, Nat.add_assoc]
  calc
    bitPalette d m ≤ ((2^(2^L)+1)*2)^d := step_of_exp_bound d hm
    _ ≤ (2^(2^L+2))^d := Nat.pow_le_pow_left (twice_power_succ (2^L)) _
    _ = 2^(d*(2^L+2)) := by rw [← pow_mul, Nat.mul_comm (2^L+2) d]
    _ ≤ 2^(2^(d+L+2)) := Nat.pow_le_pow_right (by decide) hmul

/-- The four-round rule has a radius leaving any prescribed margin when the
input palette is bounded by a triple exponential. -/
theorem exists_radius_for_triple_exp (d b margin : ℕ) (M : ℕ → ℕ)
    (hM : ∀ R, M R ≤ tripleExp (b*(R+1))) :
    ∃ R, margin + localRadius d (M R) ≤ R := by
  obtain ⟨N, hN⟩ := exists_radius_for_double_exp d (b*(margin+2)+d+2)
    (fun n => bitPalette d (M (n+margin+1))) (by
      intro n
      let L := b*(n+margin+1+1)
      have hn : 1 ≤ n+1 := by omega
      have hbound : d+L+2 ≤ (b*(margin+2)+d+2)*(n+1) := by
        dsimp [L]
        have hnm : n+margin+1+1 ≤ (margin+2)*(n+1) := by
          rw [Nat.mul_add, mul_one]
          have hmul : n ≤ (margin+2)*n := by
            simpa only [one_mul] using Nat.mul_le_mul_right n (show 1 ≤ margin+2 by omega)
          omega
        calc
          _ = b*(n+margin+1+1)+(d+2) := by ring
          _ ≤ b*((margin+2)*(n+1))+(d+2)*(n+1) := Nat.add_le_add
            (Nat.mul_le_mul_left b hnm) (by
              simpa only [mul_one] using Nat.mul_le_mul_left (d+2) hn)
          _ = _ := by ring
      exact (bitPalette_tripleExp_bound d (hM (n+margin+1))).trans
        (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hbound)))
  refine ⟨N+margin+1, ?_⟩
  rw [localRadius]
  omega

end LocalHirschHyperfinite.FiniteNeighborColoring
end

/- Source module SolvableProof.Colors -/
section
set_option maxHeartbeats 1200000
noncomputable section

namespace SolvableHyperfinite.Charts
open scoped Classical

open MetabelianHyperfinite LocalHirschHyperfinite.FiniteNeighborColoring
open scoped Pointwise IsMulCommutative
universe u v
variable {G J : Type u} {X : Type v} [Group G] [Group J] {p q d : ℕ}

theorem greedy_ne (edge : Fin d → X → X) (hSym : Symmetric edge)
    {seed : X → ℕ} (i : Fin d) (x : X) (h : seed x ≠ seed (edge i x)) :
    greedyColor edge seed x ≠ greedyColor edge seed (edge i x) := by
  have low (x : X) (i : Fin d) (hle : seed (edge i x) < seed x) :
      greedyColor edge seed x ≠ greedyColor edge seed (edge i x) := by
    change greedyState edge seed (seed x+1) x ≠ greedyColor edge seed (edge i x)
    rw [greedyState,if_pos rfl, ← greedyState_stabilizes edge seed (edge i x) hle]
    exact freshColor_ne _ i
  rcases lt_or_gt_of_ne h with hl|hl
  · obtain ⟨j,hj⟩ := hSym i x (fun e => h (congrArg seed e.symm))
    have hh := low (edge i x) j (by rw [hj]; exact hl)
    rw [hj] at hh
    exact hh.symm
  · exact low x i hl

theorem bit_ne (edge : Fin d → X → X) {q : X → Fin p}
    (i : Fin d) (x : X) (h : q x ≠ q (edge i x)) :
    bitCompress edge q x ≠ bitCompress edge q (edge i x) := by
  intro he
  have hi := congrFun ((tupleCode d p).injective he) i
  have hk : bitPosition (q x) (q (edge i x)) =
      bitPosition (q (edge i x)) (q (edge i (edge i x))) := congrArg Prod.fst hi
  have hv : (q x).val.testBit (bitPosition (q x) (q (edge i x))).val =
      (q (edge i x)).val.testBit (bitPosition (q (edge i x)) (q (edge i (edge i x)))).val :=
    congrArg Prod.snd hi
  rw [← hk] at hv
  exact bitPosition_works h hv

theorem layer_ne (B : Finset J) (hb : ∀ b ∈ B, b⁻¹ ∈ B)
    {q : J → Fin p} {s v} (hs : s ∈ B) (h : q v ≠ q (s*v)) :
    layerNormalize B q v ≠ layerNormalize B q (s*v) := by
  let i := (layerEnum B).symm ⟨s,hs⟩
  have hi : layerEdge B i v = s*v := by simp [layerEdge,i]
  rw [← hi] at h ⊢
  unfold layerNormalize fourRoundColor compress
  apply greedy_ne _ (layerEdge_symmetric B hb) i v
  exact fun e => bit_ne _ i v (bit_ne _ i v (bit_ne _ i v (bit_ne _ i v h))) (Fin.ext e)

/-- Right-translation names and their central observation. -/
structure Name (J : Type u) (p : ℕ) where
  atSite : J → Fin p

namespace Name

instance : CoeFun (Name J p) (fun _ => J → Fin p) := ⟨atSite⟩

@[ext] theorem ext {z w : Name J p} (h : ∀ i, z i = w i) : z = w := by
  cases z; cases w
  exact congrArg Name.mk (funext h)

instance : MulAction J (Name J p) where
  smul g z := ⟨fun i => z (i*g)⟩
  one_smul z := ext (fun i => by change z (i*1) = z i; rw [mul_one])
  mul_smul g h z := ext (fun i => by change z (i*(g*h)) = z (i*g*h); rw [mul_assoc])

def see (z : Name J p) := z 1

@[simp] theorem move (z : Name J p) (g i : J) : (g • z) i = z (i*g) := rfl
@[simp] theorem shift (z : Name J p) (g : J) : see (g • z) = z g := by simp [see]

theorem reads (v : J) : Reads J (see (J := J) (p := p)) (fun z => z v) := by
  simpa only [shift] using (reads_id J (see (J := J) (p := p))).move v

end Name

end SolvableHyperfinite.Charts
end
end

/- Source module SolvableProof.Names -/
section
set_option maxHeartbeats 1200000
noncomputable section

namespace SolvableHyperfinite.Charts
open scoped Classical

open MetabelianHyperfinite LocalHirschHyperfinite.FiniteNeighborColoring
open scoped Pointwise IsMulCommutative
universe u v
variable {G J : Type u} {X : Type v} [Group G] [Group J] {p q d : ℕ}

/-- A valid name gives the same letter on a coset and distinguishes
distinct cosets joined by any of the specified left multiplications. -/
structure Valid (K : Subgroup J) (T : Finset J) (z : Name J p) : Prop where
  coset : ∀ ⦃v w : J⦄, v⁻¹*w ∈ K → z v = z w
  detect : ∀ ⦃s : J⦄, s ∈ T → ∀ v : J, z v = z (s*v) → v⁻¹*(s*v) ∈ K

theorem Valid.fixes {K : Subgroup J} {T : Finset J} {z : Name J p}
    (h : Valid K T z) {v : J} (hv : v ∈ K) : v • z = z := by
  apply Name.ext
  intro i
  exact (h.coset (v := i) (w := i*v) (by simpa using hv)).symm

def cosetEdge (K : Subgroup J) (T : Finset J) (i : Fin T.card) (x : J ⧸ K) :=
  (layerEnum T i).val • x

theorem coset_symm (K : Subgroup J) {T : Finset J} (hi : ∀ s ∈ T, s⁻¹ ∈ T) :
    Symmetric (cosetEdge K T) := by
  intro i x _
  let g := layerEnum T i
  let j := (layerEnum T).symm ⟨g.val⁻¹,hi _ g.property⟩
  refine ⟨j,?_⟩
  simp only [cosetEdge,j,Equiv.apply_symm_apply,g,inv_smul_smul]

theorem extend [Countable J] (K : Subgroup J) {T : Finset J} (hi : ∀ s ∈ T, s⁻¹ ∈ T)
    (hp : T.card+1 ≤ p)
    (C : Finset J) (z : Name J p)
    (hc : ∀ v ∈ C, ∀ w ∈ C, v⁻¹*w ∈ K → z v = z w)
    (hd : ∀ s ∈ T, ∀ v ∈ C, ∀ w ∈ C,
      (s*v)⁻¹*w ∈ K → z v = z w → v⁻¹*(s*v) ∈ K) :
    ∃ z' : Name J p, Valid K T z' ∧ ∀ v ∈ C, z' v = z v := by
  let D : Set (J ⧸ K) := {x | ∃ g ∈ C, (g : J ⧸ K) = x}
  let rep := fun x : J ⧸ K => if h : x ∈ D then (h : ∃ g ∈ C, (g : J ⧸ K) = x).choose else 1
  let f := fun x => z (rep x)
  have hg (v : J) (hv : v ∈ C) : f (v : J ⧸ K) = z v := by
    have h : (v : J ⧸ K) ∈ D := ⟨v,hv,rfl⟩
    have he := (show ∃ g ∈ C, (g : J ⧸ K) = v from h).choose_spec
    unfold f rep
    rw [dif_pos h]
    exact hc _ he.1 _ hv (QuotientGroup.eq.mp he.2)
  have hf : ProperOn (cosetEdge K T) D f := by
    intro i x hx hy hn e
    obtain ⟨v,hv,rfl⟩ := hx
    obtain ⟨w,hw,hq⟩ := hy
    let s := layerEnum T i
    have hsw : (s.val*v : J ⧸ K) = w := hq.symm
    rw [← hq,hg v hv,hg w hw] at e
    have h := hd _ s.property v hv w hw (QuotientGroup.eq.mp hsw) e
    exact hn (QuotientGroup.eq.mpr h).symm
  letI : Countable (J ⧸ K) := Function.Surjective.countable
    (f := fun v : J => (v : J ⧸ K)) QuotientGroup.mk_surjective
  obtain ⟨f',hf',he⟩ := extend_properOn _ (coset_symm K hi) hp D f hf
  let z' : Name J p := ⟨fun g => f' (g : J ⧸ K)⟩
  refine ⟨z',⟨?_,?_⟩,fun v h => (he _ ⟨v,h,rfl⟩).trans (hg _ h)⟩
  · intro v w h
    exact congrArg f' (QuotientGroup.eq.mpr h)
  · intro s hs v hv
    by_contra hn
    let i := (layerEnum T).symm ⟨s,hs⟩
    have hm : cosetEdge K T i (v : J ⧸ K) = (↑(s*v) : J ⧸ K) := by
      unfold cosetEdge i
      rw [Equiv.apply_symm_apply]
      rfl
    apply hf' i (v : J ⧸ K)
    · rw [hm]
      exact fun eq => hn (QuotientGroup.eq.mp eq.symm)
    · rw [hm]
      exact hv

/-- It suffices to check equality in the patch with one extra layer
of neighbors. -/
theorem extend_one [Countable J] (K : Subgroup J) {T : Finset J}
    (hi : ∀ s ∈ T, s⁻¹ ∈ T) (hp : T.card+1 ≤ p)
    (C A : Finset J) (hCA : C ⊆ A) (hTA : T*C ⊆ A) (z : Name J p)
    (hc : ∀ v ∈ A, ∀ w ∈ A, v⁻¹*w ∈ K → z v = z w)
    (hd : ∀ s ∈ T, ∀ v ∈ C, z v = z (s*v) → v⁻¹*(s*v) ∈ K) :
    ∃ z' : Name J p, Valid K T z' ∧ ∀ v ∈ C, z' v = z v := by
  apply extend K hi hp C z (fun v hv w hw => hc v (hCA hv) w (hCA hw))
  intro s hs v hv w hw h e
  exact hd s hs v hv (e.trans (hc _ (hTA (Finset.mul_mem_mul hs hv)) _ (hCA hw) h).symm)

end SolvableHyperfinite.Charts
end
end

/- Source module SolvableProof.Bands -/
section
set_option maxHeartbeats 1200000
noncomputable section

namespace SolvableHyperfinite.Charts
open scoped Classical

open MetabelianHyperfinite LocalHirschHyperfinite.FiniteNeighborColoring
open scoped Pointwise IsMulCommutative
universe u v
variable {G J : Type u} {X : Type v} [Group G] [Group J] {p q d : ℕ}

open PaletteWord
variable {Γ : Type u} [Group Γ] {I : Type}
  {A : Subgroup G} {L : ProperIntegerLength G}
  {ρ : G →* J} {φ : Γ →* G} {r n m : ℕ}

def band (A : Subgroup G) (L : ProperIntegerLength G) (r : ℕ) : Subgroup G where
  carrier := {g | ∃ n, IsWord (generators A L r) n g}
  one_mem' := ⟨0,word_one _ _⟩
  inv_mem' := fun ⟨n,h⟩ => ⟨n,word_inv (fun _ h => generators_inv A L r h) h⟩
  mul_mem' := fun ⟨n,h⟩ ⟨m,k⟩ => ⟨n+m,word_mul h k⟩

theorem band_le : band A L r ≤ A := by
  rintro g ⟨n,h⟩
  exact word_mem_subgroup A (fun x hx => ((mem_generators _ _ _ x).mp hx).1) h

theorem band_mono (h : n ≤ m) : band A L n ≤ band A L m := by
  rintro g ⟨k,hg⟩
  exact ⟨k,word_mono (generators_mono A L h) le_rfl hg⟩

theorem band_mem {g : G} (hg : g ∈ A) (h : L.len g ≤ r) : g ∈ band A L r :=
  ⟨1,[g],le_rfl,by simpa using (mem_generators A L r g).mpr ⟨hg,h⟩,by simp⟩

theorem band_fg (A : Subgroup G) (L : ProperIntegerLength G) (r : ℕ) : (band A L r).FG := by
  refine ⟨generators A L r,le_antisymm ((Subgroup.closure_le _).mpr ?_) ?_⟩
  · intro g hg
    obtain ⟨h,k⟩ := (mem_generators A L r g).mp hg
    exact band_mem h k
  · rintro g ⟨n,h⟩
    exact word_mem_subgroup _ (fun _ he => Subgroup.subset_closure he) h

theorem band_conj [A.Normal] {g s : G} (hg : g ∈ band A L n)
    (h : n + 2 * L.len s ≤ m) : s*g*s⁻¹ ∈ band A L m := by
  obtain ⟨k,hg⟩ := hg
  exact ⟨k,word_conj L s h hg⟩

def Span (A : Subgroup G) (L : ProperIntegerLength G) (n : ℕ) (g : G) :=
  ∃ a ∈ band A L n, ∃ f : G, L.len f ≤ n ∧ a*f = g

variable {g h : G}

theorem Span.short (h : L.len g ≤ n) : Span A L n g :=
  ⟨1,(band _ _ _).one_mem,g,h,one_mul _⟩

theorem Span.horiz (h : g ∈ band A L n) : Span A L n g :=
  ⟨g,h,1,by rw [L.len_one]; exact Nat.zero_le _,mul_one _⟩

theorem Span.mono (hg : Span A L n g) (h : n ≤ m) : Span A L m g := by
  obtain ⟨a,ha,f,hf,rfl⟩ := hg
  exact ⟨a,band_mono h ha,f,hf.trans h,rfl⟩

theorem Span.mul [A.Normal] (hg : Span A L n g) (hh : Span A L m h) :
    Span A L (m+2*n) (g*h) := by
  obtain ⟨a,ha,f,hf,rfl⟩ := hg
  obtain ⟨b,hb,e,he,rfl⟩ := hh
  refine ⟨a*(f*b*f⁻¹),(band _ _ _).mul_mem (band_mono (by omega) ha)
    (band_conj hb (by omega)), f*e, (L.len_mul _ _).trans (by omega),?_⟩
  simp [mul_assoc]

def scale (φ : Γ →* G) (A : Subgroup G) [A.Normal] (L : ProperIntegerLength G) :
    Scale Γ where
  ok S := ∃ n, ∀ g ∈ S, Span A L n (φ g)
  finite S h := ⟨h.toFinset.sup (L.len ∘ φ),fun _ hg =>
    Span.short (Finset.le_sup (f := L.len ∘ φ) (h.mem_toFinset.mpr hg))⟩
  sub _ _ h := fun ⟨n,k⟩ => ⟨n,fun _ hg => k _ (h hg)⟩
  union _ _ h k := by
    obtain ⟨n,h⟩ := h
    obtain ⟨m,k⟩ := k
    exact ⟨n+m,fun g hg => hg.elim (fun e => (h g e).mono (by omega))
      (fun e => (k g e).mono (by omega))⟩
  mul _ _ h k := by
    obtain ⟨n,h⟩ := h
    obtain ⟨m,k⟩ := k
    refine ⟨m+2*n,?_⟩
    rintro _ ⟨x,hx,y,hy,rfl⟩
    rw [map_mul]
    exact (h x hx).mul (k y hy)

theorem Span.finite_image {S : Set Γ} (hc : (scale φ ρ.ker L).ok S) :
    ((ρ.comp φ) '' S).Finite := by
  obtain ⟨n,h⟩ := hc
  apply ((L.finite_ball n).image ρ).subset
  rintro _ ⟨g,hg,rfl⟩
  obtain ⟨a,ha,f,hf,he⟩ := h g hg
  have hh : ρ a = 1 := band_le ha
  exact ⟨f,hf,by simp [MonoidHom.comp_apply,← he,hh]⟩

end SolvableHyperfinite.Charts
end
end

/- Source module SolvableProof.Sections -/
section
set_option maxHeartbeats 1200000
noncomputable section

namespace SolvableHyperfinite.Charts
open scoped Classical

open MetabelianHyperfinite LocalHirschHyperfinite.FiniteNeighborColoring
open scoped Pointwise IsMulCommutative
universe u v
variable {G J : Type u} {X : Type v} [Group G] [Group J] {p q d : ℕ}

open PaletteWord
variable {Γ : Type u} [Group Γ] {I : Type}
  {A : Subgroup G} {L : ProperIntegerLength G}
  {ρ : G →* J} {φ : Γ →* G} {r n m : ℕ}

/-- A shortest section of a quotient map. -/
structure Section (ρ : G →* J) (L : ProperIntegerLength G) where
  pick : J → G
  projects : ∀ w, ρ (pick w) = w
  short : ∀ g, L.len (pick (ρ g)) ≤ L.len g

namespace Section

instance : CoeFun (Section ρ L) (fun _ => J → G) := ⟨pick⟩

theorem exists_of (hρ : Function.Surjective ρ) (L : ProperIntegerLength G) :
    Nonempty (Section ρ L) := by
  have h (w : J) : ∃ n, ∃ g, ρ g = w ∧ L.len g = n := by
    obtain ⟨g,rfl⟩ := hρ w
    exact ⟨_,g,rfl,rfl⟩
  choose f hf using fun w => Nat.find_spec (h w)
  refine ⟨f,fun w => (hf w).1,fun g => ?_⟩
  rw [(hf _).2]
  exact Nat.find_min' (h (ρ g)) ⟨_,rfl,rfl⟩

variable (σ : Section ρ L) {B C : Finset J} {w v : J}

theorem mul (v w : J) : L.len (σ (v*w)) ≤ L.len (σ v) + L.len (σ w) := by
  have h := σ.short (σ v * σ w)
  rw [map_mul,σ.projects,σ.projects] at h
  exact h.trans (L.len_mul _ _)

def top (C : Finset J) := C.sup (fun w => L.len (σ w))

theorem le_top (hw : w ∈ C) : L.len (σ w) ≤ σ.top C :=
  Finset.le_sup (f := fun a => L.len (σ a)) hw

theorem word (hw : IsWord B r w) : L.len (σ w) ≤ σ.top B * r := by
  obtain ⟨t,ht,hB,rfl⟩ := hw
  apply le_trans _ (Nat.mul_le_mul_left _ ht)
  clear ht
  induction t with
  | nil =>
    have h := σ.short 1
    simpa [L.len_one] using h
  | cons a t ih =>
    have h := σ.le_top (hB a List.mem_cons_self)
    have h' := ih (fun b hb => hB b (List.mem_cons_of_mem a hb))
    rw [List.length_cons,List.prod_cons,mul_add,mul_one,add_comm]
    exact (σ.mul _ _).trans (Nat.add_le_add h h')

theorem step {g : G} (h : Span ρ.ker L n g) (hk : v * ρ g = w)
    (hv : L.len (σ v) ≤ m) (hw : L.len (σ w) ≤ m) (hr : n + 2*m ≤ r) :
    σ v * g * (σ w)⁻¹ ∈ band ρ.ker L r := by
  obtain ⟨a,ha,f,hf,rfl⟩ := h
  have hh : ρ a = 1 := band_le ha
  rw [map_mul,hh,one_mul] at hk
  have h₁ : σ v * a * (σ v)⁻¹ ∈ band ρ.ker L r := band_conj ha (by omega)
  have h₂ : σ v * f * (σ w)⁻¹ ∈ band ρ.ker L r := by
    apply band_mem
    · simp [MonoidHom.mem_ker,σ.projects,hk]
    · have b := L.len_mul (σ v) f
      have c := L.len_mul (σ v*f) (σ w)⁻¹
      rw [L.len_inv] at c
      omega
  simpa only [mul_assoc,inv_mul_cancel_left] using (band _ _ _).mul_mem h₁ h₂

def middle (B : Finset J) := B.image σ ∪ (B.image σ)⁻¹

theorem mid {s : J} (hs : s ∈ B) : σ s ∈ σ.middle B :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs)

theorem midsymm (B : Finset J) (a : G) (ha : a ∈ σ.middle B) : a⁻¹ ∈ σ.middle B := by
  rcases Finset.mem_union.mp ha with h|h
  · exact Finset.mem_union_right _ (Finset.inv_mem_inv h)
  · exact Finset.mem_union_left _ (Finset.mem_inv'.mp h)

end Section

end SolvableHyperfinite.Charts
end
end

/- Source module SolvableProof.Layout -/
section
set_option maxHeartbeats 1200000
noncomputable section

namespace SolvableHyperfinite.Charts
open scoped Classical

open MetabelianHyperfinite LocalHirschHyperfinite.FiniteNeighborColoring
open scoped Pointwise IsMulCommutative
universe u v
variable {G J : Type u} {X : Type v} [Group G] [Group J] {p q d : ℕ}

open PaletteWord
variable {Γ : Type u} [Group Γ] {I : Type}
  {A : Subgroup G} {L : ProperIntegerLength G}
  {ρ : G →* J} {φ : Γ →* G} {r n m : ℕ}

open PaletteScale Packing
variable [Countable G] [IsMulCommutative ρ.ker] {B C : Finset J}

/-- Parameters fixed before the next finite test. The palette covers
every finite budget with the same number of colors. -/
structure Layout (ρ : G →* J) [IsMulCommutative ρ.ker] (L : ProperIntegerLength G)
    (B C : Finset J) (n : ℕ) where
  σ : Section ρ L
  p : ℕ
  r : ℕ
  m : ℕ
  room : n + 2*m + σ.top B ≤ r
  base : σ.top B ≤ m
  sites : ∀ w ∈ ball B (localRadius B.card p) * C, L.len (σ w) ≤ m
  fits : ∀ b, HasColor.{u,u,0} ρ.ker L (σ.middle B) r b p

theorem layout (hρ : Function.Surjective ρ) (L : ProperIntegerLength G)
    (B C : Finset J) (n : ℕ) : Nonempty (Layout ρ L B C n) := by
  obtain ⟨σ⟩ := Section.exists_of hρ L
  let S := σ.middle B
  let step := 1+2*S.sup L.len
  obtain ⟨K,_,hK⟩ := generators_card ρ.ker L
  let k := n + 2 * (σ.top B + σ.top C) + σ.top B
  let f (R : ℕ) := k * (R+1)
  let M (R : ℕ) := palette K step S.card (f R)
  let a := slope K step S.card
  have hM (R : ℕ) : M R ≤ tripleExp ((a*(k+1))*(R+1)) := by
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    rw [mul_assoc]
    change a * (k*(R+1)+1) ≤ a * _
    apply Nat.mul_le_mul_left
    rw [add_mul k 1,one_mul]
    omega
  obtain ⟨R,hR⟩ := exists_radius_for_triple_exp B.card (a*(k+1)) 0 M hM
  rw [zero_add] at hR
  let m := σ.top B * R + σ.top B + σ.top C
  refine ⟨σ,M R,f R,m,?_,?_,?_,?_⟩
  · unfold m f k
    simp only [mul_add,add_mul,mul_one,mul_assoc]
    omega
  · unfold m
    omega
  · intro w hw
    obtain ⟨b,hb,c,hc,rfl⟩ := Finset.mem_mul.mp hw
    have h := σ.word (word_mono (fun _ he => he) hR ((mem_ball _ _ _).mp hb))
    exact (σ.mul _ _).trans (Nat.add_le_add (h.trans (Nat.le_add_right _ _)) (σ.le_top hc))
  · intro b
    apply hasColor_bounded _ _ _ (σ.midsymm B) K step _ _ hK
    · unfold step
      omega
    · intro s hs
      have h := Nat.mul_le_mul_left 2 (Finset.le_sup (f := L.len) hs)
      change 2 * L.len s ≤ 1 + 2 * S.sup L.len
      exact h.trans (Nat.le_add_left _ _)

namespace Layout

variable (W : Layout ρ L B C n)

def U := ball B (localRadius B.card W.p) * C

def D := band ρ.ker L W.r

theorem mem_U {w : J} (hw : w ∈ C) : w ∈ W.U :=
  Finset.mem_mul.mpr ⟨1,(mem_ball _ _ _).mpr (word_one _ _),w,hw,one_mul _⟩

theorem step {g : G} {v w : J} (h : Span ρ.ker L n g) (hv : v ∈ W.U)
    (hw : w ∈ W.U) (hk : v * ρ g = w) : W.σ v * g * (W.σ w)⁻¹ ∈ W.D :=
  W.σ.step h hk (W.sites v hv) (W.sites w hw) ((Nat.le_add_right _ _).trans W.room)

theorem defect {s w : J} (hs : s ∈ B) (hw : w ∈ W.U) (ht : s*w ∈ W.U) :
    W.σ (s*w) * (W.σ w)⁻¹ * (W.σ s)⁻¹ ∈ W.D := by
  apply band_mem
  · simp [MonoidHom.mem_ker,W.σ.projects,mul_assoc]
  have a := W.sites _ hw
  have b := W.sites _ ht
  have c := W.σ.le_top hs
  have d := L.len_mul (W.σ (s*w)) (W.σ w)⁻¹
  have e := L.len_mul (W.σ (s*w) * (W.σ w)⁻¹) (W.σ s)⁻¹
  rw [L.len_inv] at d e
  have f := W.room
  omega

end Layout

end SolvableHyperfinite.Charts
end
end

/- Source module SolvableProof.Detection -/
section
set_option maxHeartbeats 1300000
noncomputable section

namespace SolvableHyperfinite.Charts
open scoped Classical

open MetabelianHyperfinite LocalHirschHyperfinite.FiniteNeighborColoring
open scoped Pointwise IsMulCommutative
universe u v
variable {G J : Type u} {X : Type v} [Group G] [Group J] {p q d : ℕ}

open PaletteWord
variable {Γ : Type u} [Group Γ] {I : Type}
  {A : Subgroup G} {L : ProperIntegerLength G}
  {ρ : G →* J} {φ : Γ →* G} {r n m : ℕ}

open PaletteBox Packing
variable [Countable G] [IsMulCommutative ρ.ker] {B C : Finset J}

def symmList (V : Finset G) := insert 1 (V ∪ V⁻¹)

theorem in_symmList {V : Finset G} {g : G} (h : g ∈ V) : g ∈ symmList V :=
  Finset.mem_insert_of_mem (Finset.mem_union_left _ h)

theorem inv_symmList (V : Finset G) (s : G) (hs : s ∈ symmList V) : s⁻¹ ∈ symmList V := by
  rcases Finset.mem_insert.mp hs with rfl|h
  · simp [symmList]
  apply Finset.mem_insert_of_mem
  rcases Finset.mem_union.mp h with h|h
  · exact Finset.mem_union_right _ (Finset.inv_mem_inv h)
  · exact Finset.mem_union_left _ (Finset.mem_inv'.mp h)

namespace Layout

variable (W : Layout ρ L B C n) {V : Finset G}

def liftSites := W.U.image W.σ

theorem band_budget (V : Finset G) :
    ∃ b, ∀ a ∈ V, a ∈ W.D → a ∈ ambient ρ.ker L W.r b := by
  have aux (a : V) : ∃ b, a.val ∈ W.D → a.val ∈ ambient ρ.ker L W.r b := by
    by_cases h : a.val ∈ W.D
    · obtain ⟨k,hw⟩ := h
      exact ⟨k,fun _ => word_into_ambient _ _ hw⟩
    · exact ⟨0,fun e => (h e).elim⟩
  obtain ⟨b,h⟩ := Sys.Home.finite_bound (p := fun a : V => fun k =>
    a.val ∈ W.D → a.val ∈ ambient ρ.ker L W.r k) aux
    (fun _ _ _ h le e => ambient_mono _ _ le (h e))
  exact ⟨b,fun a ha => h ⟨a,ha⟩⟩

theorem close_moves (hV : ∀ a ∈ V, a ∈ W.D) :
    ∃ b, ∀ s ∈ B, ∀ w ∈ W.U, s*w ∈ W.U → ∀ a ∈ V, ∀ c ∈ V,
      c * W.σ (s*w) * (a*W.σ w)⁻¹ ∈ moves ρ.ker L (W.σ.middle B) W.r b := by
  let Z := W.liftSites * W.liftSites⁻¹ * (B.image W.σ)⁻¹
  obtain ⟨b,h⟩ := W.band_budget (V⁻¹ ∪ V*Z)
  refine ⟨b,?_⟩
  intro s hs w hw ht a ha c hc
  let d := W.σ (s*w) * (W.σ w)⁻¹ * (W.σ s)⁻¹
  have hd : d ∈ Z := Finset.mul_mem_mul (Finset.mul_mem_mul
      (Finset.mem_image_of_mem _ ht) (Finset.inv_mem_inv (Finset.mem_image_of_mem _ hw)))
    (Finset.inv_mem_inv (Finset.mem_image_of_mem _ hs))
  have he := h _ (Finset.mem_union_left _ (Finset.inv_mem_inv ha)) (W.D.inv_mem (hV a ha))
  have hf := h _ (Finset.mem_union_right _ (Finset.mul_mem_mul hc hd))
    (W.D.mul_mem (hV c hc) (W.defect hs hw ht))
  refine (moves_mem _ _ _).mpr ⟨_,_,_,he,hf,W.σ.mid hs,?_⟩
  simp [d,mul_assoc]

/-- The test set for the next rule is fixed before choosing its alphabet. -/
def Detect (V T : Finset G) (χ : Name G q → Fin W.p) :=
  ∀ K : Subgroup G, ∀ z, Valid K T z → ∀ s ∈ B, ∀ w ∈ W.U,
    s*w ∈ W.U → ∀ a ∈ V, ∀ c ∈ V,
    χ ((a*W.σ w) • z) = χ ((c*W.σ (s*w)) • z) → w⁻¹*(s*w) ∈ K.map ρ

theorem detection (hV : ∀ a ∈ V, a ∈ W.D) :
    ∃ T : Finset G, (∀ s ∈ T, s⁻¹ ∈ T) ∧ 1 ∈ T ∧
      ∀ q, ∃ χ : Name G q → Fin W.p, Reads G Name.see χ ∧ W.Detect V T χ := by
  obtain ⟨b,h⟩ := W.close_moves hV
  obtain ⟨E,hE,hχ⟩ := W.fits b
  let Z := moves ρ.ker L (W.σ.middle B) W.r b * E⁻¹
  refine ⟨symmList Z,inv_symmList Z,by simp [symmList],?_⟩
  intro q
  obtain ⟨χ,hr,hc⟩ := hχ (Name G q) (Fin q) Name.see {1}
  refine ⟨χ,hr,?_⟩
  intro K z hz s hs w hw ht a ha c hc' he
  let g := a*W.σ w
  let f := c*W.σ (s*w)
  have hm := h s hs w hw ht a ha c hc'
  have hu : (f*g⁻¹) • g • z = f • z := by simp [mul_smul]
  obtain ⟨e,he',hread⟩ := hc (g • z) _ hm (hu.symm ▸ he : χ (g • z) = χ ((f*g⁻¹) • g • z))
  have hv : z (e*g) = z f := by
    have rr := hread 1 (by simp)
    change Name.see (1 • (f*g⁻¹) • g • z) = _ at rr
    rw [hu,one_smul,one_smul,←mul_smul,Name.shift,Name.shift] at rr
    exact rr.symm
  have hin : f*g⁻¹*e⁻¹ ∈ symmList Z :=
    in_symmList (Finset.mul_mem_mul hm (Finset.inv_mem_inv he'))
  have hk : (e*g)⁻¹*f ∈ K := by
    have hx := hz.detect hin (e*g) (by simpa [mul_assoc] using hv)
    simpa [mul_assoc] using hx
  have h₁ : ρ a = 1 := band_le (hV a ha)
  have h₂ : ρ c = 1 := band_le (hV c hc')
  have h₃ : ρ e = 1 := hE e he'
  exact ⟨_,hk,by simp [f,g,W.σ.projects,h₁,h₂,h₃]⟩

end Layout

end SolvableHyperfinite.Charts
end
end

/- Source module SolvableProof.Boards -/
section
set_option maxHeartbeats 1200000
noncomputable section

namespace SolvableHyperfinite.Charts
open scoped Classical

open MetabelianHyperfinite LocalHirschHyperfinite.FiniteNeighborColoring
open scoped Pointwise IsMulCommutative
universe u v
variable {G J : Type u} {X : Type v} [Group G] [Group J] {p q d : ℕ}

open PaletteWord
variable {Γ : Type u} [Group Γ] {I : Type}
  {A : Subgroup G} {L : ProperIntegerLength G}
  {ρ : G →* J} {φ : Γ →* G} {r n m : ℕ}

/-- One member of a finite family of clopen charts. -/
structure Piece (J : Type u) [Group J] (q : ℕ) where
  useAt : Name J q → Prop
  rep : Name J q → J
  sr : Reads J Name.see useAt
  rr : Reads J Name.see rep

variable {P R : I → Finset J} {T : Finset J} {c : I → ℕ} {M : Set (Subgroup J)}

def Piece.On (a : Piece J q) (V : Finset J) (z : Name J q) (k : J) :=
  a.useAt z → a.useAt (k • z) → k ∈ V → z (a.rep z) = z (a.rep (k • z) * k)

structure Board (c : I → ℕ) (P R : I → Finset J) (M : Set (Subgroup J))
    (T : Finset J) (q : ℕ) where
  a : ∀ i, Fin (c i) → Piece J q
  cover : ∀ z, ∃ i j, (a i j).useAt z
  mem : ∀ i j z, (a i j).useAt z → (a i j).rep z ∈ R i
  ok : ∀ i j K, K ∈ M → ∀ z, Valid K T z → ∀ k, (a i j).On (P i) z k

structure Chart (c : I → ℕ) (P R : I → Finset J) (M : Set (Subgroup J)) where
  T : Finset J
  one : 1 ∈ T
  symm : ∀ s ∈ T, s⁻¹ ∈ T
  board : ∀ q, T.card+1 ≤ q → Board c P R M T q

/-- A finite common window for all families and representatives. -/
structure Focus (c : I → ℕ) (P R : I → Finset J) (M : Set (Subgroup J)) where
  B : Finset J
  one : 1 ∈ B
  symm : ∀ s ∈ B, s⁻¹ ∈ B
  ratios : ∀ i, ∀ v ∈ R i, ∀ w ∈ R i, ∀ k ∈ P i, w*k*v⁻¹ ∈ B
  a : Board c P R M B (B.card+1)
  U : Finset J
  H : Finset J
  C : Finset J
  mem : ∀ i, R i ⊆ U
  query : ∀ i j (z y : Name J (B.card+1)), (∀ v ∈ U, z v = y v) →
    (a.a i j).useAt z = (a.a i j).useAt y ∧ (a.a i j).rep z = (a.a i j).rep y
  sub : U ⊆ H
  moves : ∀ i, ∀ v ∈ U, ∀ k ∈ P i, v*k ∈ H
  sub' : H ⊆ C
  near : B*H ⊆ C

theorem focus [Countable J] [Finite I] (Z : Chart c P R M) : Nonempty (Focus c P R M) := by
  letI := Fintype.ofFinite I
  let L := Finset.univ.biUnion R
  let V := Finset.univ.biUnion P
  have hL (i) : R i ⊆ L := fun _ h => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩
  have hV (i) : P i ⊆ V := fun _ h => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩
  let W := Z.T ∪ L*V*L⁻¹
  let B := symmList W
  have hB : Z.T ⊆ B := fun _ h => in_symmList (Finset.mem_union_left _ h)
  let b := Z.board (B.card+1) (Nat.add_le_add_right (Finset.card_le_card hB) _)
  let a : Board c P R M B (B.card+1) :=
    ⟨b.a,b.cover,b.mem,fun i j K h z hz =>
      b.ok i j K h z ⟨hz.coset,fun _ hs => hz.detect (hB hs)⟩⟩
  let f (z : Name J (B.card+1)) (u : Σ i, Fin (c i)) :=
    ((a.a u.1 u.2).useAt z,(a.a u.1 u.2).rep z)
  obtain ⟨Y,hY⟩ := reads_pi (u := f) (fun u =>
    (a.a u.1 u.2).sr.pair (a.a u.1 u.2).rr)
  let U := L ∪ Y
  let H := U ∪ U*V
  refine ⟨B,by simp [B,symmList],inv_symmList W,?_,a,U,H,H ∪ B*H,?_,?_,
    Finset.subset_union_left,?_,Finset.subset_union_left,Finset.subset_union_right⟩
  · intro i v hv w hw k hk
    exact in_symmList (Finset.mem_union_right _ (Finset.mul_mem_mul
      (Finset.mul_mem_mul (hL i hw) (hV i hk)) (Finset.inv_mem_inv (hL i hv))))
  · exact fun i => (hL i).trans Finset.subset_union_left
  · intro i j z y h
    have e := hY z y (fun g hg => by simpa only [Name.shift] using h g (Finset.mem_union_right _ hg))
    exact Prod.mk.inj (congrFun e ⟨i,j⟩)
  · exact fun i _ h _ k => Finset.mem_union_right _ (Finset.mul_mem_mul h (hV i k))

end SolvableHyperfinite.Charts
end
end

/- Source module SolvableProof.Stations -/
section
set_option maxHeartbeats 1300000
noncomputable section

namespace SolvableHyperfinite.Charts
open scoped Classical

open MetabelianHyperfinite LocalHirschHyperfinite.FiniteNeighborColoring
open scoped Pointwise IsMulCommutative
universe u v
variable {G J : Type u} {X : Type v} [Group G] [Group J] {p q d : ℕ}

open PaletteWord
variable {Γ : Type u} [Group Γ] {I : Type}
  {A : Subgroup G} {L : ProperIntegerLength G}
  {ρ : G →* J} {φ : Γ →* G} {r n m : ℕ}

open PaletteBox Packing
variable [Countable G] [IsMulCommutative ρ.ker] {B C : Finset J}

namespace Layout

variable (W : Layout ρ L B C n)

def across (S : Finset G) := W.liftSites * S * W.liftSites⁻¹

theorem in_across {v w : J} {g : G} {S : Finset G}
    (hv : v ∈ W.U) (hw : w ∈ W.U) (hg : g ∈ S) :
    W.σ v * g * (W.σ w)⁻¹ ∈ W.across S :=
  Finset.mul_mem_mul (Finset.mul_mem_mul (Finset.mem_image_of_mem _ hv) hg)
    (Finset.inv_mem_inv (Finset.mem_image_of_mem _ hw))

def horiz (F : Finset G) :=
  (W.across (F ∪ (L.finite_ball n).toFinset)).filter (· ∈ W.D)

theorem in_horiz {v w : J} {g : G} {F : Finset G}
    (hv : v ∈ W.U) (hw : w ∈ W.U) (hk : v * ρ g = w)
    (hg : g ∈ F ∧ Span ρ.ker L n g ∨ L.len g ≤ n) :
    W.σ v * g * (W.σ w)⁻¹ ∈ W.horiz F := by
  apply Finset.mem_filter.mpr
  constructor
  · apply W.in_across hv hw
    rcases hg with h|h
    · exact Finset.mem_union_left _ h.1
    · exact Finset.mem_union_right _ ((L.finite_ball n).mem_toFinset.mpr h)
  · exact W.step (hg.elim (·.2) Span.short) hv hw hk

def scan (χ : Name G q → Fin W.p) (z : Name G q) := (χ z, Name.see z)

end Layout

structure Station (W : Layout ρ L B C n) (F S V Y T : Finset G) (q : ℕ) where
  χ : Name G q → Fin W.p
  reads : Reads G Name.see χ
  det : W.Detect V T χ
  rule : Grid.Rule (W.scan χ) (W.horiz F) (W.across S) V Y (Grid.size W.D)

variable {W : Layout ρ L B C n} {F S V Y T : Finset G}

theorem station (W : Layout ρ L B C n) (F S : Finset G) :
    ∃ V Y T : Finset G, (∀ a ∈ V, a ∈ W.D) ∧ 1 ∈ T ∧ (∀ s ∈ T, s⁻¹ ∈ T) ∧
      ∀ q, Nonempty (Station W F S V Y T q) := by
  obtain ⟨V,Y,hV,_,h⟩ := Grid.grid (D := W.D) (A := ρ.ker) band_le (band_fg _ _ _)
    (W.horiz F) (W.across S) (fun g hg => (Finset.mem_filter.mp hg).2)
  obtain ⟨T,hi,h1,hd⟩ := W.detection hV
  refine ⟨V,Y,T,hV,h1,hi,fun q => ?_⟩
  obtain ⟨χ,hr,ht⟩ := hd q
  obtain ⟨r⟩ := h (Name G q) (Fin W.p × Fin q) (W.scan χ)
  exact ⟨χ,hr,ht,r⟩

namespace Station

variable (A₀ : Station W F S V Y T q)

def use (z : Name G q) (w : J) (i : Fin (Grid.size W.D)) :=
  (A₀.rule.extra i).supp (W.σ w • z)

def clear (z : Name G q) :=
  ∀ w ∈ W.U, ∀ i, ¬ A₀.use z w i

def rep (z : Name G q) (w : J) := A₀.rule.rep (W.σ w • z) * W.σ w

def obs (z : Name G q) (w : J) := W.scan A₀.χ (A₀.rep z w • z)

def raw (z : Name G q) (w : J) := (A₀.obs z w).1

def reduced (z : Name G q) : Name J (B.card+1) :=
  ⟨layerNormalize B (A₀.raw z)⟩

theorem scans : Reads G Name.see (W.scan A₀.χ) := A₀.reads.pair (reads_id _ _)

theorem clear_r : Reads G Name.see A₀.clear := by
  let t := fun z (w : W.U) (i : Fin (Grid.size W.D)) => A₀.use z w.val i
  have h : Reads G Name.see t :=
    reads_pi (fun w => reads_pi (fun i => A₀.scans.trans
      ((A₀.rule.extra i).sr.move (W.σ w.val))))
  apply reads_lift h
  intro x y e
  have ee (w) (hw : w ∈ W.U) (i) : A₀.use x w i = A₀.use y w i :=
    congrFun (congrFun e ⟨w,hw⟩) i
  exact propext ⟨fun h w hw i => (ee w hw i).symm ▸ h w hw i,
    fun h w hw i => (ee w hw i) ▸ h w hw i⟩

theorem rep_r (w : J) : Reads G Name.see (fun z => A₀.rep z w) :=
  (A₀.scans.trans (A₀.rule.rr.move (W.σ w))).comp (· * W.σ w)

theorem raw_r (w : J) : Reads G Name.see (fun z => A₀.raw z w) := by
  let b (z : Name G q) : V := ⟨A₀.rule.rep (W.σ w • z), A₀.rule.mem _⟩
  have h : Reads G Name.see b := reads_lift (A₀.scans.trans (A₀.rule.rr.move (W.σ w)))
    (fun _ _ e => Subtype.ext e)
  exact reads_shift (g := fun a : V => a.val * W.σ w) h A₀.reads

theorem reduced_r (w : J) : Reads G Name.see (fun z => A₀.reduced z w) := by
  let E := ball B (localRadius B.card W.p)
  have h := reads_pi (u := fun z (a : E) => A₀.raw z (a.val*w)) (fun a => A₀.raw_r _)
  exact reads_lift h (fun x y e => layerNormalize_agree B (A₀.raw x) (A₀.raw y) w w
    (fun a ha => congrFun e ⟨a,ha⟩))

end Station

end SolvableHyperfinite.Charts
end
end

/- Source module SolvableProof.Compare -/
section
set_option maxHeartbeats 1400000
noncomputable section

namespace SolvableHyperfinite.Charts
open scoped Classical

open MetabelianHyperfinite LocalHirschHyperfinite.FiniteNeighborColoring
open scoped Pointwise IsMulCommutative
universe u v
variable {G J : Type u} {X : Type v} [Group G] [Group J] {p q d : ℕ}

open PaletteWord
variable {Γ : Type u} [Group Γ] {I : Type}
  {A : Subgroup G} {L : ProperIntegerLength G}
  {ρ : G →* J} {φ : Γ →* G} {r n m : ℕ}

open PaletteBox Packing
variable [Countable G] [IsMulCommutative ρ.ker] {B C : Finset J}

variable {W : Layout ρ L B C n} {F S V Y T : Finset G}

/-- Prescribed short lifts on a finite window. -/
def Returns (ρ : G →* J) (L : ProperIntegerLength G) (n : ℕ) (C : Finset J) (K : Subgroup G) :=
  ∀ v ∈ C, ∀ w ∈ C, v⁻¹*w ∈ K.map ρ → ∃ h ∈ K, ρ h = v⁻¹*w ∧ L.len h ≤ n

namespace Station

variable (a : Station W F S V Y T q) {x y : Name G q} {w v : J} {g : G} {K : Subgroup G}

theorem agree (hx : a.clear x) (hy : a.clear y)
    (hw : w ∈ W.U) (hv : v ∈ W.U) (hk : v*ρ g = w)
    (hg : g ∈ F ∧ Span ρ.ker L n g ∨ L.len g ≤ n) (he : g • x = y) :
    a.obs x w = a.obs y v := by
  have r : (W.σ v * g * (W.σ w)⁻¹) • W.σ w • x = W.σ v • y := by simp [mul_smul,he]
  have h := a.rule.agree (W.σ w • x) _ (W.in_horiz hv hw hk hg) (hx _ hw)
  rw [r] at h
  simpa only [obs,rep,mul_smul] using h (hy _ hv)

theorem same (hx : a.clear x) (hz : Valid K T x)
    (hr : Returns ρ L n C K) (hw : w ∈ C) (hv : v ∈ C) (hk : v⁻¹*w ∈ K.map ρ) :
    a.obs x w = a.obs x v ∧ a.reduced x w = a.reduced x v := by
  obtain ⟨g,hg,he,hl⟩ := hr v hv w hw hk
  constructor
  · exact a.agree hx hx (W.mem_U hw) (W.mem_U hv) (by simp [he]) (Or.inr hl) (hz.fixes hg)
  apply layerNormalize_agree
  intro t ht
  have h := a.agree hx hx (Finset.mul_mem_mul ht hw) (Finset.mul_mem_mul ht hv)
    (by simp [he,mul_assoc]) (Or.inr hl) (hz.fixes hg)
  exact congrArg Prod.fst h

theorem shifted (hx : a.clear x) (hy : a.clear (g • x))
    (hg : g ∈ F ∧ Span ρ.ker L n g) (hv : v ∈ C) (hk : v*ρ g ∈ C) :
    a.obs x (v*ρ g) = a.obs (g • x) v ∧ a.reduced x (v*ρ g) = a.reduced (g • x) v := by
  constructor
  · exact a.agree hx hy (W.mem_U hk) (W.mem_U hv) rfl (Or.inl hg) rfl
  apply layerNormalize_agree
  intro t ht
  have h := a.agree hx hy (Finset.mul_mem_mul ht hk) (Finset.mul_mem_mul ht hv)
    (mul_assoc _ _ _) (Or.inl hg) rfl
  exact congrArg Prod.fst h

theorem realizes [Countable J] (hi : ∀ s ∈ B, s⁻¹ ∈ B)
    (hx : a.clear x) (hz : Valid K T x) (hr : Returns ρ L n C K)
    {H : Finset J} (hH : H ⊆ C) (hB : B*H ⊆ C) :
    ∃ z, Valid (K.map ρ) B z ∧ ∀ v ∈ H, z v = a.reduced x v := by
  apply extend_one _ hi le_rfl H C hH hB
  · intro v hv w hw e
    exact (a.same hx hz hr hw hv e).2.symm
  intro s hs v hv he
  have hw := hH hv
  have ht := hB (Finset.mul_mem_mul hs hv)
  have h : a.raw x v = a.raw x (s*v) :=
    by_contra (fun hne => layer_ne B hi hs hne he)
  exact a.det K x hz s hs v (W.mem_U hw) (W.mem_U ht) _ (a.rule.mem _) _ (a.rule.mem _) h

theorem letter {x y : Name G q} {w v : J} (e : a.obs x w = a.obs y v) :
    x (a.rep x w) = y (a.rep y v) := by
  have h : Name.see (a.rep x w • x) = Name.see (a.rep y v • y) := congrArg Prod.snd e
  simpa using h

end Station

end SolvableHyperfinite.Charts
end
end

/- Source module SolvableProof.Old -/
section
set_option maxHeartbeats 1300000
noncomputable section

namespace SolvableHyperfinite.Charts
open scoped Classical

open MetabelianHyperfinite LocalHirschHyperfinite.FiniteNeighborColoring
open scoped Pointwise IsMulCommutative
universe u v
variable {G J : Type u} {X : Type v} [Group G] [Group J] {p q d : ℕ}

open PaletteWord
variable {Γ : Type u} [Group Γ] {I : Type}
  {A : Subgroup G} {L : ProperIntegerLength G}
  {ρ : G →* J} {φ : Γ →* G} {r n m : ℕ}

open PaletteBox Packing
variable [Countable G] [IsMulCommutative ρ.ker] {B C : Finset J}

variable {F S V Y T : Finset G}
variable {P R : I → Finset J} {c : I → ℕ} {M : Set (Subgroup J)}

namespace Focus

variable (Z : Focus c P R M) {W : Layout ρ L Z.B Z.C n}
  (a : Station W F S V Y T q) (i : I) (j : Fin (c i))

def site (x : Name G q) := (Z.a.a i j).rep (a.reduced x)

def opens (x : Name G q) := (Z.a.a i j).useAt (a.reduced x)

theorem local_data : Reads G Name.see (fun x => (Z.opens a i j x,Z.site a i j x)) := by
  have h := reads_pi (u := fun x (v : Z.U) => a.reduced x v.val) (fun v => a.reduced_r _)
  apply reads_lift h
  intro x y e
  obtain ⟨es,er⟩ := Z.query i j (a.reduced x) (a.reduced y)
    (fun v hv => congrFun e ⟨v,hv⟩)
  exact Prod.ext es er

def old : Piece G q where
  useAt x := a.clear x ∧ Z.opens a i j x
  rep x := a.rep x (Z.site a i j x)
  sr := a.clear_r.prop ((Z.local_data a i j).comp Prod.fst) And
  rr := by
    have h : Reads G Name.see (Z.site a i j) := (Z.local_data a i j).comp Prod.snd
    letI : Finite (Set.range (Z.site a i j)) := h.finite_range
    have h' := reads_pi (u := fun x (v : Set.range (Z.site a i j)) => a.rep x v.val)
      (fun v => a.rep_r _)
    apply reads_lift (h.pair h')
    intro x y e
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
    have he : a.rep x (Z.site a i j x) = a.rep y (Z.site a i j x) :=
      congrFun e₂ ⟨_,x,rfl⟩
    exact he.trans (congrArg (a.rep y) e₁)

theorem old_mem (x : Name G q) (hx : (Z.old a i j).useAt x) :
    (Z.old a i j).rep x ∈ V * (R i).image W.σ :=
  Finset.mul_mem_mul (a.rule.mem _) (Finset.mem_image_of_mem _ (Z.a.mem _ _ _ hx.2))

theorem old_ok [Countable J] {K : Subgroup G} (hK : K.map ρ ∈ M)
    (hr : Returns ρ L n Z.C K) {x : Name G q} (hz : Valid K T x)
    {g : G} (hg : g ∈ F ∧ Span ρ.ker L n g) (hk : ρ g ∈ P i)
    (hx : (Z.old a i j).useAt x) (hy : (Z.old a i j).useAt (g • x)) :
    x ((Z.old a i j).rep x) = x ((Z.old a i j).rep (g • x)*g) := by
  obtain ⟨z,hz',he⟩ := a.realizes Z.symm hx.1 hz hr Z.sub' Z.near
  let v := Z.site a i j x
  let w := Z.site a i j (g • x)
  have hv : v ∈ R i := Z.a.mem i j _ hx.2
  have hw : w ∈ R i := Z.a.mem i j _ hy.2
  have hv' := Z.sub (Z.mem i hv)
  have hw' := Z.sub (Z.mem i hw)
  have ht := Z.moves i w (Z.mem i hw) _ hk
  have e := Z.query i j z (a.reduced x) (fun v h => he v (Z.sub h))
  have e' := Z.query i j (ρ g • z) (a.reduced (g • x)) (by
    intro u hu
    have hu' := Z.moves i u hu _ hk
    exact (he _ hu').trans
      (a.shifted hx.1 hy.1 hg (Z.sub' (Z.sub hu)) (Z.sub' hu')).2)
  have hvw : z v = z (w*ρ g) := by
    have ho := Z.a.ok i j _ hK z hz' (ρ g)
      (e.1.mpr hx.2) (e'.1.mpr hy.2) hk
    rwa [e.2,e'.2] at ho
  have eq : v⁻¹*(w*ρ g) ∈ K.map ρ := by
    have hi := Z.ratios i v hv w hw _ hk
    have hs := hz'.detect hi v (by simpa [mul_assoc] using hvw)
    simpa [mul_assoc] using hs
  have h₁ := (a.same hx.1 hz hr (Z.sub' ht) (Z.sub' hv') eq).1
  have h₂ := (a.shifted hx.1 hy.1 hg (Z.sub' hw') (Z.sub' ht)).1
  exact a.letter (h₁.symm.trans h₂)

end Focus

end SolvableHyperfinite.Charts
end
end

/- Source module SolvableProof.Extra -/
section
set_option maxHeartbeats 1400000
noncomputable section

namespace SolvableHyperfinite.Charts
open scoped Classical

open MetabelianHyperfinite LocalHirschHyperfinite.FiniteNeighborColoring
open scoped Pointwise IsMulCommutative
universe u v
variable {G J : Type u} {X : Type v} [Group G] [Group J] {p q d : ℕ}

open PaletteWord
variable {Γ : Type u} [Group Γ] {I : Type}
  {A : Subgroup G} {L : ProperIntegerLength G}
  {ρ : G →* J} {φ : Γ →* G} {r n m : ℕ}

open PaletteBox Packing
variable [Countable G] [IsMulCommutative ρ.ker] {B C : Finset J}

variable {W : Layout ρ L B C n} {F S V Y T : Finset G}

namespace Station

variable (a : Station W F S V Y T q)

theorem extra (i : Fin (Grid.size W.D)) :
    ∃ b : Piece G q, (∀ x, b.useAt x ↔ ∃ w ∈ W.U, a.use x w i) ∧
      (∀ x, b.useAt x → b.rep x ∈ Y * W.liftSites) ∧
      ∀ x g, b.On S x g := by
  let p := a.rule.extra i
  let U := insert 1 W.U
  letI : Nonempty U := ⟨⟨1,Finset.mem_insert_self _ _⟩⟩
  let h (x : Name G q) (w : U) := w.val ∈ W.U ∧ a.use x w.val i
  have hr (w : U) : Reads G Name.see (fun x => h x w) :=
    (reads_const _ _ _).prop (a.scans.trans (p.sr.move (W.σ w.val))) And
  have hr' := reads_ex (u := h) hr
  obtain ⟨f,hf,hf'⟩ := reads_choose (p := fun x w => (∃ v, h x v) → h x w)
    (fun w => hr'.prop (hr w) (fun q r => q → r)) (by
      intro x
      by_cases e : ∃ v, h x v
      · exact ⟨e.choose,fun _ => e.choose_spec⟩
      · exact ⟨Classical.arbitrary U,fun he => (e he).elim⟩)
  let d (x : Name G q) := W.σ (f x).val
  let r (x : Name G q) := p.rep (d x • x) * d x
  have rr : Reads G Name.see r := by
    have h₁ := reads_shift (g := fun w : U => W.σ w.val) hf (a.scans.trans p.rr)
    exact (h₁.pair (hf.comp (fun w => W.σ w.val))).comp (fun t => t.1*t.2)
  let b : Piece G q := ⟨fun x => ∃ w, h x w,r,hr',rr⟩
  refine ⟨b,?_,?_,?_⟩
  · intro x
    constructor
    · rintro ⟨w,hw,he⟩
      exact ⟨w.val,hw,he⟩
    · rintro ⟨w,hw,he⟩
      exact ⟨⟨w,Finset.mem_insert_of_mem hw⟩,hw,he⟩
  · intro x hx
    obtain ⟨hw,he⟩ := hf' x hx
    exact Finset.mul_mem_mul (p.inList _ he) (Finset.mem_image_of_mem _ hw)
  intro x g hx hy hg
  have h₁ := hf' x hx
  have h₂ := hf' (g • x) hy
  have hm : d (g • x)*g*(d x)⁻¹ ∈ W.across S := W.in_across h₂.1 h₁.1 hg
  have he : (d (g • x)*g*(d x)⁻¹) • d x • x = d (g • x) • g • x :=
    by simp [mul_smul]
  have h₃ := p.same (d x • x) _ hm h₁.2
  rw [he] at h₃
  have h₄ : Name.see (p.rep (d x • x) • d x • x) =
      Name.see (p.rep (d (g • x) • g • x) • d (g • x) • g • x) :=
    congrArg Prod.snd (h₃ h₂.2)
  change x (r x) = x (r (g • x)*g)
  simpa only [r,←mul_smul,Name.shift,mul_assoc] using h₄

end Station

end SolvableHyperfinite.Charts
end
end

/- Source module SolvableProof.Combine -/
section
set_option maxHeartbeats 1300000
noncomputable section

namespace SolvableHyperfinite.Charts
open scoped Classical

open MetabelianHyperfinite LocalHirschHyperfinite.FiniteNeighborColoring
open scoped Pointwise IsMulCommutative
universe u v
variable {G J : Type u} {X : Type v} [Group G] [Group J] {p q d : ℕ}

open PaletteWord
variable {Γ : Type u} [Group Γ] {I : Type}
  {A : Subgroup G} {L : ProperIntegerLength G}
  {ρ : G →* J} {φ : Γ →* G} {r n m : ℕ}

open PaletteBox Packing
variable [Countable G] [IsMulCommutative ρ.ker] {B C : Finset J}

variable {F S V Y T : Finset G}
variable {P R : I → Finset J} {c : I → ℕ} {M : Set (Subgroup J)}

namespace Focus

variable (Z : Focus c P R M) {W : Layout ρ L Z.B Z.C n}

variable {P' : Option I → Finset G} {M' : Set (Subgroup G)} [Countable J] [Finite I]

def childCounts (c : I → ℕ) (d : ℕ) (i : Option I) := i.elim d c

def childReps (W : Layout ρ L Z.B Z.C n) (V Y : Finset G) (i : Option I) :=
  i.elim (Y * W.liftSites) (fun j => V * (R j).image W.σ)

theorem combine (W : Layout ρ L Z.B Z.C n)
    (hk : ∀ K ∈ M', K.map ρ ∈ M ∧ Returns ρ L n Z.C K)
    (hp : ∀ i, ∀ g ∈ P' (some i), ρ g ∈ P i ∧ Span ρ.ker L n g) :
    ∃ V Y : Finset G, (∀ g ∈ V, g ∈ W.D) ∧
      Nonempty (Chart (childCounts c (Grid.size W.D)) P' (Z.childReps W V Y) M') := by
  letI := Fintype.ofFinite I
  let F := Finset.univ.biUnion (fun i => P' (some i))
  obtain ⟨V,Y,T,hV,h1,hi,h⟩ := station W F (P' none)
  refine ⟨V,Y,hV,⟨T,h1,hi,?_⟩⟩
  intro q _
  apply Classical.choice
  obtain ⟨a⟩ := h q
  choose e he using a.extra
  let A : ∀ i, Fin (childCounts c (Grid.size W.D) i) → Piece G q
    | none => e
    | some i => Z.old a i
  refine ⟨⟨A,?_,?_,?_⟩⟩
  · intro z
    by_cases hx : a.clear z
    · obtain ⟨i,j,hj⟩ := Z.a.cover (a.reduced z)
      exact ⟨some i,j,hx,hj⟩
    · unfold Station.clear at hx
      push Not at hx
      obtain ⟨w,hw,j,hj⟩ := hx
      exact ⟨none,j,(he j).1 z |>.mpr ⟨w,hw,hj⟩⟩
  · rintro (_|i) j
    · exact (he j).2.1
    · exact Z.old_mem a i j
  rintro (_|i) j K hK z hz g
  · exact (he j).2.2 z g
  intro hx hy hg
  have hf : g ∈ F := Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hg⟩
  obtain ⟨hM,hr⟩ := hk K hK
  obtain ⟨hP,hb⟩ := hp i g hg
  exact Z.old_ok a i j hM hr hz ⟨hf,hb⟩ hP hx hy

end Focus

end SolvableHyperfinite.Charts
end
end

/- Source module SolvableProof.Returns -/
section
set_option maxHeartbeats 1400000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise IsMulCommutative
universe u v
variable {Γ G J : Type u} {X : Type v} [Group Γ] [Group G] [Group J]
  [MulAction Γ X] [MeasurableSpace X] [MeasurableConstSMul Γ X]
  {D : Sys Γ X} {H : Sys.Home D} {V : X → Prop}
  {π : Γ →* J} {φ : Γ →* G} {ρ : G →* J} {m n : ℕ}

namespace Sys

def K (D : Sys Γ X) (x : X) : Subgroup Γ where
  carrier := {g | D.Goes x g x}
  one_mem' := Goes.refl D x
  mul_mem' := fun a b => Goes.join b a
  inv_mem' := fun h => Goes.rev h

theorem mem_K (x : X) (g : Γ) : g ∈ D.K x ↔ D.Goes x g x := Iff.rfl

def Home.Heights (H : Home D) (V : X → Prop) :=
  ∀ (g : Γ) (m : ℕ) (x : X), ∃ b, ∀ y, H.row m x y → V y → g ∈ D.K y → D.Move b y g y

def Home.Lists (H : Home D) (V : X → Prop) (π : Γ →* J) :=
  ∀ (u : J) (m : ℕ) (x : X), ∃ F : Finset Γ, ∀ y, H.row m x y → V y →
    u ∈ (D.K y).map π → ∃ g ∈ F, g ∈ D.K y ∧ π g = u

variable [Countable Γ] [MeasurableEq X]

theorem Home.tag_of {ι : Type*} [Finite ι] (H : Home D) (m : ℕ) (Z : ι → X → ℕ → Prop)
    (hb : ∀ g n, BM fun x => Z g x n)
    (h : ∀ g k x, ∃ b, ∀ y, H.row k x y → Z g y b)
    (hu : ∀ g x b c, Z g x b → b ≤ c → Z g x c) :
    ∃ t : H.Tag m, ∀ x g, Z g x (t x) := by
  letI := Fintype.ofFinite ι
  let a (g : ι) (x : X) := first (Z g x)
  have ha (g : ι) : H.Adm (a g) := by
    refine ⟨first_meas (fun n => hb g n),fun k x => ?_⟩
    obtain ⟨b,hb'⟩ := h g k x
    exact ⟨b,fun y e => first_le (hb' y e)⟩
  have h' := Home.Adm.sup Finset.univ ha
  refine ⟨h'.tag m,fun x g => ?_⟩
  have hs : ∃ b, Z g x b := by
    obtain ⟨b,hb'⟩ := h g m x
    exact ⟨b,hb' x ((H.row m).refl x)⟩
  exact hu g x _ _ (first_spec hs)
    ((Finset.le_sup (f := fun i => a i x) (Finset.mem_univ g)).trans (h'.above m x))

theorem Home.Heights.tag (h : H.Heights V) (hv : BM V) (m : ℕ) (C : Finset Γ) :
    ∃ t : H.Tag m, ∀ x, V x → ∀ g ∈ C, g ∈ D.K x → D.Move (t x) x g x := by
  obtain ⟨t,ht⟩ := H.tag_of m (fun (g : C) x b => V x → g.val ∈ D.K x → D.Move b x g.val x)
    (fun g n => hv.imp (((D.br_goes g.val).pull measurable_id measurable_id).imp
      ((D.br_move n g.val).pull measurable_id measurable_id)))
    (fun g => h g.val) (fun _ _ _ _ h hb hy hk => (h hy hk).mono hb)
  exact ⟨t,fun x e g hg => ht x ⟨g,hg⟩ e⟩

theorem Home.Lists.tag (h : H.Lists V (ρ.comp φ)) (hv : BM V) (m : ℕ)
    (L : ProperIntegerLength G) (C : Finset J) :
    ∃ t : H.Tag m, ∀ x, V x → ∀ b, t x ≤ b →
      Charts.Returns ρ L b C ((D.K x).map φ) := by
  let P (u : J) (x : X) := u ∈ (D.K x).map (ρ.comp φ)
  let Z (u : J) (x : X) (b : ℕ) := V x → P u x →
    ∃ g, g ∈ D.K x ∧ (ρ.comp φ) g = u ∧ L.len (φ g) ≤ b
  have hb (u : J) (b) : BM (fun x => Z u x b) := by
    have hp : BM (P u) := BM.ex (r := fun x g => g ∈ D.K x ∧ (ρ.comp φ) g = u)
      (fun g => ((D.br_goes g).pull measurable_id measurable_id).conj (BM.const _))
    exact hv.imp (hp.imp (BM.ex (fun g =>
      ((D.br_goes g).pull measurable_id measurable_id).conj (BM.const _))))
  have hw (u : J) (k : ℕ) (x : X) : ∃ b, ∀ y, H.row k x y → Z u y b := by
    obtain ⟨F,hF⟩ := h u k x
    refine ⟨F.sup (L.len ∘ φ),fun y e hy hP => ?_⟩
    obtain ⟨g,hg,hg',he⟩ := hF _ e hy hP
    exact ⟨g,hg',he,Finset.le_sup (f := L.len ∘ φ) hg⟩
  have hu (u : J) (x b c) (hh : Z u x b) (hc : b ≤ c) : Z u x c := by
    intro hx hP
    obtain ⟨g,hg,e,hl⟩ := hh hx hP
    exact ⟨g,hg,e,hl.trans hc⟩
  let f (p : C × C) := p.1.val⁻¹*p.2.val
  obtain ⟨t,ht⟩ := H.tag_of m (fun p => Z (f p)) (fun p => hb _) (fun p => hw _) (fun p => hu _)
  refine ⟨t,fun x hx b hle v hv w hw hK => ?_⟩
  rw [Subgroup.map_map] at hK
  obtain ⟨g,hg,e,hl⟩ := ht x (⟨v,hv⟩,⟨w,hw⟩) hx hK
  exact ⟨φ g,⟨g,hg,rfl⟩,e,hl.trans hle⟩

end Sys
end SolvableHyperfinite
end
end

/- Source module SolvableProof.Paste -/
section
set_option maxHeartbeats 1200000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  [MeasurableConstSMul G X]

namespace Sys

namespace Merge
open Home
variable {D : Sys G X} {x y z : X} {p q n m d b c : ℕ} {g : G}
variable [Countable G] [MeasurableEq X] {H : Home D}
variable {I J : Type}

def stick {t : X → ℕ} (ht : Measurable t)
    (F : ℕ → Cell D.toAmbient) : Cell D.toAmbient where
  rel x y := t x = t y ∧ F (t x) x y
  br := (BM.eq (ht.comp measurable_fst) (ht.comp measurable_snd)).conj
    (BM.index (r := fun z : X × X => fun i => F i z.1 z.2) (ht.comp measurable_fst)
      fun i => (F i).br)
  ambient _ _ h := (F _).ambient h.2
  rev _ _ h := ⟨h.1.symm,by rw [← h.1]; exact (F _).rev h.2⟩
  join _ _ _ h k := ⟨h.1.trans k.1,(F _).join h.2 (by rw [h.1]; exact k.2)⟩

namespace Layer
variable {t : X → ℕ} (ht : Measurable t) (F : ℕ → Layer D n)

def paste {t : X → ℕ} (ht : Measurable t) (F : ℕ → Layer D n) : Layer D n where
  F := ⟨fun i => stick (D := D) ht fun k => (F k).F.atI i⟩
  cert x g y := t x = t y ∧ (F (t x)).cert x g y
  occurs x g y h := by
    obtain ⟨i,hi⟩ := (F _).occurs h.2
    exact ⟨i,h.1,hi⟩
  enough i x y h := by
    obtain ⟨g,hg⟩ := (F (t x)).enough i h.2
    exact ⟨g,h.1,hg⟩
  goes _ _ _ h := (F _).goes h.2

theorem paste_dom : (paste ht F).F.dom x ↔ (F (t x)).F.dom x :=
  ⟨fun ⟨i,h⟩ => ⟨i,h.2⟩,fun ⟨i,h⟩ => ⟨i,rfl,h⟩⟩

theorem paste_test (h : (paste ht F).F.test x y) :
    t x = t y ∧ (F (t x)).F.test x y := by
  rcases h with rfl|⟨i,h⟩
  · exact ⟨rfl,Or.inl rfl⟩
  · exact ⟨h.1,Or.inr ⟨i,h.2⟩⟩

theorem paste_control (hb : ∀ p x, ∃ b, ∀ y, H.ball p x y → t y ≤ b)
    (hc : ∀ p, H.Controls (F p).F.test) :
    H.Controls (paste ht F).F.test := by
  intro x p
  obtain ⟨b,hb⟩ := hb p x
  choose a ha using fun i => hc i x p
  refine ⟨(Finset.range (b+1)).sup a,?_⟩
  intro y z h e
  have hl := Finset.le_sup (f := a) (Finset.mem_range.mpr (Nat.lt_succ_of_le (hb _ h)))
  exact H.up hl (ha (t y) h (paste_test ht F e).2)

def two (he : m = 2*n) : Fin m ≃ Bool × Fin n :=
  (Fintype.equivFinOfCardEq (by simp [he])).symm

variable {r : X → Bool}

def split (he : m = 2*n) (hr : Measurable r) (L : Layer D n) : Layer D m where
  F := ⟨fun i => (L.F.atI (two he i).2).cut (BM.code hr (two he i).1)⟩
  cert x g y := r x = r y ∧ L.cert x g y
  occurs x g y h := by
    obtain ⟨i,hi⟩ := L.occurs h.2
    refine ⟨(two he).symm (r x,i),?_⟩
    simp only [Equiv.apply_symm_apply]
    exact ⟨rfl,h.1.symm,hi⟩
  enough i x y h := by
    obtain ⟨g,hg⟩ := L.enough (two he i).2 h.2.2
    exact ⟨g,h.1.trans h.2.1.symm,hg⟩
  goes _ _ _ h := L.goes h.2

theorem split_dom (he : m = 2*n) (hr : Measurable r) (L : Layer D n) :
    (split he hr L).F.dom x ↔ L.F.dom x := by
  constructor
  · rintro ⟨i,h⟩
    exact ⟨_,h.2.2⟩
  · rintro ⟨i,h⟩
    refine ⟨(two he).symm (r x,i),?_⟩
    simp only [split,Equiv.apply_symm_apply]
    exact ⟨rfl,rfl,h⟩

theorem split_test (he : m = 2*n) (hr : Measurable r) (L : Layer D n)
    (h : (split he hr L).F.test x y) : r x = r y ∧ L.F.test x y := by
  rcases h with rfl|⟨i,h⟩
  · exact ⟨rfl,Or.inl rfl⟩
  · exact ⟨h.1.trans h.2.1.symm,Or.inr ⟨_,h.2.2⟩⟩

end Layer

end Merge

end Sys
end SolvableHyperfinite
end
end

/- Source module SolvableProof.Pool -/
section
set_option maxHeartbeats 1200000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  [MeasurableConstSMul G X]

namespace Sys

namespace Merge
open Home
variable {D : Sys G X} {x y z : X} {p q n m d b c : ℕ} {g : G}
variable [Countable G] [MeasurableEq X] {H : Home D}
variable {I J : Type}

/-- Finite union of tests. -/
def gather {A : Ambient X} {I : Type} [Finite I] (T : I → Test A) : Test A where
  rel x y := x = y ∨ ∃ i, T i x y
  br := BR.diag.disj (BM.ex fun i => (T i).br)
  ambient _ _ h := by rcases h with rfl|⟨i,h⟩; exact A.refl; exact (T i).ambient h
  self _ := Or.inl rfl
  rev _ _ h := by rcases h with rfl|⟨i,h⟩; exact Or.inl rfl; exact Or.inr ⟨i,(T i).rev h⟩

theorem gather_control [Finite I] {T : I → Test D.toAmbient} (h : ∀ i, H.Controls (T i)) :
    H.Controls (gather T) := by
  letI := Fintype.ofFinite I
  apply Controls.finite Finset.univ T (fun i _ => h i)
  rintro x y (rfl|⟨i,hi⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨i,Finset.mem_univ _,hi⟩

def basic (H : Home D) (d : ℕ) : Trace G X :=
  fun x g y => D.J d x g y ∧ H.row d x y

def includeMoves (H : Home D) (d : ℕ) (P : Trace G X) : Trace G X :=
  fun x g y => basic H d x g y ∨ P x g y

def demand (H : Home D) (d : ℕ) (P : Trace G X) : Trace G X :=
  Walk (includeMoves H d P) d

def earlier (s : Serial J) (i : J) {Q : J → Job D I}
    (Y : ∀ j, s.Before j i → Answer (Q j) b) : Trace G X :=
  fun x g y => ∃ j, ∃ h : s.Before j i, (Y j h).Uses x g y

def requests (s : Serial J) (i : J) (H : Home D) (d : ℕ) {Q : J → Job D I}
    (Y : ∀ j, s.Before j i → Answer (Q j) b) := demand H d (earlier s i Y)

def Success (s : Serial J) (H : Home D) (Q : J → Job D I) (d : J → ℕ)
    (Y : ∀ j, Answer (Q j) b) :=
  ∀ i, (Y i).Valid H (requests s i H (d i) (Q := Q) fun j _ => Y j)

variable [Finite I] {Q : J → Job D I} {s : Serial J} {i : J}
  {Y : ∀ j, s.Before j i → Answer (Q j) b}

def mass {P : Job D I} (a : Answer P b) : Test D.toAmbient :=
  gather fun l => (a.layer l).F.test

theorem mass_iff {P : Job D I} {a : Answer P b} :
    mass a x y ↔ x = y ∨ ∃ g, a.Uses x g y := by
  constructor
  · rintro (he|⟨l,he|⟨j,hj⟩⟩)
    · exact Or.inl he
    · exact Or.inl he
    obtain ⟨g,hg⟩ := (a.layer l).enough j hj
    exact Or.inr ⟨_,l,hg⟩
  · rintro (he|⟨g,l,h⟩)
    · exact Or.inl he
    · exact Or.inr ⟨l,Or.inr ((a.layer l).occurs h)⟩

def pool (s : Serial J) (i : J) {Q : J → Job D I}
    (Y : ∀ j, s.Before j i → Answer (Q j) b) : Test D.toAmbient :=
  gather fun j : s.prev i => mass (Y j.val (s.mem.mp j.property))

theorem pool_iff : pool s i Y x y ↔ x = y ∨ ∃ g, earlier s i Y x g y := by
  constructor
  · rintro (e|⟨j,h⟩)
    · exact Or.inl e
    rcases mass_iff.mp h with e|⟨g,e⟩
    · exact Or.inl e
    · exact Or.inr ⟨_,j.val,s.mem.mp j.property,e⟩
  · rintro (e|⟨g,j,h,hg⟩)
    · exact Or.inl e
    · exact Or.inr ⟨⟨j,s.mem.mpr h⟩,mass_iff.mpr (Or.inr ⟨g,hg⟩)⟩

theorem pool_control (h : ∀ j (hj : s.Before j i), (Y j hj).Control H) :
    H.Controls (pool s i Y) :=
  gather_control fun _ => gather_control fun _ => h _ _ _

theorem request_path (h : requests s i H d Y x g y) : H.travel (pool s i Y) d x y := by
  apply Walk.path h
  rintro a k z (e|e)
  · exact Or.inl ⟨e.1.u,e.2⟩
  · exact Or.inr (pool_iff.mpr (Or.inr ⟨_,e⟩))

theorem lift_request (h : H.travel (pool s i Y) d x y) :
    ∃ g, requests s i H d Y x g y := by
  apply Walk.lift (T := H.step (pool s i Y) d) h
  rintro a z (⟨⟨g,h⟩,e⟩|e)
  · exact ⟨g,Or.inl ⟨h,e⟩⟩
  rcases pool_iff.mp e with rfl|⟨g,e⟩
  · exact ⟨1,Or.inl ⟨.refl _ _ _,(H.row _).refl _⟩⟩
  · exact ⟨g,Or.inr e⟩

theorem pool_mono {j : J} (Z : ∀ i, Answer (Q i) b) (h : s.Before i j) :
    pool s i (Q := Q) (fun r _ => Z r) ≤ pool s j (Q := Q) (fun r _ => Z r) := by
  intro x y e
  rcases pool_iff.mp e with e|⟨g,k,hk,he⟩
  · exact pool_iff.mpr (Or.inl e)
  · exact pool_iff.mpr (Or.inr ⟨g,k,s.trans hk h,he⟩)

end Merge

end Sys
end SolvableHyperfinite
end
end

/- Source module SolvableProof.Schedule -/
section
set_option maxHeartbeats 1200000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  [MeasurableConstSMul G X]

namespace Sys

namespace Merge
open Home
variable {D : Sys G X} {x y z : X} {p q n m d b c : ℕ} {g : G}
variable [Countable G] [MeasurableEq X] {H : Home D}
variable {I J : Type}

def post (K d : ℕ) := K+2+base (K+2) d

structure Schedule (s : Serial J) (d : J → ℕ) where
  K : J → ℕ
  pos : ∀ i, 1 ≤ K i
  later : ∀ ⦃i j⦄, s.Before j i → post (K j) (d j) ≤ K i

theorem schedule (s : Serial J) (d : J → ℕ) : Nonempty (Schedule s d) := by
  let P := fun i (f : ∀ j, s.Before j i → ℕ) (a : ℕ) =>
    1 ≤ a ∧ ∀ j (h : s.Before j i), post (f j h) (d j) ≤ a
  have h : ∀ i f, ∃ a, P i f a := by
    intro i f
    let w := fun j : s.prev i => post (f _ (s.mem.mp j.property)) (d j.val)
    refine ⟨Finset.univ.sup w + 1,by omega,?_⟩
    intro j hj
    exact Nat.le_succ_of_le (Finset.le_sup (f := w)
      (Finset.mem_univ (⟨j,s.mem.mpr hj⟩ : s.prev i)))
  obtain ⟨f,hf⟩ := s.fill (A := fun _ => ℕ) P (fun i f _ => h i f)
  exact ⟨f,fun i => (hf i).1,fun i j hj => (hf i).2 j hj⟩

/-- Upper bounds for powers of tests in the expansion of the new cells. -/
def span : ℕ → ℕ
  | 0 => 0
  | n+1 => (span n+2*n+span n)+1+(span n+2*n+span n)

def depth (d p : ℕ) := d + 2*p + 2*(span p+2*p+span p)

variable {s : Serial J} {l : J → ℕ} {i j : J}
namespace Schedule

def limit (P : Schedule s l) (i : J) (p : ℕ) :=
  P.K i * stretch (P.K i) (max (2*p) (l i)) * p

theorem limit_le (P : Schedule s l) (hj : s.Before j i)
    {u v : ℕ} (hu : u ≤ v)
    (hv : v ≤ stretch (P.K i) (max (2*p) (l i))*p) (h : 1 ≤ u) :
    choice (P.K j+2) (l j) u ≤ P.limit i p := by
  have hl : base (P.K j+2) (l j) ≤ P.K i := by
    have := P.later hj
    unfold post at this
    omega
  unfold limit
  rw [mul_assoc]
  exact (choice_le _ _ h).trans (Nat.mul_le_mul hl (hu.trans hv))

end Schedule

variable {R S : Test D.toAmbient}

theorem speed_mono {K L : ℕ} {h : X → ℕ} (hh : H.Speed R K h)
    (hl : K ≤ L) (hr : S ≤ R) : H.Speed S L h :=
  ⟨hh.pos.trans hl,hh.low,hh.bm,fun k _ _ e =>
    (hh.gain k (e.elim (fun a => Or.inl a) (fun a => Or.inr (hr a)))).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hl))⟩

theorem step_mono (H : Home D) (h : R ≤ S) (k : p ≤ q) :
    H.step R p ≤ H.step S q :=
  Test.sum_le (le_trans (H.up k) (Test.left _ _)) (le_trans h (Test.right _ _))

theorem travel_mono (H : Home D) (h : R ≤ S) (k : p ≤ q) :
    H.travel R p ≤ H.travel S q :=
  Test.power_le (step_mono H h k) k

/-- A common radius for a whole expansion, including all earlier rounds. -/
theorem span_bound {k : ℕ} {R : ℕ → Test D.toAmbient} {F : ℕ → Batch D.toAmbient k}
    (hm : Monotone R) (hf : ∀ n, (F n).test ≤ R (n+1)) (H : Home D) (p : ℕ) :
    Visits.bound (fun n => H.travel (R n) (2*n)) F p ≤
      (H.step (R p) (2*p)).power (span p) := by
  induction p with
  | zero =>
    intro x y h
    change x = y at h
    rw [h]
    exact (Test.power _ _).self _
  | succ p ih =>
    rw [Visits.bound,span]
    have h := step_mono H (hm (Nat.le_succ p)) (show 2*p ≤ 2*(p+1) by omega)
    have hb := le_trans ih (Test.power_le h le_rfl)
    have hv := Test.power_le h (le_refl (2*p))
    have hf' := le_trans (hf p) (le_trans (Test.right (H.ball (2*(p+1))) _)
      (Test.le_power _ (le_refl 1)))
    exact Test.via_power (Test.via_power hb hv) hf'

theorem shell_bound {k : ℕ} {R : ℕ → Test D.toAmbient} {F : ℕ → Batch D.toAmbient k}
    (hm : Monotone R) (hf : ∀ n, (F n).test ≤ R (n+1)) (H : Home D) (d p : ℕ) :
    (Visits.shell (fun n => H.travel (R n) (2*n)) F p).power 2 ≤
      H.travel (R p) (depth d p) := by
  have hb := span_bound hm hf H p
  have hs := Test.via_power hb (le_refl ((H.step (R p) (2*p)).power (2*p)))
  exact le_trans (Test.power_power hs 2)
    (Test.power_le (H.grow _ (by unfold depth; omega)) (by unfold depth; omega))

end Merge

end Sys
end SolvableHyperfinite
end
end

/- Source module SolvableProof.Trials -/
section
set_option maxHeartbeats 1200000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  [MeasurableConstSMul G X]

namespace Sys

namespace Merge
open Home
variable {D : Sys G X} {x y z : X} {p q n m d b c : ℕ} {g : G}
variable [Countable G] [MeasurableEq X] {H : Home D}
variable {I J : Type}

def extra (Q : J → Job D I) (c : J → ℕ) (a : J × ℕ) := (Q a.1).add (c a.1)

/-- A simultaneous solution with one more level on the new list of trials. -/
structure Trials (H : Home D) (s : Serial J) (l : J → ℕ) (Q : J → Job D I)
    (c : J → ℕ) (b : ℕ) where
  plan : Schedule s l
  order : Serial (J × ℕ)
  before : s.Ordered plan.limit order
  Y : ∀ a, Answer (extra Q c a) b
  valid : Success order H (extra Q c) (fun a => depth (l a.1) a.2) Y

namespace Trials

variable {s : Serial J} {l c : J → ℕ} {Q : J → Job D I} {i j : J}
  (V : Trials H s l Q c b)


def stage (i : J) (p : ℕ) : Answer ((Q i).add (c i)) b := V.Y (i,p)

def row (i : J) (p : ℕ) : Batch D.toAmbient (b*c i) := ((V.stage i p).layer none).F

theorem row_control (i : J) (p : ℕ) : H.Controls (V.row i p).test :=
  (V.valid (i,p)).1 none

variable [Finite I]

def all (i : J) (p : ℕ) : Test D.toAmbient :=
  pool V.order (i,p) (Q := extra Q c) fun a _ => V.Y a

theorem all_control (i : J) (p : ℕ) : H.Controls (V.all i p) :=
  pool_control (Y := fun a _ => V.Y a) fun j _ => (V.valid j).1

theorem all_mono (i : J) : Monotone (V.all i) := by
  intro p q h
  rcases h.eq_or_lt with rfl|h
  · exact le_rfl
  · exact pool_mono V.Y (V.before.2 i q p h)

theorem row_le (i : J) (p) : (V.row i p).test ≤ V.all i (p+1) := by
  apply Batch.test_le
  intro a x y e
  obtain ⟨g,hg⟩ := ((V.stage i p).layer none).enough a e
  exact pool_iff.mpr (Or.inr ⟨g,(i,p),V.before.2 i (p+1) p (by omega),none,hg⟩)

def zone (i : J) (p : ℕ) := H.travel (V.all i p) (2*p)
theorem zone_control (i : J) (p) : H.Controls (V.zone i p) :=
  ((H.controls_ball _).sum (V.all_control i p)).power _

theorem far (i : J) : Visits.Far (V.zone i) (V.row i) := by
  intro p a x y hx hy e
  have ha := shell_bound (V.all_mono i) (V.row_le i) H (l i) p e
  obtain ⟨g,hg⟩ := lift_request (s := V.order) (i := (i,p)) (Q := extra Q c)
    (Y := fun a _ => V.Y a) ha
  exact (V.valid (i,p)).2.2 none a hx hy hg (Set.mem_univ _) 
    ((H.travel (V.all i p) (depth (l i) p)).ambient ha)

end Trials

end Merge

end Sys
end SolvableHyperfinite
end
end

/- Source module SolvableProof.History -/
section
set_option maxHeartbeats 1200000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  [MeasurableConstSMul G X]

namespace Sys

namespace Merge
open Home
variable {D : Sys G X} {x y z : X} {p q n m d b c : ℕ} {g : G}
variable [Countable G] [MeasurableEq X] {H : Home D}
variable {I J : Type}

namespace Trials

variable {s : Serial J} {l c : J → ℕ} {Q : J → Job D I} {i j : J}
  (V : Trials H s l Q c b)

def number (i : J) (h : X → ℕ) (x : X) :=
  choice (V.plan.K i+2) (l i) (h x)

def side (i : J) (h : X → ℕ) (x : X) :=
  stripe (V.plan.K i+2) (l i) (h x)

/-- Selected outputs and the witness of the trial supplying each move. -/
structure Picked (i : J) where
  h : X → ℕ
  Y : Answer (Q i) (2*b)
  trace : ∀ ⦃x g y⦄, Y.Uses x g y → (V.stage i (V.number i h x)).Uses x g y

abbrev Past (i : J) := ∀ j, s.Before j i → V.Picked j

variable [Finite I]

def old (i : J) (P : V.Past i) :=
  pool s i (Q := Q) (b := 2*b) fun j hj => (P j hj).Y

def need (i : J) (P : V.Past i) :=
  requests s i H (l i) (Q := Q) (b := 2*b) fun j hj => (P j hj).Y

def Ready (i : J) (P : V.Past i) (A : V.Picked i) :=
  A.Y.Valid H (V.need i P) ∧
  H.Speed ((V.old i P).sum (mass A.Y)) (post (V.plan.K i) (l i)) A.h ∧
  ∀ j hj x, (P j hj).h x ≤ A.h x

structure History (i : J) (P : V.Past i) (f : X → ℕ) : Prop where
  runs : H.Speed (V.old i P) (V.plan.K i) f
  above : ∀ j hj x, (P j hj).h x ≤ f x
  positive : ∀ j hj x, 1 ≤ (P j hj).h x

theorem history (i : J) (P : V.Past i)
    (hp : ∀ j (hj : s.Before j i), V.Ready j (fun k hk => P k (s.trans hk hj)) (P j hj)) :
    ∃ f, V.History i P f := by
  have pos := fun j hj x => (hp j hj).2.1.low x
  by_cases hi : (s.prev i).Nonempty
  · obtain ⟨j,hj,hmax⟩ := s.greatest i hi
    have ho := (hp j hj).2.1
    refine ⟨(P j hj).h, speed_mono ho (V.plan.later hj) ?_, ?_,pos⟩
    · intro x y e
      rcases pool_iff.mp e with e|⟨g,k,hk,a⟩
      · exact Or.inl (pool_iff.mpr (Or.inl e))
      rcases hmax k hk with rfl|hl
      · exact Or.inr (mass_iff.mpr (Or.inr ⟨g,a⟩))
      · exact Or.inl (pool_iff.mpr (Or.inr ⟨g,k,hl,a⟩))
    · intro k hk x
      rcases hmax k hk with rfl|hl
      · exact le_rfl
      · exact (hp j hj).2.2 k hl x
  · refine ⟨fun _ => 1, speed_mono (Speed.initial H (V.old i P)) (V.plan.pos _) le_rfl,
      ?_,pos⟩
    exact fun j hj _ => (hi ⟨j,s.mem.mpr hj⟩).elim

variable {V} {P : V.Past i} {f : X → ℕ}

theorem History.earlier_index (a : V.History i P f)
    (h : f x ≤ p) (e : H.travel (V.old i P) (max (2*p) (l i)) x y)
    (j) (hj : s.Before j i) :
    V.order.Before (j,V.number j (P j hj).h y) (i,p) := by
  apply V.before.1 _ _ _ _ hj
  exact V.plan.limit_le hj (a.above j hj y)
    ((a.runs.along e).trans (Nat.mul_le_mul_left _ h)) (a.positive j hj y)

end Trials

end Merge

end Sys
end SolvableHyperfinite
end
end

/- Source module SolvableProof.TrialPath -/
section
set_option maxHeartbeats 1200000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  [MeasurableConstSMul G X]

namespace Sys

namespace Merge
open Home
variable {D : Sys G X} {x y z : X} {p q n m d b c : ℕ} {g : G}
variable [Countable G] [MeasurableEq X] {H : Home D}
variable {I J : Type}

theorem extend_demand {A : Trace G X} (h : demand H d A x g y) (hm : d ≤ m) :
    demand H m A x g y := by
  have hh : Walk (includeMoves H m A) d x g y := by
    apply Walk.map h
    rintro u a v (e|e)
    · exact Or.inl ⟨e.1.mono hm,H.mono hm e.2⟩
    · exact Or.inr e
  have ht : ∀ k ≥ d, Walk (includeMoves H m A) k x g y := by
    intro k hk
    induction k,hk using Nat.le_induction with
    | base => exact hh
    | succ k _ ih =>
      have he : includeMoves H m A y 1 y := Or.inl ⟨.refl _ _ _,(H.row m).refl _⟩
      simpa only [one_mul] using Walk.more ih he
  exact ht m hm

namespace Trials
variable {s : Serial J} {l c : J → ℕ} {Q : J → Job D I} {i j : J}
  (V : Trials H s l Q c b)

variable [Finite I]

def active (i : J) (P : V.Past i) :=
  earlier s i (Q := Q) (b := 2*b) fun j hj => (P j hj).Y

def existing (i : J) (p : ℕ) :=
  earlier V.order (i,p) (Q := extra Q c) fun a _ => V.Y a

variable {V} {P : V.Past i} {f : X → ℕ}

theorem History.path (a : V.History i P f) (h : f x ≤ p) (hn : n ≤ max (2*p) (l i))
    (e : demand H n (V.active i P) x g y) :
    demand H n (V.existing i p) x g y := by
  apply Walk.change e
  intro k u z t w hk he r
  rcases r with r|⟨j,hj,hg⟩
  · exact Or.inl r
  have he' : (H.step (V.old i P) n).path k x z := by
    apply he.path
    rintro u a v (hu|hu)
    · exact Or.inl ⟨hu.1.u,hu.2⟩
    · exact Or.inr (pool_iff.mpr (Or.inr ⟨_,hu⟩))
  have h₀ : H.travel (V.old i P) (max (2*p) (l i)) x z :=
    H.farther _ hn (Test.path_mono he' hk.le)
  exact Or.inr ⟨_,a.earlier_index h h₀ j hj,(P j hj).trace hg⟩

theorem History.zone (a : V.History i P f) (p : ℕ)
    ⦃x y⦄ (h : f x ≤ p) (e : H.travel (V.old i P) (2*p) x y) : V.zone i p x y := by
  obtain ⟨g,hg⟩ := lift_request (s := s) (i := i) (Q := Q)
    (Y := fun j hj => (P j hj).Y) e
  have hp := a.path h (le_max_left _ _) hg
  exact request_path (s := V.order) (i := (i,p)) (Q := extra Q c) (Y := fun a _ => V.Y a) hp

theorem History.test (a : V.History i P f) (h : f x ≤ p)
    (e : V.need i P x g y) :
    demand H (depth (l i) p) (V.existing i p) x g y :=
  extend_demand (a.path h (le_max_right _ _) e) (by unfold depth; omega)

theorem History.rare (a : V.History i P f) :
    D.Small (H.high (V.old i P) (trial f (V.row i))) :=
  small_high (V.zone_control i) (V.row_control i) (V.far i) a.zone

end Trials

end Merge

end Sys
end SolvableHyperfinite
end
end

/- Source module SolvableProof.Choice -/
section
set_option maxHeartbeats 1200000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  [MeasurableConstSMul G X]

namespace Sys

namespace Merge
open Home
variable {D : Sys G X} {x y z : X} {p q n m d b c : ℕ} {g : G}
variable [Countable G] [MeasurableEq X] {H : Home D}
variable {I J : Type}

namespace Trials

variable {s : Serial J} {l c : J → ℕ} {Q : J → Job D I} {i j : J}
  (V : Trials H s l Q c b)

variable [Finite I] {V} {P : V.Past i} {f : X → ℕ}

def value (V : Trials H s l Q c b) (i : J) (P : V.Past i) (f : X → ℕ) (x : X) :=
  max (f x) (H.height (V.old i P) (trial f (V.row i)) x)

theorem History.speed (a : V.History i P f) :
    H.Speed (V.old i P) (V.plan.K i+2) (V.value i P f) :=
  a.runs.raise (bm_trial a.runs.bm (V.row i))

def pick (V : Trials H s l Q c b) (i : J) (P : V.Past i) (f : X → ℕ) :=
  V.number i (V.value i P f)
def kind (V : Trials H s l Q c b) (i : J) (P : V.Past i) (f : X → ℕ) :=
  V.side i (V.value i P f)

namespace History

variable (a : V.History i P f)
include a

theorem bm_pick : Measurable (V.pick i P f) :=
  count_map a.speed.bm (choice _ _)

theorem bm_kind : Measurable (V.kind i P f) :=
  count_map a.speed.bm (stripe _ _)

theorem pick_gt (x) : V.value i P f x < V.pick i P f x :=
  choice_high _ _ _

theorem pick_le (x) : f x ≤ V.pick i P f x :=
  (le_max_left _ _).trans (a.pick_gt x).le

theorem pick_bdd (p : ℕ) (x) : ∃ n, ∀ y, H.ball p x y → V.pick i P f y ≤ n := by
  refine ⟨base (V.plan.K i+2) (l i) * ((V.plan.K i+2)*(p+1)*V.value i P f x),?_⟩
  intro y e
  exact (choice_le _ _ (a.speed.low y)).trans (Nat.mul_le_mul_left _ (a.speed.gain p (Or.inl e)))

theorem avoided (hx : ¬ H.high (V.old i P) (trial f (V.row i)) x) :
    ¬ (V.row i (V.pick i P f x)).dom x := by
  intro he
  have hh := height_avoids hx (p := V.pick i P f x) ⟨a.pick_le _,he⟩
  exact (Nat.not_le_of_gt hh) ((le_max_right _ _).trans (a.pick_gt x).le)

def piece (r : I) : Layer D (b*(Q i).count r) :=
  Layer.paste a.bm_pick fun p => (V.stage i p).layer (some r)

def select (r : I) : Layer D (2*b*(Q i).count r) :=
  Layer.split (by rw [mul_assoc]) a.bm_kind (a.piece r)

theorem select_dom (r : I) : (a.select r).F.dom x ↔
    ((V.stage i (V.pick i P f x)).layer (some r)).F.dom x :=
  (Layer.split_dom _ a.bm_kind (a.piece r)).trans
    (Layer.paste_dom a.bm_pick (fun p => (V.stage i p).layer (some r)))

def result : Answer (Q i) (2*b) where
  layer := a.select
  here r _ h := (V.stage i _).here (some r) ((a.select_dom r).mp h)
  area r _ _ _ h := (V.stage i _).area (some r) h.2.2
  keep r _ _ _ h := (V.stage i _).keep (some r) h.2.2

def selected : V.Picked i where
  h := V.value i P f
  Y := a.result
  trace _ _ _ e := by
    obtain ⟨r,h⟩ := e
    exact ⟨some r,h.2.2⟩

theorem control : a.result.Control H := by
  intro r
  have hc : H.Controls (a.piece r).F.test :=
    Layer.paste_control a.bm_pick (fun p => (V.stage i p).layer (some r)) a.pick_bdd
      (fun p => (V.valid (i,p)).1 (some r))
  apply hc.sub
  intro x y h
  exact (Layer.split_test (by rw [mul_assoc]) a.bm_kind (a.piece r) h).2

theorem covers : a.result.Covers := by
  have hh := Small.count (fun p => (V.valid (i,p)).2.1)
  apply (a.rare.or hh).sub
  rintro x ⟨hx,hn⟩
  by_cases h : H.high (V.old i P) (trial f (V.row i)) x
  · exact Or.inl h
  refine Or.inr ⟨V.pick i P f x,hx,?_⟩
  rintro ⟨r,hr⟩
  cases r with
  | none => exact a.avoided h hr
  | some r => exact hn ⟨r,(a.select_dom r).mpr hr⟩

theorem updates :
    H.Speed ((V.old i P).sum (mass a.result)) (post (V.plan.K i) (l i)) (V.value i P f) := by
  apply a.speed.update (l i)
  intro x y e
  rcases e with e|e
  · exact Or.inl e
  rcases mass_iff.mp e with rfl|⟨g,r,h⟩
  · exact Or.inr rfl
  right
  have h' : V.pick i P f x = V.pick i P f y := h.2.1
  have he : band (V.plan.K i+2) (l i) (V.value i P f x) + 1 =
      band (V.plan.K i+2) (l i) (V.value i P f y) + 1 :=
    (pow_right_strictMono₀ (base_pos _ _)).injective h'
  exact Nat.succ.inj he

end History

end Trials

end Merge

end Sys
end SolvableHyperfinite
end
end

/- Source module SolvableProof.Eliminate -/
section
set_option maxHeartbeats 1200000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  [MeasurableConstSMul G X]

namespace Sys

namespace Merge
open Home
variable {D : Sys G X} {x y z : X} {p q n m d b c : ℕ} {g : G}
variable [Countable G] [MeasurableEq X] {H : Home D}
variable {I J : Type}

namespace Trials

variable {s : Serial J} {l c : J → ℕ} {Q : J → Job D I} {i j : J}
  (V : Trials H s l Q c b)

variable [Finite I] {V} {P : V.Past i} {f : X → ℕ}

theorem History.separates (a : V.History i P f) : a.result.Separates (V.need i P) := by
  intro r j x g y hx hy e hg he
  let j' := Layer.two (m := 2*b*(Q i).count r) (n := b*(Q i).count r) (by rw [mul_assoc]) j
  have h₁ : V.kind i P f x = j'.1 := hx.1
  have h₂ : V.kind i P f y = j'.1 := hy.1
  have ht : H.travel (V.old i P) (l i) x y :=
    request_path (s := s) (Q := Q) (i := i) (Y := fun j hj => (P j hj).Y) e
  have hb := a.speed.band_eq ht (h₁.trans h₂.symm)
  have hxy : V.pick i P f x = V.pick i P f y := by
    unfold pick number choice
    rw [hb]
  have hx' : (((V.stage i (V.pick i P f x)).layer (some r)).F.atI j'.2).dom x :=
    hx.2.2.2
  have hy' : (((V.stage i (V.pick i P f y)).layer (some r)).F.atI j'.2).dom y :=
    hy.2.2.2
  rw [← hxy] at hy'
  exact ⟨h₁,h₂,hxy,(V.valid (i,V.pick i P f x)).2.2 (some r) j'.2 hx' hy'
    (a.test (a.pick_le x) e) hg he⟩

theorem History.ready (a : V.History i P f) : V.Ready i P a.selected :=
  ⟨⟨a.control,a.covers,a.separates⟩,a.updates,
    fun j h x => (a.above j h x).trans (le_max_left _ _)⟩

theorem dischargeTrials (V : Trials H s l Q c b) :
    ∃ A : ∀ i, Answer (Q i) (2*b), Success s H Q l A := by
  have step : ∀ i (P : V.Past i), (∀ j (hj : s.Before j i),
      V.Ready j (fun k hk => P k (s.trans hk hj)) (P j hj)) →
      ∃ A, V.Ready i P A := by
    intro i P h
    obtain ⟨f,hf⟩ := V.history i P h
    exact ⟨_,hf.ready⟩
  obtain ⟨F,hF⟩ := s.fill (A := V.Picked) V.Ready step
  exact ⟨fun i => (F i).Y,fun i => (hF i).1⟩

end Trials

/-- The simultaneous assertion at one depth of the finite game. -/
def Simultaneous (H : Home D) (ss : List (Scale G)) :=
  ∀ (I J : Type) [Finite I] (s : Serial J) (Q : J → Job D I) (l : J → ℕ),
    (∀ i, Plays H ss (Q i)) → ∃ A : ∀ i, Answer (Q i) (2^ss.length), Success s H Q l A

/-- The number of families on the discarded level is fixed for all trials
of each problem, so the exceptions form a small set. -/
theorem eliminate {ss : List (Scale G)} (ih : Simultaneous H ss)
    [Finite I] (s : Serial J) (Q : J → Job D I) (l c : J → ℕ)
    (h : ∀ i, Plays H ss ((Q i).add (c i))) :
    ∃ A : ∀ i, Answer (Q i) (2*2^ss.length), Success s H Q l A := by
  obtain ⟨P⟩ := schedule s l
  obtain ⟨t,ht⟩ := s.numbering P.limit
  obtain ⟨Y,hY⟩ := ih (Option I) (J × ℕ) t (extra Q c) (fun p => depth (l p.1) p.2)
    (fun a => h a.1)
  let V : Trials H s l Q c (2^ss.length) := ⟨P,t,ht,Y,hY⟩
  exact V.dischargeTrials

end Merge

end Sys
end SolvableHyperfinite
end
end

/- Source module SolvableProof.Branch -/
section
set_option maxHeartbeats 1200000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  [MeasurableConstSMul G X]

namespace Sys

namespace Merge
open Home
variable {D : Sys G X} {x y z : X} {p q n m d b c : ℕ} {g : G}
variable [Countable G] [MeasurableEq X] {H : Home D}
variable {I J : Type}

def scale (ss : List (Scale G)) := ss.headD (Scale.bottom G)

def Promise (H : Home D) (Q : Job D I) (N M : ℕ) : List (Scale G) → Prop
  | [] => ∃ Y : Answer Q 1, Y.Budget M ∧ Y.Covers ∧ Y.Separates (D.Move N)
  | _ :: ss => Plays H ss (Q.add M)

variable {ss : List (Scale G)} {Q : Job D I}

/-- Isolate the dependence on whether this is the final stage. -/
theorem offer (h : Plays H ss Q) (m : ℕ) (C : Set G) (hc : (scale ss).ok C) (N : ℕ) :
    ∃ t : H.Tag m, ∀ u, ∃ L, (scale ss).ok L ∧
      ∃ M, Promise H (Q.refine H m C L t u) N M ss := by
  cases ss with
  | nil =>
    rw [Plays] at h
    obtain ⟨t,ht⟩ := h m C hc N
    refine ⟨t,?_⟩
    intro u
    obtain ⟨L,hL,Y,⟨M,hM⟩,hY⟩ := ht u
    exact ⟨L,hL,M,Y,hM,hY⟩
  | cons B ss =>
    rw [Plays] at h
    exact h m C hc

/-- Data fixed before any choices from the next depth have been made.
For a nonterminal stage M records a family count. At the final stage
it is a comparison denominator. -/
structure Branch (H : Home D) (ss : List (Scale G)) (Q : Job D I) (d : ℕ) where
  home : ℕ
  outer : H.Tag home
  inner : ℕ → H.Tag home
  letters : ℕ → Set G
  den : ℕ → ℕ
  N : ℕ → ℕ
  L : ℕ → ℕ → Set G
  M : ℕ → ℕ → ℕ
  ok : ∀ r u, (scale ss).ok (L r u)
  pledge : ∀ r u, Promise H
    (Q.refine H home ((letters r)^d) (L r u) (inner r) u) (N r) (M r u) ss
  cost : ss = [] → ∀ r, ∀ ⦃P : Trace G X⦄,
    (∀ ⦃x a y⦄, P x a y → a ∈ letters r ∧ D.Move (den r) x a y) →
    ∀ ⦃x g y⦄, Walk P d x g y → D.Move (N r) x g y

namespace Branch

variable (B : Branch H ss Q d)

def tag := B.outer.pair B.inner
def limit (u : ℕ) := B.L u.unpair.1 u.unpair.2
def cap (u : ℕ) := B.M u.unpair.1 u.unpair.2
def task (u : ℕ) := Q.refine H B.home ((B.letters u.unpair.1)^d)
  (B.limit u) (B.inner u.unpair.1) u.unpair.2

theorem ok_limit (u : ℕ) : (scale ss).ok (B.limit u) := B.ok _ _
theorem next (u : ℕ) : Promise H (B.task u) (B.N u.unpair.1) (B.cap u) ss :=
  B.pledge _ _

theorem expand (x : X) : (B.tag x).unpair = (B.outer x,B.inner (B.outer x) x) :=
  B.outer.unpair _ _

theorem task_dom (x : X) : (B.task (B.tag x)).dom x ↔ Q.dom x := by
  change (Q.dom x ∧ B.inner (B.tag x).unpair.1 x = (B.tag x).unpair.2) ↔ _
  rw [B.expand]
  simp

end Branch

theorem make_branch (h : Plays H ss Q) (d : ℕ) (outer : H.Tag m)
    (letters : ℕ → Set G) (hL : ∀ r, (scale ss).ok (letters r)) (den : ℕ → ℕ) :
    ∃ B : Branch H ss Q d, B.home = m ∧ B.outer.val = outer.val ∧
      B.letters = letters ∧ B.den = den := by
  have hm : ∀ r, ∃ N, ss = [] → ∀ ⦃P : Trace G X⦄,
      (∀ ⦃x a y⦄, P x a y → a ∈ letters r ∧ D.Move (den r) x a y) →
      ∀ ⦃x g y⦄, Walk P d x g y → D.Move N x g y := by
    intro r
    cases ss with
    | nil =>
      obtain ⟨N,hN⟩ := Walk.cost D (letters r) (hL r) d (den r)
      exact ⟨N,fun _ => hN⟩
    | cons => exact ⟨0,by simp⟩
  choose N hN using hm
  choose t ht using fun r => offer h m ((letters r)^d) ((scale ss).power (hL r) d) (N r)
  choose L hL M hM using ht
  exact ⟨⟨m,outer,t,letters,den,N,L,M,hL,hM,fun h r => hN r h⟩,rfl,rfl,rfl,rfl⟩

end Merge

end Sys
end SolvableHyperfinite
end
end

/- Source module SolvableProof.Planning -/
section
set_option maxHeartbeats 1200000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  [MeasurableConstSMul G X]

namespace Sys

namespace Merge
open Home
variable {D : Sys G X} {x y z : X} {p q n m d b c : ℕ} {g : G}
variable [Countable G] [MeasurableEq X] {H : Home D}
variable {I J : Type}
variable {s : Serial J} {l : J → ℕ} {Q : J → Job D I} {ss : List (Scale G)}
  {i j : J} {u v : ℕ}

structure Prepared (H : Home D) (ss : List (Scale G)) (s : Serial J) (Q : J → Job D I)
    (l : J → ℕ) (i : J)
    (P : ∀ j, s.Before j i → Branch H ss (Q j) (l j))
    (B : Branch H ss (Q i) (l i)) : Prop where
  base : l i ≤ B.home
  past : ∀ j hj, (P j hj).home ≤ B.home
  upper : ∀ j hj, ∀ ⦃x y⦄, H.row B.home x y → (P j hj).tag y ≤ B.outer x
  disk : ∀ r, (SolvableHyperfinite.disk D.L (l i) : Set G) ⊆ B.letters r
  first : ∀ r, 12^(l i) ≤ B.den r
  lists : ∀ j hj r u, u ≤ r → (P j hj).limit u ⊆ B.letters r
  costs : ∀ j hj r u, u ≤ r → (P j hj).cap u ≤ B.den r

theorem prepare (i : J) (h : Plays H ss (Q i))
    (P : ∀ j, s.Before j i → Branch H ss (Q j) (l j)) :
    ∃ B, Prepared H ss s Q l i P B := by
  let old := fun j : s.prev i => P j.val (s.mem.mp j.property)
  let m := l i + Finset.univ.sup (fun j : s.prev i => (old j).home)
  let f := fun x => Finset.univ.sup (fun j : s.prev i => (old j).tag x)
  have hf : H.Adm f :=
    Adm.sup Finset.univ (a := fun j : s.prev i => (old j).tag.val) (fun j => (old j).tag.adm)
  let letters := fun r : ℕ => (disk D.L (l i) : Set G) ∪
    ⋃ j : s.prev i, ⋃ u : Fin (r+1), (old j).limit u
  have hl (r) : (scale ss).ok (letters r) :=
    (scale ss).union ((scale ss).finite (Finset.finite_toSet _))
      ((scale ss).unions fun j => (scale ss).unions fun u => (old j).ok_limit _)
  let den := fun r : ℕ => 12^(l i) + Finset.univ.sup fun j : s.prev i =>
    Finset.univ.sup fun u : Fin (r+1) => (old j).cap u
  obtain ⟨B,hm,ht,hL,hD⟩ := make_branch h (l i) (hf.tag m) letters hl den
  refine ⟨B,?_⟩
  constructor
  · rw [hm]; exact Nat.le_add_right _ _
  · intro j hj
    rw [hm]
    exact Nat.le_add_left_of_le (Finset.le_sup (f := fun j : s.prev i => (old j).home)
      (Finset.mem_univ (⟨j,s.mem.mpr hj⟩ : s.prev i)))
  · intro j hj x y e
    rw [hm] at e
    rw [ht]
    have ha : (P j hj).tag y ≤ f y :=
      Finset.le_sup (f := fun j : s.prev i => (old j).tag y)
        (Finset.mem_univ (⟨j,s.mem.mpr hj⟩ : s.prev i))
    exact ha.trans (hf.max_le e)
  · intro r
    rw [hL]
    exact Set.subset_union_left
  · intro r
    rw [hD]
    exact Nat.le_add_right _ _
  · intro j hj r u hu g hg
    rw [hL]
    exact Or.inr (Set.mem_iUnion.mpr ⟨⟨j,s.mem.mpr hj⟩,
      Set.mem_iUnion.mpr ⟨⟨u,by omega⟩,hg⟩⟩)
  · intro j hj r u hu
    rw [hD]
    let a : s.prev i := ⟨j,s.mem.mpr hj⟩
    have h₁ := Finset.le_sup (f := fun v : Fin (r+1) => (old a).cap v)
      (Finset.mem_univ (⟨u,by omega⟩ : Fin (r+1)))
    have h₂ := Finset.le_sup (f := fun j : s.prev i => Finset.univ.sup fun v : Fin (r+1) =>
      (old j).cap v) (Finset.mem_univ a)
    exact Nat.le_add_left_of_le (h₁.trans h₂)

/-- The common refinement at this round, and an order on its subproblems. -/
structure Plan (H : Home D) (ss : List (Scale G)) (s : Serial J)
    (Q : J → Job D I) (l : J → ℕ) where
  B : ∀ i, Branch H ss (Q i) (l i)
  good : ∀ i, Prepared H ss s Q l i (fun j _ => B j) (B i)
  order : Serial (J × ℕ)
  before : s.Ordered (fun _ u => u.unpair.1) order

theorem plan_exists (s : Serial J) (Q : J → Job D I) (l : J → ℕ) (h : ∀ i, Plays H ss (Q i)) :
    Nonempty (Plan H ss s Q l) := by
  obtain ⟨B,hB⟩ := s.fill (A := fun i => Branch H ss (Q i) (l i))
    (Prepared H ss s Q l) (fun i P _ => prepare i (h i) P)
  obtain ⟨t,ht⟩ := s.numbering (fun _ u => u.unpair.1)
  exact ⟨B,hB,t,ht⟩

end Merge

end Sys
end SolvableHyperfinite
end
end

/- Source module SolvableProof.Responses -/
section
set_option maxHeartbeats 1200000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  [MeasurableConstSMul G X]

namespace Sys

namespace Merge
open Home
variable {D : Sys G X} {x y z : X} {p q n m d b c : ℕ} {g : G}
variable [Countable G] [MeasurableEq X] {H : Home D}
variable {I J : Type}
variable {s : Serial J} {l : J → ℕ} {Q : J → Job D I} {ss : List (Scale G)}
  {i j : J} {u v : ℕ}
variable {P : Plan H ss s Q l}

def Plan.jobs (P : Plan H ss s Q l) (a : J × ℕ) : Job D I := (P.B a.1).task a.2

structure Responses (P : Plan H ss s Q l) (b : ℕ) where
  Y : ∀ a, Answer (P.jobs a) b
  control : ∀ a, (Y a).Control H
  covers : ∀ a, (Y a).Covers
  sep : ∀ a, (Y a).Separates (fun x g y =>
    (ss = [] → D.Move ((P.B a.1).N a.2.unpair.1) x g y) ∧
    requests P.order a H (l a.1) (Q := P.jobs) (fun j _ => Y j) x g y)
  cost : ss = [] → ∀ a, (Y a).Budget ((P.B a.1).cap a.2)

theorem responses_nil (P : Plan H [] s Q l) : Nonempty (Responses P 1) := by
  have h (a : J × ℕ) : ∃ Y : Answer (P.jobs a) 1,
      Y.Budget ((P.B a.1).cap a.2) ∧ Y.Covers ∧
      Y.Separates (D.Move ((P.B a.1).N a.2.unpair.1)) :=
    (P.B a.1).next a.2
  choose Y hY using h
  refine ⟨Y,?_,fun a => (hY a).2.1,?_,fun _ a => (hY a).1⟩
  · intro a
    exact Answer.controlled (H := H) (Q := Q a.1) (m := (P.B a.1).home)
      (C := ((P.B a.1).letters a.2.unpair.1)^(l a.1))
      (L := (P.B a.1).limit a.2) (t := (P.B a.1).inner a.2.unpair.1)
      (u := a.2.unpair.2) ((P.B a.1).ok_limit _) (hY a).1
  · intro a i j x g y hx hy h hg he
    exact (hY a).2.2 _ _ hx hy (h.1 rfl) hg he

theorem responses_cons [Finite I] {S : Scale G} (P : Plan H (S :: ss) s Q l)
    (ih : Simultaneous H ss) : Nonempty (Responses P (2*2^ss.length)) := by
  obtain ⟨Y,hY⟩ := eliminate ih P.order P.jobs (fun a => l a.1)
    (fun a => (P.B a.1).cap a.2) (fun a => (P.B a.1).next _)
  exact ⟨Y, fun a => (hY a).1,fun a => (hY a).2.1,
    fun a i j _ _ _ hx hy h hg he => (hY a).2.2 _ _ hx hy h.2 hg he, by simp⟩

namespace Responses

variable (V : Responses P b)

def piece (i : J) (r : I) : Layer D (b*(Q i).count r) :=
  Layer.paste (P.B i).tag.adm.bm (fun u => (V.Y (i,u)).layer r)

theorem piece_dom (i : J) (r : I) : (V.piece i r).F.dom x ↔
    ((V.Y (i,(P.B i).tag x)).layer r).F.dom x :=
  Layer.paste_dom (D := D) (n := b*(Q i).count r) (P.B i).tag.adm.bm (fun u => (V.Y (i,u)).layer r)

def out (i : J) : Answer (Q i) b where
  layer := V.piece i
  here r x h := ((V.Y (i,(P.B i).tag x)).here r ((V.piece_dom i r).mp h)).1
  area r x _ _ h := ((V.Y (i,(P.B i).tag x)).area r h.2).1
  keep r x _ _ h := ((V.Y (i,(P.B i).tag x)).keep r h.2).1

theorem out_control (i : J) : (V.out i).Control H := by
  intro r
  apply Layer.paste_control (H := H) (n := b*(Q i).count r) (P.B i).tag.adm.bm (fun u => (V.Y (i,u)).layer r)
  · intro p x
    obtain ⟨n,hn⟩ := (P.B i).tag.adm.bounded p x
    exact ⟨n,fun y h => hn y h.2⟩
  · exact fun u => V.control (i,u) r

theorem out_covers (i : J) : (V.out i).Covers := by
  apply (Small.count (fun u => V.covers (i,u))).sub
  rintro x ⟨hx,hn⟩
  refine ⟨(P.B i).tag x,((P.B i).task_dom x).mpr hx,?_⟩
  exact fun ⟨r,h⟩ => hn ⟨r,(V.piece_dom i r).mpr h⟩

theorem use (e : (V.out i).Uses x g y) :
    (V.Y (i,(P.B i).tag x)).Uses x g y ∧ H.row (P.B i).home x y ∧
      g ∈ (P.B i).limit ((P.B i).tag x) := by
  obtain ⟨r,hr⟩ := e
  exact ⟨⟨r,hr.2⟩,((V.Y (i,(P.B i).tag x)).area r hr.2).2,
    ((V.Y (i,(P.B i).tag x)).keep r hr.2).2⟩

end Responses

end Merge

end Sys
end SolvableHyperfinite
end
end

/- Source module SolvableProof.Substitution -/
section
set_option maxHeartbeats 1200000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  [MeasurableConstSMul G X]

namespace Sys

namespace Merge
open Home
variable {D : Sys G X} {x y z : X} {p q n m d b c : ℕ} {g : G}
variable [Countable G] [MeasurableEq X] {H : Home D}
variable {I J : Type}
variable {s : Serial J} {l : J → ℕ} {Q : J → Job D I} {ss : List (Scale G)}
  {i j : J} {u v : ℕ}
variable {P : Plan H ss s Q l}

namespace Responses
variable (V : Responses P b)

def step (i : J) := includeMoves H (l i)
  (earlier s i (Q := Q) (fun j _ => V.out j))

def innerStep (i : J) (u : ℕ) := includeMoves H (l i)
  (earlier P.order (i,u) (Q := P.jobs) (fun j _ => V.Y j))

def known (i : J) (u : ℕ) : Trace G X :=
  fun x g y => g ∈ (P.B i).letters u.unpair.1 ∧
    (ss = [] → D.Move ((P.B i).den u.unpair.1) x g y) ∧ V.innerStep i u x g y

theorem stays (e : V.step i x g y) : H.row (P.B i).home x y := by
  rcases e with e|⟨j,hj,h⟩
  · exact H.mono (P.good i).base e.2
  · exact H.mono ((P.good i).past j hj) (V.use h).2.1

theorem lift_step (h : H.row (P.B i).home x y) (e : V.step i y g z) :
    V.known i ((P.B i).tag x) y g z := by
  rcases e with e|⟨j,hj,hg⟩
  · exact ⟨(P.good i).disk _ e.1.disk,fun _ => e.1.front.mono ((P.good i).first _),Or.inl e⟩
  · obtain ⟨hu,_,hl⟩ := V.use hg
    have hb : (P.B j).tag y ≤ ((P.B i).tag x).unpair.1 := by
      rw [(P.B i).expand]
      exact (P.good i).upper j hj h
    have ht := P.before.1 i ((P.B i).tag x) j ((P.B j).tag y) hj hb
    exact ⟨(P.good i).lists j hj _ _ hb hl, fun he =>
      (V.cost he (j,(P.B j).tag y) hu).mono ((P.good i).costs j hj _ _ hb),
      Or.inr ⟨_,ht,hu⟩⟩

theorem separates (i : J) : (V.out i).Separates
    (requests s i H (l i) (Q := Q) (fun j _ => V.out j)) := by
  intro a j x g y hx hy h hg he
  change Walk (V.step i) (l i) x g y at h
  have hz := h.inside (R := H.row (P.B i).home) (fun _ _ _ e => V.stays e)
  have hxy := (P.B i).tag.same hz
  have h' : Walk (V.known i ((P.B i).tag x)) (l i) x g y :=
    h.change fun _ _ _ _ _ _ k e =>
      V.lift_step (k.inside (R := H.row (P.B i).home) (fun _ _ _ a => V.stays a)) e
  have hl : g ∈ ((P.B i).letters ((P.B i).tag x).unpair.1)^(l i) :=
    h'.labels fun _ _ _ e => e.1
  have hc : ss = [] → D.Move ((P.B i).N ((P.B i).tag x).unpair.1) x g y :=
    fun e => (P.B i).cost e _ (P := V.known i ((P.B i).tag x))
      (fun _ _ _ a => ⟨a.1,a.2.1 e⟩) h'
  have hr : Walk (V.innerStep i ((P.B i).tag x)) (l i) x g y :=
    h'.map fun _ _ _ e => e.2.2
  have ha : (((V.Y (i,(P.B i).tag x)).layer a).F.atI j).dom x := hx.2
  have hb : (((V.Y (i,(P.B i).tag y)).layer a).F.atI j).dom y := hy.2
  rw [← hxy] at hb
  exact ⟨hxy,V.sep (i,(P.B i).tag x) a j ha hb ⟨hc,hr⟩ ⟨hg,hl⟩ ⟨he,hz⟩⟩

theorem success : Success s H Q l V.out :=
  fun i => ⟨V.out_control i,V.out_covers i,V.separates i⟩

end Responses

theorem simultaneous (H : Home D) (ss : List (Scale G)) :
    Simultaneous H ss := by
  induction ss with
  | nil =>
    intro I J _ s Q l h
    obtain ⟨P⟩ := plan_exists s Q l h
    obtain ⟨V⟩ := responses_nil P
    exact ⟨V.out,V.success⟩
  | cons S ss ih =>
    intro I J _ s Q l h
    obtain ⟨P⟩ := plan_exists s Q l h
    obtain ⟨V⟩ := responses_cons P ih
    rw [List.length_cons,pow_succ']
    exact ⟨V.out,V.success⟩

end Merge

end Sys
end SolvableHyperfinite
end
end

/- Source module SolvableProof.Merger -/
section
set_option maxHeartbeats 1200000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  [MeasurableConstSMul G X]

namespace Sys

namespace Merge
open Home
variable {D : Sys G X} {x y z : X} {p q n m d b c : ℕ} {g : G}
variable [Countable G] [MeasurableEq X] {H : Home D}
variable {I J : Type}

/-- Sufficient path length for the multiplication of tests in the
division construction. -/
def size (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => (2*k+2)*(size k n+1)+1+(2*k+2)*(size k n+1)

def length (k n : ℕ) := n+(4*k+4)*(size k n+1)

variable {R : ℕ → Test D.toAmbient} {F : ℕ → Batch D.toAmbient n}

theorem cap_le (hm : Monotone R) (hf : ∀ m, (F m).test ≤ R (m+1)) (H : Home D)
    (m : ℕ) : H.cap (k := fun _ => n) F m ≤ (H.step (R m) m).power (size n m) := by
  induction m with
  | zero =>
    intro x y e
    change x = y at e
    rw [e]
    exact (Test.power _ _).self _
  | succ m ih =>
    have h := step_mono H (hm (Nat.le_succ m)) (Nat.le_succ m)
    have h₁ := le_trans ih (Test.power_le h (Nat.le_succ (size n m)))
    have h₂ : H.ball m ≤ (H.step (R (m+1)) (m+1)).power (size n m+1) :=
      le_trans (Test.left _ _) (le_trans h (Test.le_power _ (by omega)))
    have h₃ : (F m).test ≤ (H.step (R (m+1)) (m+1)).power 1 :=
      le_trans (hf m) (le_trans (Test.right _ _) (Test.le_power _ le_rfl))
    rw [Home.cap,size]
    exact Test.via_power (Test.power_power (Test.sum_le h₂ h₁) _) h₃

theorem target_le (hm : Monotone R) (hf : ∀ m, (F m).test ≤ R (m+1)) (H : Home D)
    (m : ℕ) : H.target (k := fun _ => n) F m ≤ H.travel (R m) (length n m) := by
  have h₁ := le_trans (cap_le hm hf H m) (Test.power_le le_rfl (Nat.le_succ _))
  have h₂ : H.ball m ≤ (H.step (R m) m).power (size n m+1) :=
    le_trans (Test.left _ _) (Test.le_power _ (by omega))
  exact le_trans (Test.power_power (Test.sum_le h₂ h₁) (4*n+4))
    (Test.power_le (H.grow _ (by unfold length; omega)) (by unfold length; omega))

def root (D : Sys G X) {V : X → Prop} (hv : BM V) (c : ℕ) : Job D Unit where
  dom := V
  bm := hv
  count _ := c
  area _ := .full _
  allow _ := Set.univ
  keep _ := Set.univ

/-- Simultaneous separation and the division argument turn a finite
response strategy on an invariant domain into a regular exhaustion. -/
theorem merge {V : X → Prop} (hv : BM V) (hi : D.Inv V)
    {ss : List (Scale G)} (h : Plays H ss (root D hv c)) : D.Small V := by
  let k := 2^ss.length*c
  let Q := fun _ : ℕ => root D hv c
  obtain ⟨Y,hY⟩ := simultaneous H ss Unit ℕ Serial.nat Q (length k) (fun _ => h)
  let F : ℕ → Batch D.toAmbient k := fun m => ((Y m).layer ()).F
  let R := fun m => pool Serial.nat m (Q := Q) fun j _ => Y j
  have hm : Monotone R := by
    intro a b e
    rcases e.eq_or_lt with rfl|e
    · exact le_rfl
    · exact pool_mono (s := Serial.nat) Y e
  have hf (n : ℕ) : (F n).test ≤ R (n+1) := by
    apply Batch.test_le
    intro r x y e
    obtain ⟨g,hg⟩ := ((Y n).layer ()).enough r e
    exact pool_iff.mpr (Or.inr ⟨g,n,Nat.lt_succ_self _,(),hg⟩)
  have hs (n : ℕ) : (F n).Apart (H.target (k := fun _ => k) F n).rel := by
    intro r x y hx hy he
    have ht := target_le hm hf H n he
    obtain ⟨g,hg⟩ := lift_request (s := Serial.nat) (i := n) (Q := Q)
      (Y := fun j _ => Y j) ht
    exact (hY n).2.2 () r hx hy hg (Set.mem_univ _) ((H.target F n).ambient he)
  obtain ⟨P,_,hp,hp',hb⟩ := (Small.count fun m => (hY m).2.1).hull
  have hc : D.Small (fun x => V x ∧ ¬P x) := by
    apply H.divide_control (k := fun _ => k) F (fun n => (hY n).1 ()) hs
    intro x hx y e
    refine ⟨0,?_⟩
    intro n _
    by_contra hn
    apply hp.neg e hx.2
    exact hb _ ⟨n,hi e hx.1,by rintro ⟨⟨⟩,hy⟩; exact hn hy⟩
  exact (hp'.or hc).sub fun x hx => or_iff_not_imp_left.mpr fun h => ⟨hx,h⟩

end Merge

end Sys
end SolvableHyperfinite
end
end

/- Source module SolvableProof.Ready -/
section
set_option maxHeartbeats 1500000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise IsMulCommutative
universe u v
variable {Γ G J : Type u} {X : Type v} [Group Γ] [Group G] [Group J]
  [MulAction Γ X] [MeasurableSpace X] [MeasurableConstSMul Γ X]
  {D : Sys Γ X} {H : Sys.Home D} {V : X → Prop}
  {π : Γ →* J} {φ : Γ →* G} {ρ : G →* J} {m n : ℕ}

namespace Charts
open Sys Sys.Merge
variable [Countable Γ] [MeasurableEq X] {I : Type} {Q : Job D I}

def marks (π : Γ →* J) (Q : Job D I) : Set (Subgroup J) :=
  {K | ∃ x, Q.dom x ∧ (D.K x).map π = K}

def Permitted (π : Γ →* J) (Q : Job D I) (P : I → Finset J) :=
  ∀ i, ∀ k ∈ P i, ∃ g ∈ Q.allow i, π g = k

def Keeps (π : Γ →* J) (Q : Job D I) (R : I → Finset J) :=
  ∀ i, ∀ v ∈ R i, ∀ w ∈ R i, ∀ g, π g = w⁻¹*v → g ∈ Q.keep i

def Ready (π : Γ →* J) (Q : Job D I) :=
  ∃ c : I → ℕ, (∀ i, Q.count i = 2*c i) ∧
    ∀ P, Permitted π Q P → ∃ R, Keeps π Q R ∧ Nonempty (Chart c P R (marks π Q))

def Request (π : Γ →* J) (Q : Job D I) (C : Set Γ) (P : I → Finset J) :=
  ∀ i k, k ∈ P i ↔ ∃ g ∈ Q.allow i ∩ C, π g = k

theorem request {C : Set Γ} (hc : (π '' C).Finite) (Q : Job D I) :
    ∃ P, Request π Q C P ∧ Permitted π Q P := by
  have h (i) : (π '' (Q.allow i ∩ C)).Finite := hc.subset (Set.image_mono Set.inter_subset_right)
  refine ⟨fun i => (h i).toFinset,fun i _ => (h i).mem_toFinset,?_⟩
  intro i k hk
  obtain ⟨g,hg,e⟩ := (h i).mem_toFinset.mp hk
  exact ⟨g,hg.1,e⟩

theorem first_ready (D : Sys Γ X) {V : X → Prop} (hv : BM V)
    (he : ∀ g, π g = 1) : Ready π (root D hv 2) := by
  refine ⟨fun _ => 1,fun _ => rfl,fun P hp => ⟨fun _ => {1},
    fun _ _ _ _ _ _ _ => Set.mem_univ _,?_⟩⟩
  refine ⟨{1},by simp,by simp,?_⟩
  intro q _
  let j : Piece J q := ⟨fun _ => True,fun _ => 1,reads_const _ _ _,reads_const _ _ _⟩
  refine ⟨fun _ _ => j,fun _ => ⟨(),0,trivial⟩,fun _ _ _ _ => Finset.mem_singleton_self 1,?_⟩
  intro i _ _ _ z _ k _ _ hk
  obtain ⟨g,_,rfl⟩ := hp i k hk
  rw [he,mul_one]

variable [Countable G] [Countable J] [IsMulCommutative ρ.ker]
  {L : ProperIntegerLength G} {P R : I → Finset J} {c : I → ℕ}
  {M : Set (Subgroup J)} {C : Set Γ} {t : H.Tag m} {u : ℕ}

theorem cost_bound {B C : Finset J} (W : Layout ρ L B C n)
    {a b : G} {v w : J} (ha : a ∈ W.D) (hb : b ∈ W.D) (hv : v ∈ W.U) (hw : w ∈ W.U) :
    Span ρ.ker L (W.m + 2*(W.r+2*W.m)) ((b*W.σ w)⁻¹*(a*W.σ v)) ∧
    ρ ((b*W.σ w)⁻¹*(a*W.σ v)) = w⁻¹*v := by
  have h₁ : ρ a = 1 := band_le ha
  have h₂ : ρ b = 1 := band_le hb
  refine ⟨?_,by simp [W.σ.projects,h₁,h₂]⟩
  have h : L.len (W.σ w)⁻¹ ≤ W.m := by rw [L.len_inv]; exact W.sites _ hw
  have e := ((Span.short (A := ρ.ker) h).mul
    (Span.horiz (W.D.mul_mem (W.D.inv_mem hb) ha))).mul
    (Span.short (A := ρ.ker) (W.sites _ hv))
  simpa only [mul_inv_rev,mul_assoc] using e

end SolvableHyperfinite.Charts
end
end

/- Source module SolvableProof.Descent -/
section
set_option maxHeartbeats 1500000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise IsMulCommutative
universe u v
variable {Γ G J : Type u} {X : Type v} [Group Γ] [Group G] [Group J]
  [MulAction Γ X] [MeasurableSpace X] [MeasurableConstSMul Γ X]
  {D : Sys Γ X} {H : Sys.Home D} {V : X → Prop}
  {π : Γ →* J} {φ : Γ →* G} {ρ : G →* J} {m n : ℕ}

namespace Charts
open Sys Sys.Merge
variable [Countable Γ] [MeasurableEq X] {I : Type} {Q : Job D I}

variable [Countable G] [Countable J] [IsMulCommutative ρ.ker]
  {L : ProperIntegerLength G} {P R : I → Finset J} {c : I → ℕ}
  {C : Set Γ} {t : H.Tag m} {u : ℕ} [Finite I]

theorem child_ready
    (hc : ∀ i, Q.count i = 2*c i) (hp : Request (ρ.comp φ) Q C P)
    (hr : Keeps (ρ.comp φ) Q R)
    (Z : Focus c P R (marks (ρ.comp φ) Q)) (W : Layout ρ L Z.B Z.C n)
    (hspan : ∀ g ∈ C, Span ρ.ker L n (φ g))
    (hk : ∀ x, Q.dom x → t x = u → Returns ρ L n Z.C ((D.K x).map φ)) :
    ∃ B, (scale φ ρ.ker L).ok B ∧ ∃ d,
      Ready φ ((Q.refine H m C B t u).add d) := by
  let b := W.m + 2*(W.r+2*W.m)
  let B : Set Γ := {g | Span ρ.ker L b (φ g)}
  refine ⟨B,⟨b,fun _ h => h⟩,2*Grid.size W.D,Focus.childCounts c (Grid.size W.D),?_,?_⟩
  · rintro (_|i)
    · rfl
    · exact hc i
  intro P' hP'
  have hp' (i) (g) (hg : g ∈ P' (some i)) : ρ g ∈ P i ∧ Span ρ.ker L n g := by
    obtain ⟨a,ha,rfl⟩ := hP' _ _ hg
    exact ⟨(hp i _).mpr ⟨a,ha,rfl⟩,hspan _ ha.2⟩
  let Q' := (Q.refine H m C B t u).add (2*Grid.size W.D)
  have hs (K) (hK : K ∈ marks φ Q') :
      K.map ρ ∈ marks (ρ.comp φ) Q ∧ Returns ρ L n Z.C K := by
    obtain ⟨x,hx,rfl⟩ := hK
    exact ⟨⟨x,hx.1,(Subgroup.map_map _ _ _).symm⟩,hk x hx.1 hx.2⟩
  obtain ⟨V,Y,hV,hnext⟩ := Z.combine W hs hp'
  refine ⟨Z.childReps W V Y,?_,hnext⟩
  rintro (_|i) v hv w hw g e
  · trivial
  change v ∈ V * (R i).image W.σ at hv
  change w ∈ V * (R i).image W.σ at hw
  obtain ⟨a,ha,v',hv',rfl⟩ := Finset.mem_mul.mp hv
  obtain ⟨a',ha',w',hw',rfl⟩ := Finset.mem_mul.mp hw
  obtain ⟨v,hvv,rfl⟩ := Finset.mem_image.mp hv'
  obtain ⟨w,hww,rfl⟩ := Finset.mem_image.mp hw'
  obtain ⟨hb,he⟩ := cost_bound W (hV _ ha) (hV _ ha')
    (W.mem_U (Z.sub' (Z.sub (Z.mem i hvv)))) (W.mem_U (Z.sub' (Z.sub (Z.mem i hww))))
  refine ⟨hr i _ hvv _ hww g ?_,?_⟩
  · exact (congrArg ρ e).trans he
  · change Span ρ.ker L b (φ g)
    rw [e]
    exact hb

theorem descent (hQ : Ready (ρ.comp φ) Q) (hρ : Function.Surjective ρ)
    (hL : H.Lists Q.dom (ρ.comp φ)) (L : ProperIntegerLength G)
    (m : ℕ) (C : Set Γ) (hC : (scale φ ρ.ker L).ok C) :
    ∃ t : H.Tag m, ∀ u : ℕ, ∃ B, (scale φ ρ.ker L).ok B ∧ ∃ d,
      Ready φ ((Q.refine H m C B t u).add d) := by
  obtain ⟨P,hp,hP⟩ := request (Span.finite_image hC) Q
  obtain ⟨c,hc,h⟩ := hQ
  obtain ⟨R,hr,⟨b⟩⟩ := h P hP
  obtain ⟨Z⟩ := focus b
  obtain ⟨t,ht⟩ := hL.tag Q.bm m L Z.C
  obtain ⟨n,hn⟩ := hC
  refine ⟨t,fun u => ?_⟩
  obtain ⟨W⟩ := layout hρ L Z.B Z.C (n+u)
  apply child_ready hc hp hr Z W
  · exact fun _ hg => (hn _ hg).mono (Nat.le_add_right _ _)
  · exact fun x hx he => ht x hx _ (by omega)

end SolvableHyperfinite.Charts
end
end

/- Source module SolvableProof.Clock -/
section
set_option maxHeartbeats 950000
noncomputable section

namespace SolvableHyperfinite.Clock
open scoped Classical

variable {X : Type*} [MeasurableSpace X]

/-- The hit test at a position, with a specified last update date. -/
abbrev Field := ℤ → ℕ → ℕ → Prop

def Shift (F H : Field) (e : ℤ) : Prop := ∀ (r : ℤ), H r = F (r+e)
def Fair (F : Field) : Prop :=
  ∀ h b : ℕ, ∃ t > b, ∀ r : ℤ, |r| ≤ (t:ℤ)+5 → F r h t
def BField (F : X → Field) := ∀ r h t, BM (fun x => F x r h t)

/-- Dates at which lower bounds on the accessible radius have been witnessed.
If the history is empty the witness is itself a permitted initial date. -/
structure Access (F H : Field) where
  seen : ℕ → ℕ → Prop
  start : seen 0 0
  test : ∀ {h v r t}, seen h v → |r| ≤ 10*((v:ℤ)+1) → v < t → (F r h t ↔ H r h t)
  grow : ∀ {h v r t}, seen h v → |r| ≤ 10*((v:ℤ)+1) → v < t → F r h t →
    seen t t ∧ seen h t

def after (F : Field) (r : ℤ) (h b : ℕ) :=
  first fun t => b < t ∧ F r h t

def date (F : Field) (r : ℤ) (h : ℕ) : ℕ → ℕ
  | 0 => h
  | k+1 => after F r (date F r h k) (date F r h k)

def Vertex (F : Field) (j : ℤ) (h : ℕ) :=
  ∃ k, date F j h (k+1) ≠ date F (j+1) h (k+1)

def shared (F : Field) (j : ℤ) (h : ℕ) :=
  first fun k => date F j h (k+1) ≠ date F (j+1) h (k+1)

def prior (F : Field) (j : ℤ) (h : ℕ) :=
  date F j h (shared F j h)

def tick (F : Field) (j : ℤ) (h : ℕ) :=
  min (after F j h h) (after F (j+1) h h)

def orient (F : Field) (j : ℤ) (h : ℕ) : Bool :=
  decide (after F j h h < after F (j+1) h h)

variable {F H : Field} {e r j : ℤ} {h k b t n : ℕ}

theorem Fair.exists_after (hf : Fair F) (r : ℤ) (h b : ℕ) :
    ∃ t, b < t ∧ F r h t := by
  obtain ⟨t,ht,hb⟩ := hf h (b+r.natAbs)
  exact ⟨t,by omega,hb r (by rw [abs_le]; omega)⟩

theorem Fair.hit (hf : Fair F) (r : ℤ) (h b : ℕ) :
    b < after F r h b ∧ F r h (after F r h b) :=
  first_spec (hf.exists_after r h b)

theorem after_le (ht : b < t) (hx : F r h t) : after F r h b ≤ t :=
  first_le (p := fun s => b < s ∧ F r h s) ⟨ht,hx⟩

theorem after_existing (hf : Fair F) (hl : h ≤ b) (hu : b < after F r h h) :
    after F r h b = after F r h h := by
  have hb := hf.hit r h b
  exact le_antisymm (after_le hu (hf.hit r h h).2) (after_le (by omega) hb.2)

theorem Fair.incr (hf : Fair F) (r : ℤ) (h : ℕ) : StrictMono (date F r h) :=
  strictMono_nat_of_lt_succ fun k => (hf.hit _ _ _).1

theorem Fair.lower (hf : Fair F) (r : ℤ) (h k : ℕ) : h+k ≤ date F r h k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hf.incr r h (Nat.lt_succ_self k)))

theorem date_add (F : Field) (r : ℤ) (h i k : ℕ) :
    date F r h (i+k) = date F r (date F r h i) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ, date, ih]; rfl

theorem shared_eq (hk : k ≤ shared F j h) : date F j h k = date F (j+1) h k := by
  cases k with
  | zero => rfl
  | succ k => exact not_ne_iff.mp (first_min
      (p := fun n => date F j h (n+1) ≠ date F (j+1) h (n+1)) hk)

theorem Vertex.diff (hv : Vertex F j h) :
    after F j (prior F j h) (prior F j h) ≠ after F (j+1) (prior F j h) (prior F j h) := by
  have he : date F j h (shared F j h+1) ≠ date F (j+1) h (shared F j h+1) := first_spec hv
  simp only [date, ← shared_eq (F := F) (j := j) (h := h) le_rfl] at he
  exact he

theorem Vertex.suffix (hv : Vertex F j h) (hk : k ≤ shared F j h) :
    Vertex F j (date F j h k) ∧
    shared F j (date F j h k) = shared F j h-k ∧
    prior F j (date F j h k) = prior F j h := by
  let m := shared F j h-k
  have he (n : ℕ) :
      date F j (date F j h k) n ≠ date F (j+1) (date F j h k) n ↔
      date F j h (k+n) ≠ date F (j+1) h (k+n) := by
    rw [date_add, date_add F (j+1),shared_eq hk]
  have hd := (he (m+1)).mpr (by
    rw [show k+(m+1) = shared F j h+1 by unfold m; omega]
    exact first_spec hv)
  have hm : shared F j (date F j h k) = m := by
    refine le_antisymm (first_le
      (p := fun n => date F j (date F j h k) (n+1) ≠ date F (j+1) (date F j h k) (n+1)) hd) ?_
    by_contra! hl
    have hz : date F j (date F j h k) (shared F j (date F j h k)+1) ≠
        date F (j+1) (date F j h k) (shared F j (date F j h k)+1) :=
      first_spec (p := fun n => date F j (date F j h k) (n+1) ≠
        date F (j+1) (date F j h k) (n+1)) ⟨m,hd⟩
    exact (he _).mp hz (shared_eq (by unfold m at hl; omega))
  refine ⟨⟨m,hd⟩,hm,?_⟩
  unfold prior
  rw [hm,← date_add,show k+m = shared F j h by unfold m; omega]

theorem Shift.swap (hs : Shift F H e) : Shift H F (-e) := by
  intro r
  rw [hs,show r+-e+e = r by omega]

theorem Shift.after (hs : Shift F H e) (r h b) :
    Clock.after H r h b = Clock.after F (r+e) h b := by unfold Clock.after; rw [hs r]

theorem Shift.date (hs : Shift F H e) (r h k) :
    Clock.date H r h k = Clock.date F (r+e) h k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Clock.date,ih,hs.after]

theorem Shift.shared_date (hs : Shift F H e) (he : e = 1 ∨ e = -1)
    (hk : shared F 0 0 ≤ shared H 0 0) :
    ∃ r : ℤ, (r = 0 ∨ r = 1) ∧ (r+e = 0 ∨ r+e = 1) ∧
      ∀ n, n ≤ shared F 0 0 → Clock.date F 0 0 n = Clock.date H 0 0 n := by
  rcases he with rfl|rfl
  · refine ⟨0,Or.inl rfl,Or.inr rfl,fun n hn => ?_⟩
    rw [hs.date,shared_eq hn]
  · refine ⟨1,Or.inr rfl,Or.inl rfl,fun n hn => ?_⟩
    rw [shared_eq (hn.trans hk),hs.date]
    norm_num

end SolvableHyperfinite.Clock
end
end

/- Source module SolvableProof.ClockAccess -/
section
set_option maxHeartbeats 950000
noncomputable section

namespace SolvableHyperfinite.Clock
open scoped Classical

variable {X : Type*} [MeasurableSpace X]

variable {F H : Field} {h v b k : ℕ} {r j : ℤ}

/-- An entire suffix with the indicated history can be compared. -/
structure Tracks (A : Access F H) (r : ℤ) (h : ℕ) (k : ℕ) : Prop where
  eq : date F r h k = date H r h k
  used : A.seen (date F r h k) (date F r h k)

theorem Access.future (A : Access F H) (hv : A.seen h v)
    (hr : |r| ≤ 10*((v:ℤ)+1)) (hb : v ≤ b) :
    after F r h b = after H r h b := by
  apply congrArg first
  funext t
  exact propext (and_congr_right (fun ht => A.test hv hr (lt_of_le_of_lt hb ht)))

theorem Access.tracks (A : Access F H) (hf : Fair F) (hv : A.seen h h)
    (hr : |r| ≤ 10*((h:ℤ)+1)) (k : ℕ) : Tracks A r h k := by
  induction k with
  | zero => exact ⟨rfl,hv⟩
  | succ k ih =>
    have ht := hf.hit r (date F r h k) (date F r h k)
    have hl := hf.lower r h k
    have hr' : |r| ≤ 10*((date F r h k:ℤ)+1) := by omega
    refine ⟨?_,(A.grow ih.used hr' ht.1 ht.2).1⟩
    simp only [date, ← ih.eq]
    exact A.future ih.used hr' le_rfl

structure Compare (A : Access F H) (j : ℤ) (h : ℕ) : Prop where
  vert : Vertex F j h ↔ Vertex H j h
  len : shared F j h = shared H j h
  last : prior F j h = prior H j h
  seen : A.seen (prior F j h) (prior F j h)
  dir : orient F j (prior F j h) = orient H j (prior H j h)
  whenEq : tick F j (prior F j h) = tick H j (prior H j h)

theorem Access.compare (A : Access F H) (hf : Fair F) (hv : A.seen h h)
    (hr : |j|+1 ≤ 10*((h:ℤ)+1)) : Compare A j h := by
  have hl := A.tracks hf hv (r := j) (by omega)
  have hu := A.tracks hf hv (r := j+1) (by have := abs_le.mp (show |j| ≤ 10*((h:ℤ)+1)-1 by omega); rw [abs_le]; omega)
  have hd : (fun k => date F j h (k+1) ≠ date F (j+1) h (k+1)) =
      (fun k => date H j h (k+1) ≠ date H (j+1) h (k+1)) := by
    funext k
    rw [(hl _).eq,(hu _).eq]
  have hk : shared F j h = shared H j h := congrArg first hd
  have he : prior F j h = prior H j h := by unfold prior; rw [(hl _).eq,hk]
  have hs : A.seen (prior F j h) (prior F j h) := (hl (shared F j h)).used
  have hb : h + shared F j h ≤ prior F j h := hf.lower _ _ _
  have ha := A.future (r := j) (v := prior F j h) hs (by omega) le_rfl
  have hc := A.future (r := j+1) (v := prior F j h) hs
    (by have := abs_le.mp (show |j| ≤ 10*((h:ℤ)+1)-1 by omega); rw [abs_le]; omega) le_rfl
  exact ⟨iff_of_eq (congrArg Exists hd),hk,he,hs,by unfold orient; rw [← he,ha,hc],
    by unfold tick; rw [← he,ha,hc]⟩

end SolvableHyperfinite.Clock
end
end

/- Source module SolvableProof.ClockMark -/
section
set_option maxHeartbeats 950000
noncomputable section

namespace SolvableHyperfinite.Clock
open scoped Classical

variable {X : Type*} [MeasurableSpace X]

/-- Use a separate bit for infinite runs, then the parity of a finite run. -/
def mark (g : ℕ → Prop) : Bool × Bool :=
  (decide (∀ n, g n),decide (first (fun n => ¬ g n) % 2 = 0))

theorem mark_all {g h : ℕ → Prop} (e : mark g = mark h) : (∀ n, g n) ↔ (∀ n, h n) := by
  simpa only [mark, decide_eq_decide] using congrArg Prod.fst e

theorem mark_skip {g h : ℕ → Prop} (e : mark g = mark h) (hg : g 0)
    (hs : ∀ n, g (n+1) ↔ h n) : ∀ n, g n := by
  by_contra hn
  have hm := mt (mark_all e).mpr hn
  push Not at hn hm
  have hk : first (fun n => ¬g n) = first (fun n => ¬h n) + 1 := by
    apply le_antisymm
    · exact first_le (p := fun n => ¬g n) (mt (hs _).mp (first_spec hm))
    · have ht := first_spec hn
      cases ha : first (fun n => ¬g n) with
      | zero => rw [ha] at ht; contradiction
      | succ n =>
        rw [ha] at ht
        exact Nat.succ_le_succ (first_le (p := fun i => ¬h i) (mt (hs n).mpr ht))
  simp only [mark,Prod.mk.injEq,decide_eq_decide] at e
  have := e.2
  omega

theorem mark_meas {g : X → ℕ → Prop} (hg : ∀ n, BM fun x => g x n) :
    Measurable (fun x => mark (g x)) := by
  have hf : Measurable (fun x => first (fun n => ¬g x n)) :=
    first_meas (r := fun x n => ¬g x n) fun i => (hg i).neg
  exact (BM.all hg).bool.prodMk (BM.test hf (fun n => n % 2 = 0)).bool

variable {F : X → Field}

theorem BField.after (hf : BField F) (r h b) : Measurable (fun x => Clock.after (F x) r h b) :=
  first_meas fun _ => (BM.const _).conj (hf _ _ _)

theorem BField.after₂ (hf : BField F) (r) {h b : X → ℕ} (hh : Measurable h) (hb : Measurable b) :
    Measurable (fun x => Clock.after (F x) r (h x) (b x)) :=
  pick_meas (g := fun x a => Clock.after (F x) r a.1 a.2) (hh.prodMk hb)
    fun _ => hf.after _ _ _

theorem BField.date (hf : BField F) (r h k) : Measurable (fun x => Clock.date (F x) r h k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih => exact hf.after₂ r ih ih

theorem BField.vertex (hf : BField F) (r h) : BM (fun x => Vertex (F x) r h) :=
  BM.ex fun _ => (BM.eq (hf.date _ _ _) (hf.date _ _ _)).neg

theorem BField.shared (hf : BField F) (r h) : Measurable (fun x => Clock.shared (F x) r h) :=
  first_meas fun _ => (BM.eq (hf.date _ _ _) (hf.date _ _ _)).neg

theorem BField.prior (hf : BField F) (r h) : Measurable (fun x => Clock.prior (F x) r h) :=
  pick_meas (g := fun x n => Clock.date (F x) r h n) (hf.shared r h) fun _ => hf.date _ _ _

theorem BField.tick (hf : BField F) (r) {h : X → ℕ} (hh : Measurable h) :
    Measurable (fun x => Clock.tick (F x) r (h x)) :=
  count_map₂ (hf.after₂ _ hh hh) (hf.after₂ _ hh hh) min

theorem BField.orient (hf : BField F) (r) {h : X → ℕ} (hh : Measurable h) :
    Measurable (fun x => Clock.orient (F x) r (h x)) :=
  (BM.test₂ (hf.after₂ _ hh hh) (hf.after₂ _ hh hh) (· < ·)).bool

end SolvableHyperfinite.Clock
end
end

/- Source module SolvableProof.ClockFlat -/
section
set_option maxHeartbeats 950000
noncomputable section

namespace SolvableHyperfinite.Clock
open scoped Classical

variable {X : Type*} [MeasurableSpace X]

def Past (g : ℕ → Prop) (n : ℕ) := ∀ i < n, g i

theorem past_congr {g t : ℕ → Prop} (h : ∀ n, Past g n → (g n ↔ t n)) (n : ℕ) :
    Past g n ↔ Past t n := by
  induction n with
  | zero => simp [Past]
  | succ n ih =>
    have he (a : ℕ → Prop) : Past a (n+1) ↔ Past a n ∧ a n := by
      simp only [Past,Nat.forall_lt_succ_right]
    rw [he,he,← ih]
    exact and_congr_right (h n)

theorem mark_congr {g t : ℕ → Prop} (h : ∀ n, Past g n → (g n ↔ t n)) :
    mark g = mark t := by
  have he : (∀ n, g n) ↔ (∀ n, t n) :=
    ⟨fun hg n => (h n fun _ _ => hg _).mp (hg _),fun ht n =>
      (h n ((past_congr h n).mpr fun _ _ => ht _)).mpr (ht _)⟩
  have hl : first (fun n => ¬g n) = first (fun n => ¬t n) := by
    by_cases hg : ∀ n, g n
    · have ht := he.mp hg
      simp [first,hg,ht]
    · have ht := mt he.mpr hg
      push Not at ht hg
      have hp (p : ℕ → Prop) : Past p (first fun n => ¬p n) :=
        fun _ hi => not_not.mp (first_min (p := fun n => ¬p n) hi)
      exact le_antisymm
        (first_le (p := fun n => ¬g n) (mt (h _ ((past_congr h _).mpr (hp t))).mp
          (first_spec ht)))
        (first_le (p := fun n => ¬t n) (mt (h _ (hp g)).mpr (first_spec hg)))
  simp only [mark,hl,he]

def pos (e : ℤ) (n : ℕ) := (n:ℤ)*e
theorem pos_next (e : ℤ) (n : ℕ) : pos e (n+1) = pos e n + e := by simp [pos,add_mul]
theorem pos_bound {e : ℤ} (he : e = 1 ∨ e = -1) (n : ℕ) : |pos e n| = (n:ℤ) := by
  rcases he with rfl|rfl <;> simp [pos]

/-- The equal-count run keeps the initial history fixed. -/
def hitPair (F : Field) (j : ℤ) (h t : ℕ) :=
  min (after F j h (t-1)) (after F (j+1) h (t-1))

def single (F : Field) (j : ℤ) (h t : ℕ) :=
  t < hitPair F j h t ∧ after F j h (t-1) ≠ after F (j+1) h (t-1)

def flatTime (F : Field) (e : ℤ) : ℕ → ℕ
  | 0 => tick F 0 (prior F 0 0)
  | n+1 => hitPair F (pos e (n+1)) (prior F 0 0) (flatTime F e n)

def flat (F : Field) (e : ℤ) (n : ℕ) :=
  single F (pos e (n+1)) (prior F 0 0) (flatTime F e n)

variable {F H : Field} {e j : ℤ} {h t v n : ℕ}

theorem Fair.tick_gt (hf : Fair F) (j h) : h < tick F j h :=
  lt_min (hf.hit _ _ _).1 (hf.hit _ _ _).1

theorem flat_long (hf : Fair F) (hp : Past (flat F e) n) : n < flatTime F e n := by
  induction n with
  | zero => exact lt_of_le_of_lt (Nat.zero_le _) (hf.tick_gt _ _)
  | succ n ih =>
    have hs : flatTime F e n < flatTime F e (n+1) := (hp n (by omega)).1
    exact lt_of_le_of_lt (ih fun i hi => hp i (by omega)) hs

theorem flat_finite (hf : Fair F) (he : e = 1 ∨ e = -1) :
    ¬∀ n, flat F e n := by
  intro ha
  obtain ⟨T,hT,hall⟩ := hf (prior F 0 0) (flatTime F e 0)
  have bound (n : ℕ) (hn : n ≤ T) : flatTime F e n < T := by
    induction n with
    | zero => exact hT
    | succ n ih =>
      have hb := ih (by omega)
      have hr := abs_le.mp (le_of_eq (pos_bound he (n+1)))
      have h₁ := after_le (b := flatTime F e n-1) (by omega)
        (hall (pos e (n+1)) (by rw [abs_le]; omega))
      have h₂ := after_le (b := flatTime F e n-1) (by omega)
        (hall (pos e (n+1)+1) (by rw [abs_le]; omega))
      have hne := (ha n).2
      change hitPair F (pos e (n+1)) (prior F 0 0) (flatTime F e n) < T
      unfold hitPair
      omega
  exact (lt_asymm (bound T le_rfl) (flat_long hf (fun _ _ => ha _)))

theorem Access.hit_pair (A : Access F H) (hf : Fair F) (hv : A.seen h v)
    (hr : |j|+1 ≤ 10*((v:ℤ)+1)) (ht : v < t) :
    hitPair F j h t = hitPair H j h t ∧
    (single F j h t ↔ single H j h t) ∧ A.seen h (hitPair F j h t) := by
  have hb : v ≤ t-1 := by omega
  have ha : |j| ≤ 10*((v:ℤ)+1) := by omega
  have hb' : |j+1| ≤ 10*((v:ℤ)+1) := by
    have := abs_le.mp (show |j| ≤ 10*((v:ℤ)+1)-1 by omega)
    rw [abs_le]; omega
  have hl := A.future hv ha hb
  have hu := A.future hv hb' hb
  refine ⟨by unfold hitPair; rw [hl,hu], by unfold single hitPair; rw [hl,hu],?_⟩
  unfold hitPair
  rcases min_choice (after F j h (t-1)) (after F (j+1) h (t-1)) with eq|eq
  · rw [eq]
    exact (A.grow hv ha (lt_of_le_of_lt hb (hf.hit _ _ _).1) (hf.hit _ _ _).2).2
  · rw [eq]
    exact (A.grow hv hb' (lt_of_le_of_lt hb (hf.hit _ _ _).1) (hf.hit _ _ _).2).2

theorem Access.flat_eq (A : Access F H) (hf : Fair F) (he : e = 1 ∨ e = -1) :
    mark (flat F e) = mark (flat H e) := by
  have hc := A.compare hf A.start (j := 0) (by decide)
  have state (n : ℕ) (hp : Past (flat F e) n) :
      flatTime F e n = flatTime H e n ∧ A.seen (prior F 0 0) (flatTime F e n) ∧
      ∃ v, A.seen (prior F 0 0) v ∧ n ≤ v ∧ v < flatTime F e n := by
    induction n with
    | zero =>
      have ht := (A.hit_pair hf hc.seen (j := 0) (by simp; omega)
        (Nat.lt_succ_self _)).2.2
      simp only [hitPair,Nat.add_sub_cancel] at ht
      exact ⟨hc.whenEq,ht,_,hc.seen,Nat.zero_le _,hf.tick_gt _ _⟩
    | succ n ih =>
      obtain ⟨ht,hc',v,hv,hn,hu⟩ := ih fun i hi => hp _ (by omega)
      have hh := A.hit_pair hf hv (j := pos e (n+1)) (by rw [pos_bound he]; omega) hu
      refine ⟨?_,hh.2.2,_,hc',?_,?_⟩
      · simp only [flatTime,← hc.last, ← ht]
        exact hh.1
      · omega
      · exact (hp n (by omega)).1
  apply mark_congr
  intro n hp
  obtain ⟨ht,hc',v,hv,hn,hu⟩ := state n hp
  unfold flat
  rw [← hc.last,← ht]
  exact (A.hit_pair hf hv (j := pos e (n+1)) (by rw [pos_bound he]; omega) hu).2.1

end SolvableHyperfinite.Clock
end
end

/- Source module SolvableProof.ClockEqual -/
section
set_option maxHeartbeats 950000
noncomputable section

namespace SolvableHyperfinite.Clock
open scoped Classical

variable {X : Type*} [MeasurableSpace X]

variable {F H : Field} {e : ℤ}

theorem Shift.flat_time (hs : Shift F H e)
    (hp : prior F 0 0 = prior H 0 0) (ht : flatTime F e 1 = flatTime H e 0)
    (n : ℕ) : flatTime F e (n+1) = flatTime H e n := by
  induction n with
  | zero => exact ht
  | succ n ih =>
    change hitPair F (pos e (n+1+1)) (prior F 0 0) (flatTime F e (n+1)) =
      hitPair H (pos e (n+1)) (prior H 0 0) (flatTime H e n)
    rw [pos_next e (n+1),hp,ih]
    simp only [hitPair, hs.after,show pos e (n+1)+1+e = pos e (n+1)+e+1 by omega]

theorem flat_ne (hf : Fair F) (hs : Shift F H e) (he : e = 1 ∨ e = -1)
    (hh : Vertex H 0 0) (hp : prior F 0 0 = prior H 0 0)
    (hlt : tick F 0 (prior F 0 0) < tick H 0 (prior H 0 0)) :
    mark (flat F e) ≠ mark (flat H e) := by
  have hl : prior F 0 0 < flatTime F e 0 := hf.tick_gt _ _
  change flatTime F e 0 < min _ _ at hlt
  have ha := after_existing hf (r := 0+e) (h := prior H 0 0)
    (b := flatTime F e 0-1) (by omega) (by rw [← hs.after]; omega)
  have hb := after_existing hf (r := 0+1+e) (h := prior H 0 0)
    (b := flatTime F e 0-1) (by omega) (by rw [← hs.after]; omega)
  have hj : pos e 1 = 0+e := by simp [pos]
  have hk : pos e 1+1 = 0+1+e := by omega
  rw [← hs.after,← hs.after] at ha hb
  have h₁ : flatTime F e 1 = flatTime H e 0 := by
    change hitPair F (pos e 1) (prior F 0 0) (flatTime F e 0) = tick H 0 _
    unfold hitPair tick
    rw [hp,hk,hj,← hs.after,← hs.after,ha,hb]
  have h₂ : flat F e 0 := by
    refine ⟨show flatTime F e 0 < flatTime F e 1 by rw [h₁]; exact hlt,?_⟩
    rw [hp,hk,hj,← hs.after,← hs.after,ha,hb]
    exact hh.diff
  intro h
  apply flat_finite hf he
  apply mark_skip h h₂
  intro n
  unfold flat single hitPair
  rw [pos_next e (n+1),hp, hs.flat_time hp h₁ n]
  simp only [hs.after,show pos e (n+1)+1+e = pos e (n+1)+e+1 by omega]

theorem tied_counts (hf : Fair F) (hg : Fair H) (hs : Shift F H e)
    (he : e = 1 ∨ e = -1) (hv : Vertex F 0 0) (hh : Vertex H 0 0)
    (hk : shared F 0 0 = shared H 0 0)
    (ho : orient F 0 (prior F 0 0) = orient H 0 (prior H 0 0))
    (hm : ∀ d, d = 1 ∨ d = -1 → mark (flat F d) = mark (flat H d)) : False := by
  obtain ⟨_,_,_,hd⟩ := hs.shared_date he hk.le
  have hp : prior F 0 0 = prior H 0 0 := by unfold prior; rw [hd _ le_rfl,hk]
  rcases lt_trichotomy (tick F 0 (prior F 0 0)) (tick H 0 (prior H 0 0)) with ha|ha|ha
  · exact flat_ne hf hs he hh hp ha (hm e he)
  · have hne := hv.diff
    have hne' := hh.diff
    simp only [orient,decide_eq_decide] at ho
    unfold tick at ha
    rw [← hp] at hne' ho ha
    rcases he with rfl|rfl
    · rw [hs.after 0] at hne' ho ha
      omega
    · rw [hs.after (0+1),show (0:ℤ)+1+-1 = 0 by decide] at hne' ho ha
      omega
  · exact flat_ne hg hs.swap (by omega) hv hp.symm ha (hm (-e) (by omega)).symm

theorem BField.flatTime {F : X → Field} (hf : BField F) (e n) :
    Measurable (fun x => Clock.flatTime (F x) e n) := by
  induction n with
  | zero => exact hf.tick 0 (hf.prior 0 0)
  | succ n ih =>
    have ha := count_map ih (fun t => t-1)
    exact count_map₂ (hf.after₂ _ (hf.prior 0 0) ha)
      (hf.after₂ _ (hf.prior 0 0) ha) min

theorem BField.flat {F : X → Field} (hf : BField F) (e) :
    Measurable (fun x => mark (Clock.flat (F x) e)) := by
  apply mark_meas
  intro n
  have ha := count_map (hf.flatTime e n) (fun t => t-1)
  exact (BM.test₂ (hf.flatTime e n) (hf.flatTime e (n+1)) (· < ·)).conj
    (BM.eq (hf.after₂ _ (hf.prior 0 0) ha) (hf.after₂ _ (hf.prior 0 0) ha)).neg

end SolvableHyperfinite.Clock
end
end

/- Source module SolvableProof.ClockFrame -/
section
set_option maxHeartbeats 950000
noncomputable section

namespace SolvableHyperfinite.Clock
open scoped Classical

variable {X : Type*} [MeasurableSpace X]

/-- A finite history with a provisional continuation. Only its first 'len'
dates are retained during extension. -/
structure Frame where
  len : ℕ
  value : ℕ → ℕ

def Frame.last (x : Frame) := x.value x.len

def extend (F : Field) (j : ℤ) (x : Frame) : Frame :=
  ⟨x.len + shared F j x.last, fun i =>
    if i ≤ x.len then x.value i else date F j x.last (i-x.len)⟩

def frame (F : Field) (e : ℤ) : ℕ → Frame
  | 0 => ⟨shared F 0 0, date F 0 0⟩
  | n+1 => extend F (pos e (n+1)) (frame F e n)

def rising (F : Field) (e : ℤ) (n : ℕ) :=
  Vertex F (pos e (n+1)) (frame F e n).last ∧
  0 < shared F (pos e (n+1)) (frame F e n).last

def day (F : Field) (e : ℤ) (k : ℕ) := (frame F e k).value k
def letters (F : Field) (e : ℤ) : Overlap.Rows 2 := fun k r =>
  if after F r (day F e k) (day F e k) = day F e (k+1) then 1 else 0

def risingColor (F : Field) (e : ℤ) : (Bool × Bool) × Overlap.Ink 2 :=
  (mark (rising F e), if ∀ n, rising F e n then Overlap.color (letters F e)
    else (false,0,false,false,0))

variable {F H : Field} {e r j : ℤ} {h k n : ℕ}

theorem extend_eq (F : Field) (j : ℤ) (x : Frame) (n : ℕ) :
    (extend F j x).value (x.len+n) = date F j x.last n := by
  cases n with
  | zero => simp [extend,date,Frame.last]
  | succ n => simp [extend]

theorem extend_last (F : Field) (j : ℤ) (x : Frame) :
    (extend F j x).last = prior F j x.last := extend_eq _ _ _ _

theorem frame_len (hp : Past (rising F e) n) : n ≤ (frame F e n).len := by
  induction n with
  | zero => omega
  | succ n ih =>
    have ha := ih (fun _ h => hp _ (by omega))
    have hb := (hp n (by omega)).2
    change n+1 ≤ (frame F e n).len + shared F (pos e (n+1)) (frame F e n).last
    omega

theorem frame_le (F : Field) (e : ℤ) {n m : ℕ} (hn : n ≤ m) :
    (frame F e n).len ≤ (frame F e m).len := by
  induction m,hn using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact le_trans ih (Nat.le_add_right _ _)

theorem frame_keep (F : Field) (e : ℤ) {n m k : ℕ} (hn : n ≤ m)
    (hk : k ≤ (frame F e n).len) :
    (frame F e m).value k = (frame F e n).value k := by
  induction m,hn using Nat.le_induction with
  | base => exact rfl
  | succ m hm ih =>
    have hl := hk.trans (frame_le F e hm)
    simp only [frame,extend,if_pos hl,ih]

theorem day_eq (ha : ∀ i, rising F e i) (hk : k ≤ (frame F e n).len) :
    day F e k = (frame F e n).value k := by
  unfold day
  rcases le_total n k with h|h
  · exact frame_keep _ _ h hk
  · exact (frame_keep _ _ h (frame_len fun i _ => ha i)).symm

structure Sound (A : Access F H) (x : Frame) : Prop where
  low : ∀ k, k ≤ x.len → k ≤ x.value k
  used : ∀ k, k ≤ x.len → A.seen (x.value k) (x.value k)

theorem Sound.advance {A : Access F H} {x : Frame} (hx : Sound A x) (hf : Fair F)
    (hr : |j|+1 ≤ 10*((x.last:ℤ)+1)) :
    extend F j x = extend H j x ∧ Sound A (extend F j x) := by
  have ht := A.tracks hf (h := x.last) (hx.used _ le_rfl) (r := j) (by omega)
  have hc := A.compare hf (h := x.last) (hx.used _ le_rfl) hr
  constructor
  · unfold extend
    simp only [hc.len, fun k => (ht k).eq]
  · constructor
    · intro k hk
      by_cases he : k ≤ x.len
      · simp only [extend, if_pos he]
        exact hx.low _ he
      simp only [extend, if_neg he]
      have hv : x.len ≤ x.last := hx.low _ le_rfl
      have := hf.lower j x.last (k-x.len)
      omega
    · intro k hk
      by_cases he : k ≤ x.len
      · simp only [extend, if_pos he]
        exact hx.used _ he
      simp only [extend, if_neg he]
      exact (ht _).used

theorem Access.frames (A : Access F H) (hf : Fair F) (he : e = 1 ∨ e = -1)
    (hp : Past (rising F e) n) :
    frame F e n = frame H e n ∧ Sound A (frame F e n) := by
  induction n with
  | zero =>
    have ht := A.tracks hf A.start (r := 0) (by decide)
    have hc := A.compare hf A.start (j := 0) (by decide)
    refine ⟨?_,fun k _ => by simpa only [zero_add,frame] using hf.lower 0 0 k,
      fun k _ => (ht k).used⟩
    simp only [frame,hc.len,funext fun k => (ht k).eq]
  | succ n ih =>
    have hg : Past (rising F e) n := fun i hi => hp i (by omega)
    obtain ⟨eq,hx⟩ := ih hg
    have hu : n ≤ (frame F e n).last := (frame_len hg).trans (hx.low _ le_rfl)
    simp only [frame,← eq]
    exact hx.advance hf (by rw [pos_bound he]; omega)

theorem Access.rise_eq (A : Access F H) (hf : Fair F) (he : e = 1 ∨ e = -1) :
    risingColor F e = risingColor H e := by
  have hm : mark (rising F e) = mark (rising H e) := by
    apply mark_congr
    intro n hp
    obtain ⟨eq,hx⟩ := A.frames hf he hp
    have hu : n ≤ (frame F e n).last := (frame_len hp).trans (hx.low _ le_rfl)
    have hc := A.compare hf (h := (frame F e n).last) (hx.used _ le_rfl)
      (j := pos e (n+1)) (by rw [pos_bound he]; omega)
    unfold rising
    rw [← eq, hc.vert, hc.len]
  simp only [risingColor,hm, ← mark_all hm]
  split
  · rename_i ha
    have hd (n : ℕ) : day F e n = day H e n := by
      unfold day
      rw [(A.frames hf he (n := n) fun i _ => ha i).1]
    apply congrArg (Prod.mk _)
    apply Overlap.color_congr
    intro k a b h hab _
    have hk := frame_len (n := k) (fun i _ => ha i)
    have hx := (A.frames hf he (n := k) fun i _ => ha i).2
    have hl : k ≤ day F e k := hx.low _ hk
    have hu : A.seen (day F e k) (day F e k) := hx.used _ hk
    have hr := A.future (r := a) hu (by omega) le_rfl
    simp only [letters,← hd,hr,show b = a by omega]
  · rfl

end SolvableHyperfinite.Clock
end
end

/- Source module SolvableProof.ClockIncrease -/
section
set_option maxHeartbeats 950000
noncomputable section

namespace SolvableHyperfinite.Clock
open scoped Classical

variable {X : Type*} [MeasurableSpace X]

variable {F H : Field} {e j : ℤ} {h k : ℕ}

theorem Shift.vertex (hs : Shift F H e) (j h) : Vertex H j h ↔ Vertex F (j+e) h := by
  simp only [Vertex, hs.date, show j+1+e = j+e+1 by omega]

theorem Shift.count (hs : Shift F H e) (j h) : shared H j h = shared F (j+e) h := by
  simp only [shared, hs.date, show j+1+e = j+e+1 by omega]

theorem Shift.append (hs : Shift F H e) (j x) : extend H j x = extend F (j+e) x := by
  simp only [extend,hs.count, hs.date]

theorem Shift.first_step (hs : Shift F H e) (he : e = 1 ∨ e = -1) (hh : Vertex H 0 0)
    (hk : shared F 0 0 < shared H 0 0) :
    rising F e 0 ∧ frame F e 1 = frame H e 0 := by
  obtain ⟨_,_,_,hd⟩ := hs.shared_date he hk.le
  have ht : (frame F e 0).last = Clock.date H 0 0 (shared F 0 0) := hd _ le_rfl
  obtain ⟨hv,hc,_⟩ := hh.suffix hk.le
  have hp : pos e (0+1) = 0+e := by simp [pos]
  constructor
  · unfold rising
    rw [hp,← hs.vertex,← hs.count,ht,hc]
    exact ⟨hv, by omega⟩
  · change extend F (pos e (0+1)) (frame F e 0) = _
    rw [hp,← hs.append]
    unfold extend
    rw [ht,hc]
    simp only [frame]
    rw [show shared F 0 0 + (shared H 0 0-shared F 0 0) = shared H 0 0 by omega]
    congr 1
    funext i
    change (if i ≤ shared F 0 0 then Clock.date F 0 0 i else Clock.date H 0 (Clock.date H 0 0 (shared F 0 0)) (i-shared F 0 0)) = Clock.date H 0 0 i
    by_cases hi : i ≤ shared F 0 0
    · rw [if_pos hi, hd i hi]
    · simp only [if_neg hi]
      rw [← date_add,show shared F 0 0 + (i-shared F 0 0) = i by omega]

theorem Shift.frame_eq (hs : Shift F H e) (h₀ : frame F e 1 = frame H e 0)
    (n : ℕ) : frame F e (n+1) = frame H e n := by
  induction n with
  | zero => exact h₀
  | succ n ih =>
    change extend F (pos e (n+1+1)) (frame F e (n+1)) =
      extend H (pos e (n+1)) (frame H e n)
    rw [pos_next e (n+1), ih, hs.append]

theorem Shift.infinite (hs : Shift F H e) (he : e = 1 ∨ e = -1) (hh : Vertex H 0 0)
    (hk : shared F 0 0 < shared H 0 0)
    (hm : mark (rising F e) = mark (rising H e)) :
    (∀ i, rising F e i) ∧ (∀ i, rising H e i) ∧ ∀ k, day F e k = day H e k := by
  obtain ⟨h₀,h₁⟩ := hs.first_step he hh hk
  have hF := mark_skip hm h₀ (by
    intro n
    unfold rising
    rw [pos_next e (n+1),hs.frame_eq h₁ n, hs.vertex, hs.count])
  have hH := (mark_all hm).mp hF
  refine ⟨hF,hH,fun k => ?_⟩
  have hl := frame_len (n := k) (fun i _ => hH i)
  rw [day_eq hF (n := k+1) (k := k) (by rw [hs.frame_eq h₁]; exact hl),hs.frame_eq h₁]
  rfl

theorem increase_ne (hs : Shift F H e) (he : e = 1 ∨ e = -1)
    (hv : Vertex F 0 0) (hh : Vertex H 0 0) (hk : shared F 0 0 < shared H 0 0) :
    risingColor F e ≠ risingColor H e := by
  intro eq
  have hm : mark (rising F e) = mark (rising H e) := congrArg Prod.fst eq
  obtain ⟨hF,hH,hd⟩ := hs.infinite he hh hk hm
  simp only [risingColor,if_pos hF,if_pos hH,Prod.mk.injEq] at eq
  have ha : Overlap.Aligned (letters F e) (letters H e) e := by
    intro k a b h _ _
    simp only [letters,h,hs.after,hd]
  apply Overlap.color_ne ha he _ eq.2
  refine ⟨shared F 0 0,?_⟩
  have hl : day F e (shared F 0 0) = prior F 0 0 := day_eq hF (n := 0) le_rfl
  have hu : day F e (shared F 0 0+1) = date H 0 0 (shared F 0 0+1) :=
    (hd _).trans (day_eq hH (n := 0) hk)
  have hc : date H 0 0 (shared F 0 0) = prior F 0 0 :=
    (day_eq hH (n := 0) hk.le).symm.trans ((hd _).symm.trans hl)
  have hx := hv.diff
  unfold Overlap.Change letters
  rw [hl,hu]
  rcases he with rfl|rfl
  · rw [date,hc,hs.after 0,if_pos rfl,if_neg hx]
    decide
  · rw [shared_eq (j := 0) hk,date,← shared_eq hk.le,hc,hs.after (0+1),
      show (0:ℤ)+1+-1 = 0 by decide,if_pos rfl,if_neg (Ne.symm hx)]
    decide

end SolvableHyperfinite.Clock
end
end

/- Source module SolvableProof.ClockColors -/
section
set_option maxHeartbeats 950000
noncomputable section

namespace SolvableHyperfinite.Clock
open scoped Classical

variable {X : Type*} [MeasurableSpace X]

def BFrame (y : X → Frame) :=
  Measurable (fun x => (y x).len) ∧ ∀ k, Measurable (fun x => (y x).value k)

theorem BFrame.last {y : X → Frame} (hy : BFrame y) :
    Measurable (fun x => (y x).last) :=
  pick_meas (g := fun x k => (y x).value k) hy.1 hy.2

variable {F : X → Field}

theorem BField.frame (hf : BField F) (e n) : BFrame (fun x => Clock.frame (F x) e n) := by
  induction n with
  | zero => exact ⟨hf.shared _ _, hf.date _ _⟩
  | succ n ih =>
    let j := pos e (n+1)
    let y := fun x => Clock.frame (F x) e n
    have hc : Measurable (fun x => Clock.shared (F x) j (y x).last) :=
      pick_meas (g := fun x h => Clock.shared (F x) j h) ih.last (hf.shared j)
    refine ⟨count_map₂ ih.1 hc (· + ·),fun k => ?_⟩
    have hd : Measurable (fun x => Clock.date (F x) j (y x).last (k-(y x).len)) :=
      pick_meas (g := fun x a => Clock.date (F x) j a.1 (k-a.2)) (ih.last.prodMk ih.1)
        (fun a => hf.date _ _ _)
    exact Measurable.ite (BM.test ih.1 (fun n => k ≤ n)) (ih.2 k) hd

theorem BField.rising (hf : BField F) (e n) : BM (fun x => Clock.rising (F x) e n) := by
  apply BM.index (r := fun x h => Vertex (F x) (pos e (n+1)) h ∧
    0 < Clock.shared (F x) (pos e (n+1)) h) (hf.frame e n).last
  intro h
  exact (hf.vertex _ _).conj (BM.test (hf.shared _ _) (0 < ·))

theorem BField.risingColor (hf : BField F) (e) :
    Measurable (fun x => Clock.risingColor (F x) e) := by
  have hd (k) : Measurable (fun x => day (F x) e k) := (hf.frame e k).2 k
  have hw : Overlap.BRows (fun x => letters (F x) e) := fun k r =>
    Measurable.ite (BM.eq (hf.after₂ r (hd k) (hd k)) (hd (k+1))) measurable_const measurable_const
  exact (mark_meas (hf.rising e)).prodMk (Measurable.ite (BM.all (hf.rising e))
    hw.color measurable_const)

abbrev TestColor := Bool × Bool × (Fin 2 → Bool × Bool) ×
  (Fin 2 → (Bool × Bool) × Overlap.Ink 2)

/-- A fixed finite palette for equality of the clocks. -/
def testColor (F : Field) : TestColor :=
  (decide (Vertex F 0 0),orient F 0 (prior F 0 0),
    fun i => mark (flat F (Overlap.step i)), fun i => risingColor F (Overlap.step i))

theorem BField.color (hf : BField F) : Measurable (fun x => testColor (F x)) :=
  (hf.vertex 0 0).bool.prodMk ((hf.orient 0 (hf.prior 0 0)).prodMk
    ((measurable_pi_lambda _ (fun i => hf.flat (Overlap.step i))).prodMk
      (measurable_pi_lambda _ (fun i => hf.risingColor (Overlap.step i)))))

theorem Access.color_eq {F H : Field} (A : Access F H) (hf : Fair F) :
    testColor F = testColor H := by
  have hc := A.compare hf A.start (j := 0) (by decide)
  simp only [testColor,Prod.mk.injEq,decide_eq_decide]
  exact ⟨hc.vert,hc.dir,funext fun i => A.flat_eq hf (Overlap.steps i),
    funext fun i => A.rise_eq hf (Overlap.steps i)⟩

theorem clock_eq {F H : Field} (hf : Fair F) (hh : Fair H) (hs : Shift F H 1)
    (hc : testColor F = testColor H) (k : ℕ) :
    date F 0 0 k = date H 0 0 k := by
  simp only [testColor,Prod.mk.injEq,decide_eq_decide] at hc
  have hn : ¬Vertex F 0 0 := by
    intro hv
    have hh' := hc.1.mp hv
    rcases lt_trichotomy (shared F 0 0) (shared H 0 0) with hl|hl|hl
    · exact increase_ne hs (Or.inl rfl) hv hh' hl (congrFun hc.2.2.2 0)
    · apply tied_counts hf hh hs (Or.inl rfl) hv hh' hl hc.2.1
      intro e he
      obtain ⟨i,rfl⟩ := Overlap.step_exists he
      exact congrFun hc.2.2.1 i
    · exact increase_ne hs.swap (Or.inr rfl) hh' hv hl (congrFun hc.2.2.2 1).symm
  cases k with
  | zero => rfl
  | succ k => rw [hs.date]; exact of_not_not fun hx => hn ⟨k,hx⟩

end SolvableHyperfinite.Clock
end
end

/- Source module SolvableProof.ClockData -/
section
set_option maxHeartbeats 950000
noncomputable section

namespace SolvableHyperfinite.Clock
open scoped Classical

variable {X : Type*} [MeasurableSpace X]

abbrev Table (m : ℕ → ℕ) := (h : ℕ) → ℕ → Strip.Line (m h)
abbrev Reading := (ℕ → ℕ) × (ℕ → ℕ)
abbrev Color := TestColor × Overlap.Ink 16
variable {m : ℕ → ℕ}

def BTable (W : X → Table m) := ∀ h t r, Measurable (fun x => W x h t r)

def rows (F : Field) (W : Table m) : Overlap.Rows 16 := fun k =>
  (Strip.code (m (date F 0 0 k))).f (W (date F 0 0 k) (date F 0 0 (k+1)))

def reading (F : Field) (W : Table m) : Reading :=
  (date F 0 0,fun k => (W (date F 0 0 k) (date F 0 0 (k+1)) 0).val)

def color (F : Field) (W : Table m) : Color :=
  (testColor F, Overlap.color (rows F W))

theorem reading_meas {F : X → Field} {W : X → Table m} (hf : BField F) (hw : BTable W) :
    Measurable (fun x => reading (F x) (W x)) := by
  refine (measurable_pi_lambda _ (hf.date 0 0)).prodMk (measurable_pi_lambda _ fun k => ?_)
  exact pick_meas (g := fun x a => (W x a.1 a.2 0).val)
    ((hf.date 0 0 k).prodMk (hf.date 0 0 (k+1))) (fun a => count_map (hw _ _ _) Fin.val)

theorem color_meas {F : X → Field} {W : X → Table m} (hf : BField F) (hw : BTable W) :
    Measurable (fun x => color (F x) (W x)) := by
  have hrow : Overlap.BRows (fun x => rows (F x) (W x)) := by
    intro k r
    exact pick_meas (g := fun x a => (Strip.code (m a.1)).f (W x a.1 a.2) r)
      ((hf.date 0 0 k).prodMk (hf.date 0 0 (k+1))) (fun a =>
        (Strip.code (m a.1)).measurable (q := fun x => W x a.1 a.2) (hw a.1 a.2) r)
  exact hf.color.prodMk hrow.color

variable {F H : Field} {W W' : Table m}

theorem reading_eq (hf : Fair F) (hh : Fair H) (hs : Shift F H 1)
    (hw : ∀ h t r, W' h t r = W h t (r+1)) (he : color F W = color H W') :
    reading F W = reading H W' := by
  have hd := clock_eq hf hh hs (congrArg Prod.fst he)
  have ha : Overlap.Aligned (rows F W) (rows H W') 1 := by
    intro k a b hab _ _
    unfold rows
    rw [← hd k,← hd (k+1)]
    apply Strip.Code.agree
    intro n _
    rw [hw,show a+n = b+n+1 by omega]
  have hn : ¬Overlap.Active (rows F W) := fun h =>
    Overlap.color_ne ha (Or.inl rfl) h (congrArg Prod.snd he)
  apply Prod.ext (funext hd)
  funext k
  simp only [reading]
  rw [← hd k,← hd (k+1),hw]
  apply congrArg Fin.val
  by_contra h
  exact hn ⟨k,(Strip.code _).keep _ 0 h⟩

/-- Availability of entire data words in a slightly wider window at each date. -/
def Available (A : Access F H) (W W' : Table m) :=
  ∀ h t, A.seen h h → h < t → F 0 h t → ∀ r : ℤ,
    |r| ≤ 10*((h:ℤ)+1) + (Strip.radius (m h) : ℤ) → W h t r = W' h t r

theorem transfer (A : Access F H) (hf : Fair F) (ha : Available A W W') :
    reading F W = reading H W' ∧ color F W = color H W' := by
  have hd := A.tracks hf A.start (r := 0) (by decide)
  have hw (k : ℕ) := ha (date F 0 0 k) (date F 0 0 (k+1)) (hd k).used
    (hf.hit _ _ _).1 (hf.hit _ _ _).2
  constructor
  · apply Prod.ext (funext fun k => (hd k).eq)
    funext k
    simp only [reading]
    rw [← (hd k).eq,← (hd (k+1)).eq]
    exact congrArg Fin.val (hw k 0 (by simp; omega))
  · refine Prod.ext (A.color_eq hf) (Overlap.color_congr ?_)
    intro k a b hab hl _
    have hk := hf.lower 0 0 k
    unfold rows
    rw [← (hd k).eq,← (hd (k+1)).eq,show b = a by omega]
    apply Strip.Code.agree
    intro n hn
    apply hw
    rw [abs_le] at hl ⊢
    omega

end SolvableHyperfinite.Clock
end
end

/- Source module SolvableProof.Key -/
section
set_option maxHeartbeats 1100000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise
variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X] [MeasurableConstSMul G X]

namespace Log


/-- Parameters of one of the two readings. -/
structure Key where
  N : ℕ
  l : ℕ
  R : ℕ
  n : ℕ
  i : Bool
  pos : 1 ≤ N
  len : 1 ≤ l
  late : l ≤ n

def parity (l t : ℕ) : Bool := decide (t/l % 2 = 0)
def Key.Permit (K : Key) (t : ℕ) : Prop :=
  K.n ≤ t ∧ K.l ∣ t ∧ parity K.l t = K.i

variable {K : Key}
variable {D : Log G X} {x y z : X} {N M h t u n : ℕ} {g v : G}


theorem spacing {a b l : ℕ} (h : a < b) (ha : l ∣ a) (hb : l ∣ b) : a+l ≤ b := by
  have := Nat.le_of_dvd (show 0 < b-a by omega) (Nat.dvd_sub hb ha)
  omega

theorem Key.soon (K : Key) (b : ℕ) (hb : K.n ≤ b) :
    ∃ t, b+K.l ≤ t ∧ t ≤ b+3*K.l ∧ K.Permit t := by
  have hq : ∃ q, b/K.l+2 ≤ q ∧ q ≤ b/K.l+3 ∧ decide (q % 2 = 0) = K.i := by
    by_cases he : decide ((b/K.l+2) % 2 = 0) = K.i
    · exact ⟨_,le_rfl,by omega,he⟩
    · refine ⟨b/K.l+3,by omega,le_rfl,?_⟩
      cases h : K.i <;> simp [h] at he ⊢ <;> omega
  obtain ⟨q,hl,hu,he⟩ := hq
  have hs := Nat.mod_add_div b K.l
  have hm := Nat.mod_lt b (show 0 < K.l from K.len)
  have ha := Nat.mul_le_mul_left K.l hl
  have hc := Nat.mul_le_mul_left K.l hu
  rw [Nat.mul_add] at ha hc
  refine ⟨K.l*q,by omega,by omega,by omega,dvd_mul_right _ _,?_⟩
  rw [parity, Nat.mul_div_cancel_left _ (show 0 < K.l from K.len)]
  exact he

variable (D K)

def Initial (x : X) (t : ℕ) := K.Permit t ∧ D.Block x t K.l K.R

def Ask (x : X) (h t : ℕ) :=
  if h = 0 then D.Initial K x t else D.Hit (8*K.N) x h t

def field (s : G) (x : X) : Clock.Field := fun r => D.Ask K ((s^r) • x)
def dates (x : X) := Clock.date (D.field K 1 x) 0 0

variable {D K}

theorem Initial.raw (ha : D.Initial K x t) : D.onAt x t := (ha.2.last K.len).center

theorem Initial.ask (ha : D.Initial K x t) (h : ℕ) : D.Ask K x h t := by
  unfold Ask
  split
  · exact ha
  · exact ha.raw.hit _ _

theorem Ask.hit (ha : D.Ask K x h t) : D.Hit (8*K.N) x h t := by
  unfold Ask at ha
  split at ha
  · exact ha.raw.hit _ _
  · exact ha

theorem bm_init [Countable G] (D : Log G X) (K : Key) (t) :
    BM (fun x => D.Initial K x t) :=
  (BM.const _).conj (D.bm_block _ _ _)

theorem bm_field [Countable G] (D : Log G X) (K : Key) (s : G) :
    Clock.BField (D.field K s) := by
  intro r h t
  by_cases he : h = 0
  · simpa only [field,Ask,if_pos he] using (D.bm_init K t).pull (measurable_const_smul (s^r))
  · simpa only [field,Ask,if_neg he] using
      (D.bm_hit (8*K.N) h t).pull (measurable_const_smul (s^r))

theorem field_shift (D : Log G X) (K : Key) (s : G) (x : X) :
    Clock.Shift (D.field K s x) (D.field K s (s • x)) 1 := by
  intro r
  simp only [field,zpow_add,zpow_one,smul_smul]

theorem field_root (D : Log G X) (K : Key) (x : X) (s : G) :
    D.field K s x 0 = D.Ask K x := by simp [field]

theorem field_date (D : Log G X) (K : Key) (x : X) (s : G) (k : ℕ) :
    Clock.date (D.field K s x) 0 0 k = D.dates K x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold dates at *
    simp only [Clock.date,Clock.after,field_root,ih]

theorem Recurs.fair (hr : D.Recurs x) (K : Key) (s : G) : Clock.Fair (D.field K s x) := by
  intro h a
  let C := K.R + (3*K.l+6)*D.L.len s
  obtain ⟨b,hb,hb'⟩ := hr C (3*K.l) (K.n+a+1)
  obtain ⟨t,hl,hu,hp⟩ := K.soon b (by omega)
  refine ⟨t,by omega,?_⟩
  intro r hbound
  apply Initial.ask
  refine ⟨hp,?_⟩
  intro w hw ht
  have hw' : b < w := by omega
  have hr' : r.natAbs ≤ (3*K.l+6)*w^2 := by
    rw [abs_le] at hbound
    have h₁ : w ≤ w^2 := Nat.le_self_pow (by decide) _
    have h₂ := Nat.le_mul_of_pos_right (3*K.l+5) (show 0 < w^2 by omega)
    rw [show 3*K.l+6 = 3*K.l+5+1 by omega,add_mul,one_mul]
    omega
  apply (hb' w hw' (by omega)).translate
  calc
    _ ≤ K.R + ((3*K.l+6)*w^2)*D.L.len s :=
      Nat.add_le_add_left ((length_zpow _ _ _).trans (Nat.mul_le_mul_right _ hr')) _
    _ ≤ K.R*w^2 + ((3*K.l+6)*w^2)*D.L.len s := Nat.add_le_add_right
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))) _
    _ = C*w^2 := by unfold C; ring

end Log
end SolvableHyperfinite
end
end

/- Source module SolvableProof.Readings -/
section
set_option maxHeartbeats 1100000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise
variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X] [MeasurableConstSMul G X]

namespace Log

variable {D : Log G X} {x y z : X} {N M h t u n : ℕ} {g v : G}
variable {K : Key}

abbrev Word (L : ProperIntegerLength G) (N h : ℕ) :=
  ↥(region L N h) → Fin (h+1) → Bool

def word (D : Log G X) (N h t : ℕ) (x : X) : Word D.L N h :=
  fun v j => D.bit (v.val • x) t j.val

def encoder (L : ProperIntegerLength G) (N h : ℕ) (hh : h ≠ 0) :
    Word L N h ≃ Fin (width L N h) :=
  Fintype.equivFinOfCardEq (by simp [width,hh,Word])

def glyph (D : Log G X) (N h t : ℕ) (x : X) : Fin (width D.L N h) :=
  if hh : h = 0 then ⟨0,by simp [width,hh]⟩ else encoder D.L N h hh (D.word N h t x)

theorem glyph_eq (hn : 1 ≤ N) (hh : h ≠ 0) :
    D.glyph N h t x = D.glyph N h t y ↔ D.Agree (8*N) x y h t := by
  rw [glyph,glyph,dif_neg hh,dif_neg hh,Equiv.apply_eq_iff_eq]
  constructor
  · intro e v hv j hj
    exact congrFun (congrFun e ⟨v,(mem_region hn).mpr hv⟩) ⟨j,by omega⟩
  · intro ha
    funext v j
    exact ha v.val ((mem_region hn).mp v.property) j.val (by omega)

theorem bm_glyph (D : Log G X) (N h t : ℕ) : Measurable (D.glyph N h t) := by
  unfold glyph
  by_cases hh : h = 0
  · simp only [hh,dif_pos rfl]
    exact measurable_const
  · have hw : Measurable (D.word N h t) :=
      measurable_pi_lambda _ fun v => measurable_pi_lambda _ fun j =>
        (D.borel _ _).comp (measurable_const_smul v.val)
    simp only [dif_neg hh]
    exact (measurable_of_countable _).comp hw

def table (D : Log G X) (K : Key) (s : G) (x : X) : Clock.Table (width D.L K.N) :=
  fun h t r => D.glyph K.N h t ((s^r) • x)

def read (D : Log G X) (K : Key) (x : X) :=
  Clock.reading (D.field K 1 x) (D.table K 1 x)

def paint (D : Log G X) (K : Key) (s : G) (x : X) :=
  Clock.color (D.field K s x) (D.table K s x)

theorem bm_table (D : Log G X) (K : Key) (s : G) :
    Clock.BTable (D.table K s) :=
  fun h t r => (D.bm_glyph _ _ _).comp (measurable_const_smul (s^r))

theorem bm_read [Countable G] (D : Log G X) (K : Key) :
    Measurable (D.read K) := Clock.reading_meas (D.bm_field K 1) (D.bm_table K 1)

theorem bm_paint [Countable G] (D : Log G X) (K : Key) (s : G) :
    Measurable (D.paint K s) := Clock.color_meas (D.bm_field K s) (D.bm_table K s)

theorem reading_root (D : Log G X) (K : Key) (s : G) (x : X) :
    Clock.reading (D.field K s x) (D.table K s x) = D.read K x := by
  unfold read Clock.reading
  refine Prod.ext (funext fun k => D.field_date K x s k) ?_
  funext k
  simp only [table, zpow_zero, one_smul]
  rw [field_date,field_date D K x s]
  rfl

theorem paint_eq (hr : D.Recurs x) (hp : D.paint K g x = D.paint K g (g • x)) :
    D.read K x = D.read K (g • x) := by
  rw [← reading_root _ _ g x,← reading_root _ _ g (g • x)]
  apply Clock.reading_eq (hr.fair K g) ((hr.shift g).fair K g) (D.field_shift K g x) _ hp
  intro h t r
  simp only [table, zpow_add,zpow_one,smul_smul]

theorem read_dates (he : D.read K x = D.read K y) :
    D.dates K x = D.dates K y := congrArg Prod.fst he

theorem read_hit (he : D.read K x = D.read K y) (k : ℕ) (hk : D.dates K x k ≠ 0) :
    D.Agree (8*K.N) x y (D.dates K x k) (D.dates K x (k+1)) := by
  have hc := congrFun (congrArg Prod.snd he) k
  change (D.glyph K.N (D.dates K x k) (D.dates K x (k+1)) ((1:G)^(0:ℤ) • x)).val =
    (D.glyph K.N (D.dates K y k) (D.dates K y (k+1)) ((1:G)^(0:ℤ) • y)).val at hc
  rw [← read_dates he, zpow_zero,one_smul,one_smul] at hc
  exact (glyph_eq K.pos hk).mp (Fin.ext hc)

theorem Recurs.incr (hr : D.Recurs x) (K : Key) : StrictMono (D.dates K x) :=
  (hr.fair K 1).incr _ _

theorem Recurs.at_date (hr : D.Recurs x) (K : Key) (k : ℕ) :
    D.Ask K x (D.dates K x k) (D.dates K x (k+1)) := by
  have hx : D.field K 1 x 0 (D.dates K x k) (D.dates K x (k+1)) :=
    ((hr.fair K 1).hit _ _ _).2
  rwa [field_root] at hx

theorem dates_le {k : ℕ} (ht : D.dates K x k < t) (ha : D.Ask K x (D.dates K x k) t) :
    D.dates K x (k+1) ≤ t :=
  Clock.after_le (F := D.field K 1 x) (r := 0) ht (by rwa [field_root])

end Log
end SolvableHyperfinite
end
end

/- Source module SolvableProof.ReadTail -/
section
set_option maxHeartbeats 1100000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise
variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X] [MeasurableConstSMul G X]

namespace Log

variable {D : Log G X} {x y z : X} {N M h t u n : ℕ} {g v : G}
variable {K : Key}

def Key.bound (K : Key) := K.n + 3*K.l + K.R + 8*K.N

theorem Recurs.latest (hr : D.Recurs x) (K : Key) (t : ℕ) :
    ∃ k, D.dates K x k ≤ t ∧ t < D.dates K x (k+1) := by
  have he : ∃ k, t < D.dates K x (k+1) :=
    ⟨t,(hr.incr K).id_le (t+1)⟩
  refine ⟨first _,?_,first_spec he⟩
  cases h : first (fun k => t < D.dates K x (k+1)) with
  | zero => exact Nat.zero_le _
  | succ k =>
    exact le_of_not_gt (first_min (p := fun i => t < D.dates K x (i+1))
      (i := k) (by omega))

theorem dates_zero (D : Log G X) (K : Key) (x : X) : D.dates K x 0 = 0 := rfl

theorem Opening.initial_by (ho : D.Opening K.bound x t) : D.dates K x 1 ≤ t := by
  have ht := ho.1
  unfold Key.bound at ht
  obtain ⟨s,hl,hu,hp⟩ := K.soon (t-K.bound) (by unfold Key.bound; omega)
  have hl' := K.len
  have hst : s ≤ t := by unfold Key.bound at *; omega
  apply le_trans _ hst
  apply dates_le (k := 0) (by rw [dates_zero]; omega)
  rw [dates_zero,Ask,if_pos rfl]
  exact ⟨hp,ho.2.part (by unfold Key.bound; omega) hst (by unfold Key.bound at *; omega)⟩

theorem Reach.date (hr : D.Reach K.bound x t) (hx : D.Recurs x) :
    ∃ k, D.dates K x k = t := by
  induction hr with
  | @start t ho =>
    obtain ⟨k,hk,hu⟩ := hx.latest K t
    have hn := ho.initial_by
    have hp : 0 < k := by
      by_contra! h
      rw [show k = 0 by omega] at hu
      exact (not_le_of_gt hu) hn
    have hday : D.dates K x k ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le hp ((hx.incr K).id_le k))
    have ht := (ho.2.last (by have := K.len; unfold Key.bound; omega)).center
    refine ⟨k,le_antisymm hk ?_⟩
    by_contra! h
    exact (Nat.not_le_of_gt hu) (dates_le h (by
      rw [Ask,if_neg hday]
      exact ht.hit _ _))
  | @renew h t hh ht ha ih =>
    obtain ⟨j,hj⟩ := ih
    obtain ⟨k,hk,hu⟩ := hx.latest K t
    have hl : h ≤ D.dates K x k := by
      rw [← hj]
      apply (hx.incr K).monotone
      by_contra! hlt
      have := (hx.incr K).monotone (show k+1 ≤ j from hlt)
      omega
    have hm := hh.min
    have hn := K.pos
    unfold Key.bound at hm
    refine ⟨k,le_antisymm hk ?_⟩
    by_contra! h
    exact (Nat.not_le_of_gt hu) (dates_le h (by
      rw [Ask,if_neg (by omega)]
      exact ha.mono (by unfold Key.bound; omega) hl))

theorem read_pass (hr : D.Recurs x) (he : D.read K x = D.read K y) : D.Pass K.bound x y := by
  intro h hh t ht
  obtain ⟨k,hk,hu⟩ := hr.latest K (t-1)
  obtain ⟨j,hj⟩ := hh.date hr
  have hm := hh.min
  have hn := K.pos
  unfold Key.bound at hm
  have hl : h ≤ D.dates K x k := by
    rw [← hj]
    apply (hr.incr K).monotone
    by_contra! hlt
    have := (hr.incr K).monotone (show k+1 ≤ j from hlt)
    omega
  have hne : D.dates K x k ≠ 0 := by omega
  have hb : 8*K.N ≤ K.bound := by unfold Key.bound; omega
  by_cases hed : t = D.dates K x (k+1)
  · rw [hed]
    exact (read_hit he k hne).weaken hb hl
  apply Agree.blank
  · intro ha
    have hle := dates_le (show D.dates K x k < t by omega)
      (by rw [Ask,if_neg hne]; exact ha.mono hb hl)
    omega
  · intro ha
    have ha' : D.dates K y k = D.dates K x k := congrFun (read_dates he).symm k
    have hle := dates_le (show D.dates K y k < t by omega)
      (by rw [ha',Ask,if_neg hne]; exact ha.mono hb hl)
    rw [← read_dates he] at hle
    omega

theorem read_p (hx : D.Recurs x) (hy : D.Recurs y) (he : D.read K x = D.read K y) :
    D.P K.bound x y := ⟨read_pass hx he,read_pass hy he.symm⟩

end Log
end SolvableHyperfinite
end
end

/- Source module SolvableProof.Room -/
section
set_option maxHeartbeats 1100000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise
variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X] [MeasurableConstSMul G X]

namespace Log

variable {D : Log G X} {x y z : X} {N M h t u n : ℕ} {g v : G}
variable {K : Key}

/-- The raw comparison has room for the initial block and the extra
positions used in the color reduction. -/
def Room (D : Log G X) (K : Key) (a s : G) :=
  ∀ v, K.n ≤ v → ∀ r : ℤ,
    |r| ≤ 10*((v:ℤ)+1) + (Strip.radius (width D.L K.N v) : ℤ) →
    2*K.N*(K.R + D.L.len (s^r*a)) ≤ v^2

theorem room_eventually (D : Log G X) (a s : G) (N R : ℕ) :
    ∃ n, ∀ K : Key, K.N = N → K.R = R → n ≤ K.n → D.Room K a s := by
  obtain ⟨C,hC⟩ := width_linear D.L
  let B := R + (C+24)*D.L.len s + D.L.len a
  refine ⟨2*N*B+1,?_⟩
  intro K hN hR hn v hv r hr
  rw [hN,hR]
  have h1 : 1 ≤ v := by omega
  have h₂ : r.natAbs ≤ (C+24)*v := by
    have := hC K.N v
    rw [abs_le] at hr
    rw [Nat.add_mul]
    have := Nat.le_mul_of_pos_right C h1
    omega
  have h₃ : R+D.L.len (s^r*a) ≤ B*v := by
    have ha := D.L.len_mul (s^r) a
    have hb := (length_zpow D.L s r).trans (Nat.mul_le_mul_right (D.L.len s) h₂)
    have hc := Nat.le_mul_of_pos_right R h1
    have hd := Nat.le_mul_of_pos_right (D.L.len a) h1
    unfold B
    rw [add_mul,add_mul,mul_assoc (C+24),Nat.mul_comm (D.L.len s) v,
      ← mul_assoc (C+24)]
    omega
  exact (Nat.mul_le_mul_left (2*N) h₃).trans
    (by rw [← mul_assoc,sq]; exact Nat.mul_le_mul_right _ (by omega))

variable {a s : G} {r : ℤ}

theorem Room.raw (hm : D.Room K a s) (hu : K.n ≤ u) (hh : h ≤ u)
    (hr : |r| ≤ 10*((u:ℤ)+1)+(Strip.radius (width D.L K.N u):ℤ))
    (hv : 8*K.N*D.L.len v ≤ h^2) :
    K.N*D.L.len (v*(s^r*a)) ≤ u^2 := by
  apply le_trans (Nat.mul_le_mul_left _ (D.L.len_mul _ _))
  have h₁ := hm u hu r hr
  have h₂ := hv.trans (Nat.pow_le_pow_left hh 2)
  rw [mul_add]
  rw [mul_add, mul_assoc 2, mul_assoc 2] at h₁
  rw [mul_assoc 8] at h₂
  omega

theorem Room.init (hm : D.Room K a s) (hu : K.n ≤ u) (hr : |r| ≤ 10*((u:ℤ)+1))
    (hv : D.L.len v ≤ K.R) :
    K.N*D.L.len (v*(s^r*a)) ≤ u^2 := by
  have ha := hm u hu r (by omega)
  exact le_trans (Nat.mul_le_mul (show K.N ≤ 2*K.N by omega)
    ((D.L.len_mul _ _).trans (Nat.add_le_add_right hv _))) ha

theorem Room.agree (hm : D.Room K a s) (hu : K.n ≤ u) (hh : h ≤ u)
    (hr : |r| ≤ 10*((u:ℤ)+1)+(Strip.radius (width D.L K.N u):ℤ))
    (ha : D.Agree K.N x y u t) :
    D.Agree (8*K.N) (s^r • a • x) (s^r • a • y) h t := by
  intro v hv j hj
  rw [smul_smul (s^r),smul_smul (s^r),smul_smul,smul_smul]
  exact ha _ (hm.raw hu hh hr hv) _ (hj.trans hh)

theorem Room.update (hm : D.Room K a s) (hu : K.n ≤ u) (hh : h ≤ u)
    (hr : |r| ≤ 10*((u:ℤ)+1)) (ha : D.Ask K (s^r • a • x) h t) :
    D.Hit K.N x u t := by
  obtain ⟨v,hv,hb⟩ := ha.hit
  rw [smul_smul (s^r),smul_smul] at hb
  exact ⟨_,hm.raw hu hh (r := r) (by omega) hv,hb⟩

theorem Room.initial (hm : D.Room K a s) (hu : K.n ≤ u) (hr : |r| ≤ 10*((u:ℤ)+1))
    (hp : D.P K.N x y) (hx : D.Reach K.N x u) (hd : K.l ∣ u) (ht : u < t) :
    D.Initial K (s^r • a • x) t ↔ D.Initial K (s^r • a • y) t := by
  apply and_congr_right
  intro h
  have hb := spacing ht hd h.2.1
  unfold Block Full
  apply forall_congr'
  intro w
  apply imp_congr_right
  intro hw
  apply imp_congr_right
  intro _
  apply forall_congr'
  intro v
  apply imp_congr_right
  intro hv
  rw [smul_smul (s^r),smul_smul (s^r),smul_smul,smul_smul]
  exact (hp.1 _ hx w (by omega)).onAt (hm.init hu hr hv)

end Log
end SolvableHyperfinite
end
end

/- Source module SolvableProof.Sync -/
section
set_option maxHeartbeats 1100000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise
variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X] [MeasurableConstSMul G X]

namespace Log

variable {D : Log G X} {x y z : X} {N M h t u n : ℕ} {g v : G}
variable {K : Key}

/-- No initial query at these nearby translates has opened by the common date. -/
def Early (D : Log G X) (K : Key) (a s : G) (x : X) (b : ℕ) :=
  ∀ r : ℤ, |r| ≤ 10 → ∀ t ≤ b, ¬D.Initial K (s^r • a • x) t

structure Sync (D : Log G X) (K : Key) (a s : G) (x y : X) (b : ℕ) : Prop where
  room : D.Room K a s
  base : K.n ≤ b
  mult : K.l ∣ b
  op : D.Opening K.N x b
  pass : D.P K.N x y
  left : D.Early K a s x b
  right : D.Early K a s y b

def Seen (D : Log G X) (K : Key) (x : X) (b h v : ℕ) :=
  h ≤ v ∧ (v = 0 ∨ (b ≤ v ∧ D.Reach K.N x v ∧ (h = 0 → K.l ∣ v)))

variable {a s : G} {r : ℤ} {b : ℕ}

theorem Sync.test (S : D.Sync K a s x y b) (hv : D.Seen K x b h u)
    (hr : |r| ≤ 10*((u:ℤ)+1)) (ht : u < t) :
    D.Ask K (s^r • a • x) h t ↔ D.Ask K (s^r • a • y) h t := by
  obtain ⟨hle,hz|⟨hl,hx,hd⟩⟩ := hv
  · have h0 : h = 0 := by omega
    rw [Ask, Ask, if_pos h0, if_pos h0]
    by_cases hb : b < t
    · exact S.room.initial S.base (by omega) S.pass (.start S.op) S.mult hb
    exact iff_of_false (S.left r (by omega) t (by omega)) (S.right r (by omega) t (by omega))
  · have hu := S.base.trans hl
    by_cases he : h = 0
    · rw [Ask,Ask,if_pos he,if_pos he]
      exact S.room.initial hu hr S.pass hx (hd he) ht
    rw [Ask,Ask,if_neg he,if_neg he]
    have ha := S.room.agree hu hle (r := r) (by omega) (S.pass.1 _ hx _ ht)
    exact ⟨ha.hit,ha.symm.hit⟩

theorem Sync.grow (S : D.Sync K a s x y b) (hv : D.Seen K x b h u)
    (hr : |r| ≤ 10*((u:ℤ)+1)) (ht : u < t) (ha : D.Ask K (s^r • a • x) h t) :
    D.Seen K x b t t ∧ D.Seen K x b h t := by
  have hd : h = 0 → K.l ∣ t := by
    intro e
    rw [Ask,if_pos e] at ha
    exact ha.1.2.1
  have h₁ : b < t ∧ D.Reach K.N x t := by
    obtain ⟨hle,hz|⟨hl,hx,_⟩⟩ := hv
    · have hb : b < t := by
        by_contra! hh
        rw [Ask,if_pos (show h = 0 by omega)] at ha
        exact S.left r (by omega) t hh ha
      exact ⟨hb,.renew (.start S.op) hb (S.room.update S.base (by omega) (by omega) ha)⟩
    · exact ⟨by omega,.renew hx ht (S.room.update (S.base.trans hl) hle hr ha)⟩
  exact ⟨⟨le_rfl,Or.inr ⟨h₁.1.le,h₁.2,by intro; omega⟩⟩,
    ⟨hv.1.trans ht.le,Or.inr ⟨h₁.1.le,h₁.2,hd⟩⟩⟩

def Sync.access (S : D.Sync K a s x y b) :
    Clock.Access (D.field K s (a • x)) (D.field K s (a • y)) where
  seen := D.Seen K x b
  start := ⟨le_rfl,Or.inl rfl⟩
  test := S.test
  grow := S.grow

theorem Sync.available (S : D.Sync K a s x y b) :
    Clock.Available S.access (D.table K s (a • x)) (D.table K s (a • y)) := by
  intro h t hv ht _ r hr
  by_cases hh : h = 0
  · simp only [table,glyph,dif_pos hh]
  · obtain ⟨hl,hx,_⟩ := hv.2.resolve_left hh
    exact (glyph_eq K.pos hh).mpr
      (S.room.agree (S.base.trans hl) le_rfl hr (S.pass.1 h hx t ht))

theorem Sync.same (S : D.Sync K a s x y b) (hx : D.Recurs x) :
    D.read K (a • x) = D.read K (a • y) ∧ D.paint K s (a • x) = D.paint K s (a • y) := by
  have he := Clock.transfer S.access ((hx.shift a).fair K s) S.available
  rw [reading_root,reading_root] at he
  exact he

end Log
end SolvableHyperfinite
end
end

/- Source module SolvableProof.FirstBlock -/
section
set_option maxHeartbeats 1100000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  [MeasurableConstSMul G X]

namespace Sys
variable {D : Sys G X} {x y z : X} {p q n m N M : ℕ} {a b g f s : G}

open Log

/-- Parameters fixed before any initial date is selected. -/
structure Window (D : Sys G X) (N p w : ℕ) where
  M : ℕ
  R : ℕ
  n : ℕ
  positive : 1 ≤ N
  lower : N ≤ M
  cost : 12^(p+p) ≤ M
  big : M+p+p+12*w ≤ R
  late : 2*M+N ≤ n
  enough : ∀ a s : G, D.L.len a ≤ w → D.L.len s ≤ w →
    ∀ K : Key, K.N = N → K.R = R → n ≤ K.n → D.Room K a s

theorem window_exists (D : Sys G X) (p w N : ℕ) (hN : 1 ≤ N) :
    Nonempty (Window D N p w) := by
  let M := max N (12^(p+p))
  let R := M+p+p+12*w
  choose f hf using fun a s => D.toLog.room_eventually a s N R
  let b := (disk D.L w).sup fun a => (disk D.L w).sup (f a)
  refine ⟨⟨M,R,2*M+N+b,hN,le_max_left _ _,le_max_right _ _,le_rfl,
    Nat.le_add_right _ _,?_⟩⟩
  intro a s ha hs K h₁ h₂ h₃
  have hb : f a s ≤ b :=
    (Finset.le_sup (f := f a) ((mem_disk _ _ _).mpr hs)).trans
      (Finset.le_sup (f := fun g => (disk D.L w).sup (f g)) ((mem_disk _ _ _).mpr ha))
  exact hf a s K h₁ h₂ (by omega)

variable {w t : ℕ}

def Window.key (W : Window D N p w) (i : Bool) : Key :=
  ⟨N,W.M+N,W.R,W.n,i,W.positive,by have := W.positive; omega,by have := W.late; omega⟩

def Window.candidate (W : Window D N p w) (x : X) (t : ℕ) :=
  W.n ≤ t ∧ W.M+N ∣ t ∧ ∃ y, D.U p x y ∧
    ∃ a : G, D.L.len a ≤ 12*w ∧ D.Block (a • y) t (W.M+N) W.R

def Window.firstDate (W : Window D N p w) (x : X) := first (W.candidate x)
def Window.choice (W : Window D N p w) (x : X) :=
  !parity (W.M+N) (W.firstDate x)

variable (W : Window D N p w)

theorem Window.available (x : X) : W.candidate x (W.firstDate x) := by
  obtain ⟨b,hb,h⟩ := (D.live x).full_late W.R (3*(W.M+N)) W.n
  obtain ⟨t,hl,hu,hp⟩ := (W.key false).soon b hb
  change b+(W.M+N) ≤ t at hl
  apply first_spec
  refine ⟨t,hp.1,hp.2.1,x,U.refl _ _ _,1,by rw [D.L.len_one]; omega,?_⟩
  rw [one_smul]
  exact fun _ hs ht => h _ (by omega) (ht.trans hu)

theorem Window.opening {x y : X} (hy : D.U p x y) :
    D.Opening N y (W.firstDate x) := by
  obtain ⟨ht,_,u,hu,v,hv,hb⟩ := W.available x
  obtain ⟨g,hg⟩ := hu.rev.join hy
  have hl := hg.len
  have hc := W.big
  have hd : W.M + D.L.len (g*v⁻¹) ≤ W.R := by
    have := D.L.len_mul g v⁻¹
    rw [D.L.len_inv] at this
    omega
  have hfull := hb.translate hd
  rw [mul_smul, inv_smul_smul] at hfull
  have hr := W.late
  have ho : D.Opening W.M (g • u) (W.firstDate x-N) :=
    ⟨by omega,hfull.part le_rfl (by omega) (by omega)⟩
  have hp := (hg.front.pass.larger W.cost).2
  have hn := W.lower
  have hm := W.positive
  refine ⟨by omega,?_⟩
  intro t hs hle a ha
  have he := hp _ (.start ho) t (by omega)
  have hu' := base_ball (D := D.toLog) (N := W.M) (h := W.firstDate x-N)
    (by omega) (ha.trans hn)
  exact (he.onAt hu').mp (hfull t (by omega) hle a (ha.trans hn))

theorem Window.early {x y : X} (hy : D.U p x y)
    (ha : D.L.len a ≤ w) (hs : D.L.len s ≤ w) (hg : D.L.len g ≤ w) :
    D.Early (W.key (W.choice x)) a s (g • y) (W.firstDate x) := by
  intro r hr t ht hi
  have h₁ : D.L.len (s^r*(a*g)) ≤ 12*w := by
    have hl : D.L.len (s^r) ≤ 10*w :=
      (length_zpow D.L s r).trans (Nat.mul_le_mul (by rw [abs_le] at hr; omega) hs)
    have := D.L.len_mul a g
    exact (D.L.len_mul _ _).trans (by omega)
  have hb := hi.2
  rw [smul_smul a,smul_smul] at hb
  have h₂ : W.candidate x t := ⟨hi.1.1,hi.1.2.1,y,hy,_,h₁,hb⟩
  have e := le_antisymm ht (first_le h₂)
  have h₃ : parity (W.M+N) t = !parity (W.M+N) (W.firstDate x) := hi.1.2.2
  rw [e] at h₃
  cases h : parity (W.M+N) (W.firstDate x) <;> simp [h] at h₃

end Sys
end SolvableHyperfinite
end
end

/- Source module SolvableProof.Transfer -/
section
set_option maxHeartbeats 1100000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  [MeasurableConstSMul G X]

namespace Sys
variable {D : Sys G X} {x y z : X} {p q n m N M : ℕ} {a b g f s : G}

variable [Countable G] [MeasurableEq X] {w : ℕ}
open Log

theorem Window.bm_choice (W : Window D N p w) : Measurable W.choice := by
  have hf : Measurable W.firstDate := by
    apply first_meas (r := W.candidate)
    intro t
    apply (BM.const _).conj
    apply (BM.const _).conj
    apply D.toAmbient.exists_of (f := id) measurable_id
    · exact fun _ _ h => h.1.ambient
    · intro f hf
      exact ((D.br_u _).pull measurable_id hf).conj
        (BM.ex fun g => (BM.const _).conj ((D.toLog.bm_block t _ _).pull
          ((measurable_const_smul g).comp hf)))
  exact count_map hf (fun t => !parity (W.M+N) t)

def Window.safe (W : Window D N p w) (q : ℕ) (i : Bool) (z : X) :=
  ∃ x, D.U q x z ∧ W.choice x = i

theorem Window.bm_safe (W : Window D N p w) (q : ℕ) (i : Bool) : BM (W.safe q i) :=
  D.toAmbient.exists_of (f := id) measurable_id (p := fun z x => D.U q x z ∧ W.choice x = i)
    (fun _ _ h => h.1.rev.ambient)
    (fun _ hf => ((D.br_u _).pull hf measurable_id).conj (BM.code (W.bm_choice.comp hf) i))

/-- One selection works for all comparisons starting in the requested
neighborhood. The target point may lie outside that neighborhood. -/
structure Transfer (D : Sys G X) (n N : ℕ) (T : Finset G) where
  pick : X → Bool
  bm_pick : Measurable pick
  good : Bool → X → Prop
  bm_good : ∀ i, BM (good i)
  covers : ∀ ⦃x z⦄, D.U n x z → good (pick x) z
  read : Bool → X → Clock.Reading
  color : Bool → G → X → Clock.Color
  bm_read : ∀ i, Measurable (read i)
  bm_color : ∀ i s, Measurable (color i s)
  works : ∀ i s x, color i s x = color i s (s • x) → read i x = read i (s • x)
  cost : ℕ
  bound : ∀ i ⦃x y⦄, read i x = read i y → D.P cost x y
  same : ∀ i ⦃z y g a s⦄, good i z → D.Move N z g y → g ∈ T → a ∈ T → s ∈ T →
    read i (a • y) = read i (a • g • z) ∧
    color i s (a • y) = color i s (a • g • z)

theorem transfer (D : Sys G X) (n N : ℕ) (T : Finset G) : Nonempty (Transfer D n N T) := by
  obtain ⟨b,hb⟩ := D.moves_bounded T N
  let w := T.sup D.L.len
  have hw : ∀ g ∈ T, D.L.len g ≤ w := fun _ h => Finset.le_sup (f := D.L.len) h
  obtain ⟨W⟩ := window_exists D (n+b) w (N+1) (by omega)
  refine ⟨{
    pick := W.choice
    bm_pick := W.bm_choice
    good := W.safe n
    bm_good := W.bm_safe n
    covers := fun _ _ h => ⟨_,h,rfl⟩
    read := fun i => D.read (W.key i)
    color := fun i => D.paint (W.key i)
    bm_read := fun i => D.toLog.bm_read _
    bm_color := fun i => D.toLog.bm_paint _
    works := fun _ _ x h => paint_eq (D.live x) h
    cost := (W.key false).bound
    bound := fun i x y h => read_p (K := W.key i) (D.live x) (D.live y) h
    same := ?_
  }⟩
  intro i z y g a s hz hy hg ha hs
  obtain ⟨x,hx,rfl⟩ := hz
  have hxy := hx.join (hb hg hy).u
  have hzx := hx.mono (show n ≤ n+b by omega)
  have he := W.early hxy (hw _ ha) (hw _ hs) (g := 1) (by rw [D.L.len_one]; omega)
  rw [one_smul] at he
  have hS : D.Sync (W.key (W.choice x)) a s y (g • z) (W.firstDate x) :=
    ⟨W.enough _ _ (hw _ ha) (hw _ hs) _ rfl rfl le_rfl,(W.available x).1,
      (W.available x).2.1,W.opening hxy,hy.pass.larger (Nat.le_succ _),
      he,W.early hzx (hw _ ha) (hw _ hs) (hw _ hg)⟩
  exact hS.same (D.live y)

end Sys
end SolvableHyperfinite
end
end

/- Source module SolvableProof.Scene -/
section
set_option maxHeartbeats 1400000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise IsMulCommutative
universe u v
variable {Γ G J : Type u} {X : Type v} [Group Γ] [Group G] [Group J]
  [MulAction Γ X] [MeasurableSpace X] [MeasurableConstSMul Γ X]
  {D : Sys Γ X} {H : Sys.Home D} {V : X → Prop}
  {π : Γ →* J} {φ : Γ →* G} {ρ : G →* J} {m n : ℕ}

namespace Charts
open Sys Sys.Merge
variable [Countable Γ] [MeasurableEq X] {I : Type} {Q : Job D I}

variable {P R : I → Finset Γ} {c : I → ℕ}
  {q N : ℕ} {M : Set (Subgroup Γ)} {x y : X} {g w v : Γ}

/-- The final observation contains a coordinate for every color test.
The list of sites includes both ends of all comparisons. -/
structure Scene (c : I → ℕ) (P R : I → Finset Γ) (M : Set (Subgroup Γ)) where
  B : Finset Γ
  one : 1 ∈ B
  symm : ∀ s ∈ B, s⁻¹ ∈ B
  ratios : ∀ i, ∀ v ∈ R i, ∀ w ∈ R i, ∀ k ∈ P i, w*k*v⁻¹ ∈ B
  q : ℕ
  enough : B.card+1 ≤ q
  code : (B → Clock.Color) ↪ Fin q
  a : Board c P R M B q
  U : Finset Γ
  H : Finset Γ
  C : Finset Γ
  F : Finset Γ
  mem : ∀ i, R i ⊆ U
  query : ∀ i j (z y : Name Γ q), (∀ v ∈ U, z v = y v) →
    (a.a i j).useAt z = (a.a i j).useAt y ∧ (a.a i j).rep z = (a.a i j).rep y
  sub : U ⊆ H
  moves : ∀ i, ∀ v ∈ U, ∀ k ∈ P i, v*k ∈ H
  sub' : H ⊆ C
  near : B*H ⊆ C
  shifts : ∀ i, P i ⊆ F
  centers : C ⊆ F
  colors : B ⊆ F
  words : ∀ v ∈ C, ∀ w ∈ C, v⁻¹*w ∈ F

theorem scene [Finite I] (Z : Chart c P R M) : Nonempty (Scene c P R M) := by
  letI := Fintype.ofFinite I
  let L := Finset.univ.biUnion R
  let V := Finset.univ.biUnion P
  have hL (i) : R i ⊆ L := fun _ h => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩
  have hV (i) : P i ⊆ V := fun _ h => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩
  let W := Z.T ∪ L*V*L⁻¹
  let B := symmList W
  have hB : Z.T ⊆ B := fun _ h => in_symmList (Finset.mem_union_left _ h)
  letI : Fintype (B → Clock.Color) := Fintype.ofFinite _
  let q := B.card+1+Fintype.card (B → Clock.Color)
  let code : (B → Clock.Color) ↪ Fin q :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (Nat.le_add_left _ _))
  have hq : B.card+1 ≤ q := Nat.le_add_right _ _
  let b := Z.board q ((Nat.add_le_add_right (Finset.card_le_card hB) _).trans hq)
  let a : Board c P R M B q :=
    ⟨b.a,b.cover,b.mem,fun i j K h z hz =>
      b.ok i j K h z ⟨hz.coset,fun _ hs => hz.detect (hB hs)⟩⟩
  let f (z : Name Γ q) (u : Σ i, Fin (c i)) :=
    ((a.a u.1 u.2).useAt z,(a.a u.1 u.2).rep z)
  obtain ⟨Y,hY⟩ := reads_pi (u := f) (fun u =>
    (a.a u.1 u.2).sr.pair (a.a u.1 u.2).rr)
  let U := L ∪ Y
  let H := U ∪ U*V
  let C := H ∪ B*H
  let F := (V ∪ C) ∪ (B ∪ C⁻¹*C)
  refine ⟨B,by simp [B,symmList],inv_symmList W,?_,q,hq,code,a,U,H,C,F,?_,?_,
    Finset.subset_union_left,?_,Finset.subset_union_left,Finset.subset_union_right,?_,?_,?_,?_⟩
  · intro i v hv w hw k hk
    exact in_symmList (Finset.mem_union_right _ (Finset.mul_mem_mul
      (Finset.mul_mem_mul (hL i hw) (hV i hk)) (Finset.inv_mem_inv (hL i hv))))
  · exact fun i => (hL i).trans Finset.subset_union_left
  · intro i j z y h
    have e := hY z y (fun g hg => by simpa only [Name.shift] using h g (Finset.mem_union_right _ hg))
    exact Prod.mk.inj (congrFun e ⟨i,j⟩)
  · exact fun i _ h _ k => Finset.mem_union_right _ (Finset.mul_mem_mul h (hV i k))
  · exact fun i => (hV i).trans (Finset.subset_union_left.trans Finset.subset_union_left)
  · exact Finset.subset_union_right.trans Finset.subset_union_left
  · exact Finset.subset_union_left.trans Finset.subset_union_right
  · exact fun _ h _ k => Finset.mem_union_right _
      (Finset.mem_union_right _ (Finset.mul_mem_mul (Finset.inv_mem_inv h) k))

end SolvableHyperfinite.Charts
end
end

/- Source module SolvableProof.Realize -/
section
set_option maxHeartbeats 1500000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise IsMulCommutative
universe u v
variable {Γ G J : Type u} {X : Type v} [Group Γ] [Group G] [Group J]
  [MulAction Γ X] [MeasurableSpace X] [MeasurableConstSMul Γ X]
  {D : Sys Γ X} {H : Sys.Home D} {V : X → Prop}
  {π : Γ →* J} {φ : Γ →* G} {ρ : G →* J} {m n : ℕ}

namespace Charts
open Sys Sys.Merge
variable [Countable Γ] [MeasurableEq X] {I : Type} {Q : Job D I}

variable {P R : I → Finset Γ} {c : I → ℕ}
  {q N : ℕ} {M : Set (Subgroup Γ)} {x y : X} {g w v : Γ}

namespace Scene

variable (Z : Scene c P R M) (W : Transfer D 0 N Z.F) (b : Bool)

def name (x : X) : Name Γ Z.q := ⟨fun g => Z.code (fun s => W.color b s.val (g • x))⟩

theorem name_bm (v : Γ) : Measurable (fun x => Z.name W b x v) :=
  count_map (measurable_pi_lambda _ (fun s : Z.B => (W.bm_color b s.val).comp
    (measurable_const_smul v))) Z.code

theorem agree (hx : W.good b x) (h : D.Move N x g y) (hg : g ∈ Z.F) (hv : v ∈ Z.C) :
    Z.name W b y v = Z.name W b x (v*g) ∧ W.read b (v • y) = W.read b ((v*g) • x) := by
  refine ⟨?_,by rw [mul_smul]; exact (W.same b hx h hg (Z.centers hv) (Z.colors Z.one)).1⟩
  apply congrArg Z.code
  funext s
  rw [mul_smul]
  exact (W.same b hx h hg (Z.centers hv) (Z.colors s.property)).2

theorem by_test (hs : w*v⁻¹ ∈ Z.B) (e : Z.name W b x v = Z.name W b x w) :
    W.read b (v • x) = W.read b (w • x) := by
  have h : W.color b (w*v⁻¹) (v • x) = W.color b (w*v⁻¹) (w • x) :=
    congrFun (Z.code.injective e) ⟨_,hs⟩
  have he : (w*v⁻¹) • v • x = w • x := by simp [mul_smul]
  exact (W.works b _ _ (by rwa [he])).trans (congrArg (W.read b) he)

def At (D : Sys Γ X) (N : ℕ) (x : X) :=
  ∀ g ∈ Z.F, g ∈ D.K x → D.Move N x g x

theorem valid (hx : W.good b x) (h : Z.At D N x) :
    ∃ z, Valid (D.K x) Z.B z ∧ ∀ v ∈ Z.H, z v = Z.name W b x v := by
  apply extend_one _ Z.symm Z.enough Z.H Z.C Z.sub' Z.near
  · intro v hv w hw he
    have hg := Z.words v hv w hw
    simpa only [mul_inv_cancel_left] using (Z.agree W b hx (h _ hg he) hg hv).1
  intro s hs v hv he
  have eq := Z.by_test W b (w := s*v) (by simpa using hs) he
  have hh := (W.bound b eq).shift v⁻¹
  rw [inv_smul_smul,←mul_smul] at hh
  exact (show D.Move _ x _ x from ⟨D.refl,hh⟩).goes

def selects (i : I) (j : Fin (c i)) (x : X) := (Z.a.a i j).useAt (Z.name W b x)

def representative (i : I) (j : Fin (c i)) (x : X) := (Z.a.a i j).rep (Z.name W b x)

def reading (i : I) (j : Fin (c i)) (x : X) :=
  W.read b (Z.representative W b i j x • x)

theorem separates (i : I) (j : Fin (c i)) (hx : W.good b x) (hr : Z.At D N x)
    (hm : D.K x ∈ M) (h : D.Move N x g y) (hg : g ∈ P i)
    (e : Z.selects W b i j x) (e' : Z.selects W b i j y) :
    Z.reading W b i j x = Z.reading W b i j y := by
  obtain ⟨z,hz,he⟩ := Z.valid W b hx hr
  let v := Z.representative W b i j x
  let w := Z.representative W b i j y
  have hv : v ∈ R i := Z.a.mem _ _ _ e
  have hw : w ∈ R i := Z.a.mem _ _ _ e'
  have h₁ := Z.query i j z (Z.name W b x) (fun u hu => he _ (Z.sub hu))
  have hg' := Z.shifts _ hg
  have h₂ := Z.query i j (g • z) (Z.name W b y) (by
    intro u hu
    exact (he _ (Z.moves i u hu _ hg)).trans
      (Z.agree W b hx h hg' (Z.sub' (Z.sub hu))).1.symm)
  have eq : z v = z (w*g) := by
    have ht := Z.a.ok i j _ hm z hz g (h₁.1.mpr e) (h₂.1.mpr e') hg
    rwa [h₁.2,h₂.2] at ht
  have hh := (he v (Z.sub (Z.mem i hv))).symm.trans
    (eq.trans (he _ (Z.moves i w (Z.mem i hw) g hg)))
  exact (Z.by_test W b (Z.ratios i v hv w hw g hg) hh).trans
    (Z.agree W b hx h hg' (Z.sub' (Z.sub (Z.mem i hw)))).2.symm

end Scene

end SolvableHyperfinite.Charts
end
end

/- Source module SolvableProof.FinalCell -/
section
set_option maxHeartbeats 1500000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise IsMulCommutative
universe u v
variable {Γ G J : Type u} {X : Type v} [Group Γ] [Group G] [Group J]
  [MulAction Γ X] [MeasurableSpace X] [MeasurableConstSMul Γ X]
  {D : Sys Γ X} {H : Sys.Home D} {V : X → Prop}
  {π : Γ →* J} {φ : Γ →* G} {ρ : G →* J} {m n : ℕ}

namespace Charts
open Sys Sys.Merge
variable [Countable Γ] [MeasurableEq X] {I : Type} {Q : Job D I}

variable {P R : I → Finset Γ} {c : I → ℕ}
  {q N : ℕ} {M : Set (Subgroup Γ)} {x y : X} {g w v : Γ}

namespace Scene

variable (Z : Scene c P R M) (W : Transfer D 0 N Z.F) (b : Bool)

def sample (x : X) : Z.U → Fin Z.q := fun u => Z.name W b x u.val

def restore (f : Z.U → Fin Z.q) : Name Γ Z.q :=
  ⟨fun g => if h : g ∈ Z.U then f ⟨g,h⟩ else ⟨0,lt_of_lt_of_le (Nat.succ_pos _) Z.enough⟩⟩

variable (i : I) (j : Fin (c i))

theorem bm_sample : Measurable (Z.sample W b) :=
  measurable_pi_lambda _ (fun _ => Z.name_bm W b _)

theorem restores (x : X) :
    (Z.a.a i j).useAt (Z.restore (Z.sample W b x)) = Z.selects W b i j x ∧
    (Z.a.a i j).rep (Z.restore (Z.sample W b x)) = Z.representative W b i j x :=
  Z.query i j _ _ (fun g hg => by simp [restore,hg,sample])

theorem bm_selects : BM (Z.selects W b i j) :=
  (BM.test (Z.bm_sample W b) (fun z => (Z.a.a i j).useAt (Z.restore z))).of_iff
    (fun x => iff_of_eq (Z.restores W b i j x).1)

theorem bm_reading : Measurable (Z.reading W b i j) := by
  have h := pick_meas (g := fun x f => W.read b ((Z.a.a i j).rep (Z.restore f) • x))
    (Z.bm_sample W b) (fun f => (W.bm_read b).comp (measurable_const_smul _))
  have e : (fun x => W.read b ((Z.a.a i j).rep (Z.restore (Z.sample W b x)) • x)) =
      Z.reading W b i j := funext fun x => by rw [(Z.restores W b i j x).2]; rfl
  exact e ▸ h

def domain (Q : Job D I) (x : X) := Q.dom x ∧ W.good b x ∧ Z.selects W b i j x

theorem bm_domain (Q : Job D I) : BM (Z.domain W b i j Q) :=
  Q.bm.conj ((W.bm_good b).conj (Z.bm_selects W b i j))

def cell (Q : Job D I) : Cell D.toAmbient where
  rel x y := Z.domain W b i j Q x ∧ Z.domain W b i j Q y ∧ Q.area i x y ∧
      Z.reading W b i j x = Z.reading W b i j y
  br := ((Z.bm_domain W b i j Q).pull measurable_fst).conj
    (((Z.bm_domain W b i j Q).pull measurable_snd).conj ((Q.area i).br.conj
      (BM.eq ((Z.bm_reading W b i j).comp measurable_fst)
        ((Z.bm_reading W b i j).comp measurable_snd))))
  ambient _ _ e := (Q.area i).ambient e.2.2.1
  rev _ _ e := ⟨e.2.1,e.1,(Q.area i).rev e.2.2.1,e.2.2.2.symm⟩
  join _ _ _ e h := ⟨e.1,h.2.1,(Q.area i).join e.2.2.1 h.2.2.1,e.2.2.2.trans h.2.2.2⟩

theorem dom (Q : Job D I) : (Z.cell W b i j Q).dom x ↔ Z.domain W b i j Q x :=
  ⟨fun h => h.1,fun h => ⟨h,h,(Q.area i).refl _,rfl⟩⟩

def shift (x y : X) := (Z.representative W b i j y)⁻¹ * Z.representative W b i j x

def bound := 2*W.cost+Z.U.sup D.L.len

theorem move (h : Z.cell W b i j Q x y) : D.Move (Z.bound W) x (Z.shift W b i j x y) y := by
  let v := Z.representative W b i j x
  let w := Z.representative W b i j y
  have hv : w ∈ R i := Z.a.mem _ _ _ h.2.1.2.2
  have ht : D.P W.cost (w • y) (v • x) := W.bound b h.2.2.2.symm
  have hh := ht.shift w⁻¹
  rw [inv_smul_smul,←mul_smul,D.L.len_inv] at hh
  exact ⟨(Q.area i).ambient h.2.2.1,
    hh.larger (Nat.add_le_add_left (Finset.le_sup (f := D.L.len) (Z.mem i hv)) _)⟩

theorem shift_mem (h : Z.cell W b i j Q x y) :
    Z.shift W b i j x y ∈ (R i)⁻¹ * R i := by
  exact Finset.mul_mem_mul (Finset.inv_mem_inv (Z.a.mem _ _ _ h.2.1.2.2)) (Z.a.mem _ _ _ h.1.2.2)

end Scene

end SolvableHyperfinite.Charts
end
end

/- Source module SolvableProof.RealAnswer -/
section
set_option maxHeartbeats 1500000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise IsMulCommutative
universe u v
variable {Γ G J : Type u} {X : Type v} [Group Γ] [Group G] [Group J]
  [MulAction Γ X] [MeasurableSpace X] [MeasurableConstSMul Γ X]
  {D : Sys Γ X} {H : Sys.Home D} {V : X → Prop}
  {π : Γ →* J} {φ : Γ →* G} {ρ : G →* J} {m n : ℕ}

namespace Charts
open Sys Sys.Merge
variable [Countable Γ] [MeasurableEq X] {I : Type} {Q : Job D I}

variable {P R : I → Finset Γ} {c : I → ℕ}
  {q N : ℕ} {M : Set (Subgroup Γ)} {x y : X} {g w v : Γ}

namespace Scene

variable (Z : Scene c P R M) (W : Transfer D 0 N Z.F) (b : Bool)

def index {k : ℕ} (he : n = 2*k) : (Bool × Fin k) ≃ Fin (1*n) :=
  Fintype.equivFinOfCardEq (by simp [he])

def layer (Q : Job D I) (i : I) (he : Q.count i = 2*c i) : Layer D (1*Q.count i) where
  F := ⟨fun j => Z.cell W ((index he).symm j).1 i ((index he).symm j).2 Q⟩
  cert x g y := ∃ b j, Z.cell W b i j Q x y ∧ Z.shift W b i j x y = g
  occurs := by
    rintro x g y ⟨b,j,h,_⟩
    refine ⟨index he (b,j),?_⟩
    simpa only [Equiv.symm_apply_apply]
  enough := fun j x y h => ⟨_,_,_,h,rfl⟩
  goes := by
    rintro x g y ⟨b,j,h,rfl⟩
    exact (Z.move W b i j h).goes

include W in
theorem answer (Q : Job D I) (hc : ∀ i, Q.count i = 2*c i)
    (ha : ∀ i, ∀ g ∈ Q.allow i, g ∈ P i)
    (hk : ∀ i, ∀ g ∈ (R i)⁻¹ * R i, g ∈ Q.keep i)
    (hh : ∀ x, Q.dom x → Z.At D N x ∧ D.K x ∈ M) {l : ℕ} (hl : l ≤ N) :
    ∃ Y : Answer Q 1, (∃ m, Y.Budget m) ∧ Y.Covers ∧ Y.Separates (D.Move l) := by
  let Y : Answer Q 1 := {
    layer := fun i => Z.layer W Q i (hc i)
    here := by
      rintro i x ⟨j,h⟩
      exact h.1.1
    area := by
      rintro i x g y ⟨b,j,h,_⟩
      exact h.2.2.1
    keep := by
      rintro i x g y ⟨b,j,h,rfl⟩
      exact hk _ _ (Z.shift_mem W b i j h)
  }
  refine ⟨Y,⟨Z.bound W,?_⟩,?_,?_⟩
  · rintro x g y ⟨i,b,j,h,rfl⟩
    exact Z.move W b i j h
  · apply Small.none
    rintro x ⟨hx,hn⟩
    apply hn
    obtain ⟨i,j,hj⟩ := Z.a.cover (Z.name W (W.pick x) x)
    refine ⟨i,index (hc i) (W.pick x,j),?_⟩
    have h := (Z.dom W (W.pick x) i j Q (x := x)).mpr ⟨hx,W.covers (U.refl D 0 x),hj⟩
    simp only [Y,layer,Equiv.symm_apply_apply]
    exact h
  · intro i r x g y hx hy hg hm he
    let a := (index (hc i)).symm r
    change (Z.cell W a.1 i a.2 Q).dom x at hx
    change (Z.cell W a.1 i a.2 Q).dom y at hy
    obtain ⟨ht,hk'⟩ := hh x hx.1.1
    exact ⟨hx.1,hy.1,he,Z.separates W a.1 i a.2 hx.1.2.1 ht hk' (hg.mono hl)
      (ha _ _ hm) hx.1.2.2 hy.1.2.2⟩

end Scene

end SolvableHyperfinite.Charts
end
end

/- Source module SolvableProof.Terminal -/
section
set_option maxHeartbeats 1400000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise IsMulCommutative
universe u v
variable {Γ G J : Type u} {X : Type v} [Group Γ] [Group G] [Group J]
  [MulAction Γ X] [MeasurableSpace X] [MeasurableConstSMul Γ X]
  {D : Sys Γ X} {H : Sys.Home D} {V : X → Prop}
  {π : Γ →* J} {φ : Γ →* G} {ρ : G →* J} {m n : ℕ}

namespace Charts
open Sys Sys.Merge
variable [Countable Γ] [MeasurableEq X] {I : Type} {Q : Job D I}

variable {P R : I → Finset Γ} {c : I → ℕ}
  {q N : ℕ} {M : Set (Subgroup Γ)} {x y : X} {g w v : Γ}

theorem terminal [Finite I] (hQ : Ready (MonoidHom.id Γ) Q)
    (hH : H.Heights Q.dom) : Plays H [] Q := by
  intro m C hC N
  obtain ⟨c,hc,h⟩ := hQ
  obtain ⟨P,hp,hP⟩ := request (hC.image (MonoidHom.id Γ)) Q
  obtain ⟨R,hr,⟨A⟩⟩ := h P hP
  obtain ⟨Z⟩ := scene A
  obtain ⟨t,ht⟩ := hH.tag Q.bm m Z.F
  letI := Fintype.ofFinite I
  let U := Finset.univ.biUnion (fun i => (R i)⁻¹ * R i)
  refine ⟨t,fun u => ⟨(U : Set Γ),U.finite_toSet,?_⟩⟩
  obtain ⟨W⟩ := transfer D 0 (N+u) Z.F
  refine Z.answer W (Q.refine H m C (U : Set Γ) t u) hc ?_ ?_ ?_ (Nat.le_add_right _ _)
  · exact fun i g hg => (hp i g).mpr ⟨g,hg,rfl⟩
  · intro i g hg
    refine ⟨?_,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hg⟩⟩
    obtain ⟨w,hw,v,hv,rfl⟩ := Finset.mem_mul.mp hg
    obtain ⟨a,ha,rfl⟩ := Finset.mem_inv.mp hw
    exact hr i v hv a ha _ rfl
  · intro x hx
    change Q.dom x ∧ t x = u at hx
    refine ⟨fun g hg hk => (ht x hx.1 g hg hk).mono (by omega),x,hx.1,?_⟩
    simp

end SolvableHyperfinite.Charts
end
end

/- Source module SolvableProof.Series -/
section
set_option maxHeartbeats 1400000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise IsMulCommutative
universe u v
variable {Γ G J : Type u} {X : Type v} [Group Γ] [Group G] [Group J]
  [MulAction Γ X] [MeasurableSpace X] [MeasurableConstSMul Γ X]
  {D : Sys Γ X} {H : Sys.Home D} {V : X → Prop}
  {π : Γ →* J} {φ : Γ →* G} {ρ : G →* J} {m n : ℕ}

abbrev Level (Γ : Type u) [Group Γ] (n : ℕ) := Γ ⧸ derivedSeries Γ n

def proj (Γ : Type u) [Group Γ] (n : ℕ) : Γ →* Level Γ n :=
  QuotientGroup.mk' (derivedSeries Γ n)

theorem onto (Γ : Type u) [Group Γ] (n : ℕ) : Function.Surjective (proj Γ n) :=
  QuotientGroup.mk'_surjective _

theorem proj_ker (Γ : Type u) [Group Γ] (n : ℕ) : (proj Γ n).ker = derivedSeries Γ n :=
  QuotientGroup.ker_mk' _

theorem by_ker (π : Γ →* J) (hφ : Function.Surjective φ) (h : φ.ker ≤ π.ker) :
    ∃ ρ : G →* J, ρ.comp φ = π := by
  let f (g : G) := π (hφ g).choose
  have e (x : Γ) : f (φ x) = π x := by
    apply inv_mul_eq_one.mp
    unfold f
    rw [←map_inv,←map_mul]
    apply h
    simp [MonoidHom.mem_ker,(hφ (φ x)).choose_spec]
  let ρ : G →* J := {
    toFun := f
    map_one' := by simpa using e 1
    map_mul' := by
      intro g a
      obtain ⟨x,rfl⟩ := hφ g
      obtain ⟨y,rfl⟩ := hφ a
      rw [←map_mul,e,e,e,map_mul]
  }
  exact ⟨ρ,MonoidHom.ext e⟩

theorem step_factor (hφ : Function.Surjective φ) (he : φ.ker = derivedSeries Γ (n+1)) :
    ∃ ρ : G →* Level Γ n, Function.Surjective ρ ∧ IsMulCommutative ρ.ker ∧
      ρ.comp φ = proj Γ n := by
  have hl : φ.ker ≤ (proj Γ n).ker := by
    rw [he,proj_ker]
    exact derivedSeries_antitone Γ (Nat.le_succ _)
  obtain ⟨ρ,e⟩ := by_ker _ hφ hl
  refine ⟨ρ,?_,?_,e⟩
  · intro w
    obtain ⟨x,rfl⟩ := onto Γ n w
    exact ⟨φ x, DFunLike.congr_fun e x⟩
  have hk : ρ.ker = (derivedSeries Γ n).map φ := by
    have h' := proj_ker Γ n
    rw [←e] at h'
    refine Eq.trans ?_ (congrArg (Subgroup.map φ) h')
    apply le_antisymm
    · intro g hg
      obtain ⟨x,rfl⟩ := hφ g
      exact ⟨x,hg,rfl⟩
    · rintro g ⟨x,hx,rfl⟩
      exact hx
  rw [hk,←Subgroup.commutator_self_eq_bot_iff,←Subgroup.map_commutator,
    ←derivedSeries_succ,←he]
  apply eq_bot_iff.mpr
  rintro g ⟨x,hx,rfl⟩
  exact Subgroup.mem_bot.mpr hx

theorem last_comm (h : derivedSeries Γ (n+1) = ⊥) :
    IsMulCommutative (derivedSeries Γ n) :=
  Subgroup.commutator_self_eq_bot_iff.mp h

theorem lower_level (Γ : Type u) [Group Γ] (n : ℕ) :
    derivedSeries (Level Γ n) n = ⊥ := by
  rw [←map_derivedSeries_eq (onto Γ n)]
  refine Eq.trans (congrArg (Subgroup.map (proj Γ n)) (proj_ker Γ n).symm) ?_
  apply eq_bot_iff.mpr
  rintro g ⟨x,hx,rfl⟩
  exact Subgroup.mem_bot.mpr hx

end SolvableHyperfinite
end
end

/- Source module SolvableProof.ChartTheorem -/
section
set_option maxHeartbeats 1500000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise IsMulCommutative
universe u v
variable {Γ G J : Type u} {X : Type v} [Group Γ] [Group G] [Group J]
  [MulAction Γ X] [MeasurableSpace X] [MeasurableConstSMul Γ X]
  {D : Sys Γ X} {H : Sys.Home D} {V : X → Prop}
  {π : Γ →* J} {φ : Γ →* G} {ρ : G →* J} {m n : ℕ}

namespace Charts
open Sys Sys.Merge
variable [Countable Γ] [MeasurableEq X] {I : Type} {Q : Job D I}

def Strategy (H : Home D) (V : X → Prop) (π : Γ →* J) :=
  ∃ ss : List (Scale Γ), ∀ {I : Type} [Finite I] (Q : Job D I),
    (∀ x, Q.dom x → V x) → Ready π Q → Plays H ss Q

theorem strategy_end (h : H.Heights V) : Strategy H V (MonoidHom.id Γ) := by
  refine ⟨[],?_⟩
  intro I _ Q hv hQ
  apply terminal hQ
  intro g m x
  obtain ⟨b,hb⟩ := h g m x
  exact ⟨b,fun y e hy => hb y e (hv y hy)⟩

theorem strategy_step [Countable G] [Countable J] [IsMulCommutative ρ.ker]
    (hρ : Function.Surjective ρ) (he : ρ.comp φ = π)
    (h : H.Lists V π) (hp : Strategy H V φ) : Strategy H V π := by
  subst π
  obtain ⟨ss,hs⟩ := hp
  let L := ProperIntegerLength.ofCountable G
  refine ⟨scale φ ρ.ker L :: ss,?_⟩
  intro I _ Q hv hQ
  have h' : H.Lists Q.dom (ρ.comp φ) := by
    intro u m x
    obtain ⟨F,hF⟩ := h u m x
    exact ⟨F,fun y e hy => hF y e (hv y hy)⟩
  intro m C hC
  obtain ⟨t,ht⟩ := descent hQ hρ h' L m C hC
  refine ⟨t,fun u => ?_⟩
  obtain ⟨B,hB,d,hd⟩ := ht u
  exact ⟨B,hB,d,hs _ (fun x hx => hv x hx.1) hd⟩

theorem strategy_derived [Countable G] (hφ : Function.Surjective φ)
    (he : φ.ker = derivedSeries Γ (m+1))
    (h : H.Lists V (proj Γ m)) (hp : Strategy H V φ) :
    Strategy H V (proj Γ m) := by
  letI : Countable (Level Γ m) := (onto Γ m).countable
  obtain ⟨ρ,hρ,ha,e⟩ := step_factor hφ he
  exact strategy_step hρ e h hp

/-- The finite-list criterion for a regular exhaustion of the record relation. -/
theorem criterion (hΓ : derivedSeries Γ (n+1) = ⊥)
    (hv : BM V) (hi : D.Inv V) (hh : H.Heights V)
    (hl : ∀ m, m ≤ n → H.Lists V (proj Γ m)) : D.Small V := by
  have st (k : ℕ) (hk : k ≤ n) : Strategy H V (proj Γ (n-k)) := by
    induction k with
    | zero =>
      rw [Nat.sub_zero]
      apply strategy_derived (φ := MonoidHom.id Γ) Function.surjective_id _ (hl _ le_rfl)
        (strategy_end hh)
      rw [hΓ]
      ext g
      simp
    | succ k ih =>
      let j := n-(k+1)
      letI : Countable (Level Γ (j+1)) := (onto Γ _).countable
      have h := ih (by omega)
      rw [show n-k = j+1 by unfold j; omega] at h
      exact strategy_derived (onto Γ (j+1)) (proj_ker Γ _) (hl j (by unfold j; omega)) h
  have h := st n le_rfl
  rw [Nat.sub_self] at h
  obtain ⟨ss,hs⟩ := h
  have he (g : Γ) : proj Γ 0 g = 1 := by
    apply MonoidHom.mem_ker.mp
    rw [proj_ker,derivedSeries_zero]
    trivial
  exact merge hv hi (hs _ (fun _ h => h) (first_ready D hv he))

end SolvableHyperfinite.Charts
end
end

/- Source module SolvableProof.Slots -/
section
set_option maxHeartbeats 1450000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise IsMulCommutative
universe u v
variable {Γ G J : Type u} {X : Type v} [Group Γ] [Group G] [Group J]
  [MulAction Γ X] [MeasurableSpace X] [MeasurableConstSMul Γ X]
  {D : Sys Γ X} {H : Sys.Home D} {V : X → Prop}
  {π : Γ →* J} {φ : Γ →* G} {ρ : G →* J} {m n : ℕ}

namespace Parallel
open Sys Charts
variable [Countable Γ] [MeasurableEq X] [Countable J]
  [MeasurableSpace J] [MeasurableSingletonClass J] [MeasurableEq J]
  {p q s t k b : ℕ} {i : Bool} {x y z : X} {a f g l : Γ} {u w : J}

def product (D : Sys Γ X) (J : Type u) [Group J] [Countable J] [MeasurableSpace J] :
    Ambient (X × J) := by
  let A := D.toAmbient
  refine Ambient.ofMap (fun z w => A.link z.1 w.1) ⟨fun _ => A.refl,
    fun h => A.rev h,fun h k => A.join h k⟩
    (fun i : ℕ × J => fun z => (A.move i.1 z.1,i.2))
    (fun i => ((A.bm_move i.1).comp measurable_fst).prodMk measurable_const) ?_
  rintro ⟨x,v⟩ ⟨y,w⟩
  constructor
  · intro h
    obtain ⟨n,hn⟩ := (A.enum x y).mp h
    exact ⟨(n,w),Prod.ext hn rfl⟩
  · rintro ⟨⟨n,a⟩,h⟩
    exact (A.enum _ _).mpr ⟨n,congrArg Prod.fst h⟩

/-- Choice of addresses and lifts. -/
structure Config (D : Sys Γ X) (π : Γ →* J) where
  σ : J → Γ
  lift : ∀ v, π (σ v) = v
  one : σ 1 = 1
  L : ProperIntegerLength J

theorem configure (D : Sys Γ X) (hπ : Function.Surjective π) : Nonempty (Config D π) := by
  let σ (u : J) := if u = 1 then 1 else (hπ u).choose
  refine ⟨σ,?_,by simp [σ],ProperIntegerLength.ofCountable J⟩
  intro u
  by_cases h : u = 1
  · simp [σ,h]
  · simp [σ,h,(hπ u).choose_spec]

def width (p : ℕ) := 10*(p+1)^3

theorem width_mono : Monotone width := by
  intro a b h
  unfold width
  gcongr

theorem act (D : Sys Γ X) (g : Γ) (x : X) : D.J (D.L.len g+1) x g (g • x) :=
  (D.action g x 0).j (by omega) (by omega)

variable (C : Config D π)

namespace Config

def addr (p : ℕ) := disk C.L (width p)

def h (p : ℕ) := (C.addr p).sup (fun v => D.L.len (C.σ v)+1)

def Λ (p : ℕ) := band π.ker D.L (C.h p+p+C.h p)

def value (z : X × J) := C.σ z.2 • z.1

theorem bm_value : Measurable C.value :=
  pick_meas (g := fun x v => C.σ v • x.1) measurable_snd
    (fun v => (measurable_const_smul _).comp measurable_fst)

theorem at_one (x : X) : C.value (x,1) = x := by simp [value,C.one]

theorem mem (u : J) (p : ℕ) : u ∈ C.addr p ↔ C.L.len u ≤ width p := mem_disk _ _ _

theorem root (p : ℕ) : 1 ∈ C.addr p :=
  (C.mem _ _).mpr (by rw [C.L.len_one]; exact Nat.zero_le _)

theorem up (hp : p ≤ q) : C.addr p ⊆ C.addr q :=
  fun _ h => (C.mem _ _).mpr (((C.mem _ _).mp h).trans (width_mono hp))

theorem hmono (hp : p ≤ q) : C.h p ≤ C.h q :=
  Finset.sup_mono (C.up hp)

theorem grow (hp : p ≤ q) : C.Λ p ≤ C.Λ q :=
  band_mono (Nat.add_le_add (Nat.add_le_add (C.hmono hp) hp) (C.hmono hp))

theorem cross (x : X) (hu : u ∈ C.addr p) :
    D.J (C.h p) x (C.σ u) (C.value (x,u)) :=
  (act D _ _).mono (Finset.le_sup (f := fun v => D.L.len (C.σ v)+1) hu)

theorem to_slot (hu : u ∈ C.addr p) (hw : w ∈ C.addr p) (e : D.J s x g y) :
    D.J (C.h p+s+C.h p) (C.value (x,u)) (C.σ w*g*(C.σ u)⁻¹) (C.value (y,w)) := by
  simpa only [mul_assoc] using ((C.cross x hu).rev.join e).join (C.cross y hw)

theorem to_root (hu : u ∈ C.addr p) (hw : w ∈ C.addr p)
    (e : D.J s (C.value (x,u)) l (C.value (y,w))) :
    D.J (C.h p+s+C.h p) x ((C.σ w)⁻¹*l*C.σ u) y := by
  simpa only [mul_assoc] using ((C.cross x hu).join e).join (C.cross y hw).rev

theorem across (hu : u*π g ∈ C.addr p) (hw : u ∈ C.addr p) (e : D.J p x g y) :
    ∃ l ∈ C.Λ p, D.J (C.h p+p+C.h p) (C.value (x,u*π g)) l (C.value (y,u)) := by
  have h := C.to_slot hu hw e
  refine ⟨_,band_mem ?_ h.len,h⟩
  simp [MonoidHom.mem_ker,C.lift]

end Config

end Parallel
end SolvableHyperfinite
end
end

/- Source module SolvableProof.Panel -/
section
set_option maxHeartbeats 1600000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise IsMulCommutative
universe u v
variable {Γ G J : Type u} {X : Type v} [Group Γ] [Group G] [Group J]
  [MulAction Γ X] [MeasurableSpace X] [MeasurableConstSMul Γ X]
  {D : Sys Γ X} {H : Sys.Home D} {V : X → Prop}
  {π : Γ →* J} {φ : Γ →* G} {ρ : G →* J} {m n : ℕ}

namespace Parallel
open Sys Charts
variable [Countable Γ] [MeasurableEq X] [Countable J]
  [MeasurableSpace J] [MeasurableSingletonClass J] [MeasurableEq J]
  {p q s t k b : ℕ} {i : Bool} {x y z : X} {a f g l : Γ} {u w : J}

variable {C : Config D π} {r : ℕ} {α β γ : X × J}

/-- An auxiliary family is indexed by a positive choice. The complementary
domain has index none. Its test list is contained in the horizontal subgroup. -/
structure Panel (A : Subgroup Γ) (k : ℕ) (F S : Finset Γ) where
  q : ℕ
  R : Finset Γ
  T : Finset Γ
  code : (T → Clock.Color) ↪ Fin q
  one : 1 ∈ T
  ratios : ∀ v ∈ R, ∀ w ∈ R, ∀ g ∈ S, w*g*v⁻¹ ∈ T
  piece : Option (Fin k) → Piece Γ q
  mem : ∀ i z, (piece i).useAt z → (piece i).rep z ∈ R
  clear : ∀ z, (∀ i, ¬ (piece (some i)).useAt z) → (piece none).useAt z
  horiz : ∀ z, (piece none).useAt z → (piece none).rep z ∈ A
  ok : ∀ i z g, (piece i).On (i.elim F (fun _ => S)) z g
  U : Finset Γ
  sub : R ⊆ U
  localize : ∀ i (z y : Name Γ q), (∀ v ∈ U, z v = y v) →
    (piece i).useAt z = (piece i).useAt y ∧ (piece i).rep z = (piece i).rep y

theorem panel [IsMulCommutative π.ker] (C : Config D π) (p : ℕ) (F S : Finset Γ)
    (hF : ∀ g ∈ F, g ∈ C.Λ p) :
    Nonempty (Panel (C.Λ p) (Grid.size (C.Λ p)) F S) := by
  obtain ⟨R,Y,hR,_,hr⟩ := Grid.grid (A := π.ker) (D := C.Λ p) band_le (band_fg _ _ _) F S hF
  let V := R ∪ Y
  let T := insert 1 (V*S*V⁻¹)
  letI : Fintype (T → Clock.Color) := Fintype.ofFinite _
  let q := Fintype.card (T → Clock.Color)
  let k := Grid.size (C.Λ p)
  obtain ⟨a⟩ := hr (Name Γ q) (Fin q) Name.see
  let clear (z : Name Γ q) := ∀ i, ¬ (a.extra i).supp z
  have hc : Reads Γ Name.see clear :=
    (reads_pi (u := fun z i => (a.extra i).supp z) (fun i => (a.extra i).sr)).comp
      (fun f => ∀ i, ¬f i)
  let b : Option (Fin k) → Piece Γ q
    | none => ⟨clear,a.rep,hc,a.rr⟩
    | some i => ⟨(a.extra i).supp,(a.extra i).rep,(a.extra i).sr,(a.extra i).rr⟩
  let f (z : Name Γ q) (i : Option (Fin k)) := ((b i).useAt z,(b i).rep z)
  obtain ⟨U,hU⟩ := reads_pi (u := f) (fun i => (b i).sr.pair (b i).rr)
  refine ⟨q,V,T,(Fintype.equivFin _).toEmbedding,Finset.mem_insert_self _ _,?_,b,?_,
    fun _ h => h,fun z _ => hR _ (a.mem z),?_,V ∪ U,Finset.subset_union_left,?_⟩
  · exact fun _ hv _ hw _ hg => Finset.mem_insert_of_mem (Finset.mul_mem_mul
      (Finset.mul_mem_mul hw hg) (Finset.inv_mem_inv hv))
  · rintro (_|i) z hz
    · exact Finset.mem_union_left _ (a.mem z)
    · exact Finset.mem_union_right _ ((a.extra i).inList z hz)
  · rintro (_|i) z g hx hy hg
    · simpa only [b,←mul_smul,Name.shift] using a.agree z g hg hx hy
    · simpa only [b,←mul_smul,Name.shift] using (a.extra i).same z g hg hx hy
  · intro i z y h
    have e := hU z y (fun g hg => by simpa only [Name.shift] using h _ (Finset.mem_union_right _ hg))
    exact Prod.mk.inj (congrFun e i)

end Parallel
end SolvableHyperfinite
end
end

/- Source module SolvableProof.ParallelView -/
section
set_option maxHeartbeats 1600000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise IsMulCommutative
universe u v
variable {Γ G J : Type u} {X : Type v} [Group Γ] [Group G] [Group J]
  [MulAction Γ X] [MeasurableSpace X] [MeasurableConstSMul Γ X]
  {D : Sys Γ X} {H : Sys.Home D} {V : X → Prop}
  {π : Γ →* J} {φ : Γ →* G} {ρ : G →* J} {m n : ℕ}

namespace Parallel
open Sys Charts
variable [Countable Γ] [MeasurableEq X] [Countable J]
  [MeasurableSpace J] [MeasurableSingletonClass J] [MeasurableEq J]
  {p q s t k b : ℕ} {i : Bool} {x y z : X} {a f g l : Γ} {u w : J}

variable {C : Config D π} {r : ℕ} {α β γ : X × J}

variable {A : Subgroup Γ} {F : Finset Γ}

def rangeTest (C : Config D π) (p r : ℕ) (Z : Panel A k F (disk D.L r)) :=
  disk D.L (C.h p+r+C.h p) ∪ (Z.U * (C.addr p).image C.σ) ∪ Z.T

structure View (C : Config D π) (p r b : ℕ) (Z : Panel A k F (disk D.L r)) where
  W : Transfer D b (12^(C.h p+r+C.h p)) (rangeTest C p r Z)

theorem view (C : Config D π) (p r b : ℕ) (Z : Panel A k F (disk D.L r)) :
    Nonempty (View C p r b Z) := by
  obtain ⟨W⟩ := transfer D b (12^(C.h p+r+C.h p)) (rangeTest C p r Z)
  exact ⟨⟨W⟩⟩

variable {Z : Panel A k F (disk D.L r)}

namespace View

variable (E : View C p r b Z) (i : Bool)

def name (α : X × J) : Name Γ Z.q :=
  ⟨fun g => Z.code fun s => E.W.color i s.val (g • C.value α)⟩

def selected (d : Option (Fin k)) (α : X × J) := (Z.piece d).useAt (E.name i α)

def rep (d : Option (Fin k)) (α : X × J) := (Z.piece d).rep (E.name i α)

def label (d : Option (Fin k)) (α : X × J) := E.W.read i (E.rep i d α • C.value α)

def sample (α : X × J) : Z.U → Fin Z.q := fun v => E.name i α v.val

def restore (Z : Panel A k F (disk D.L r)) (f : Z.U → Fin Z.q) : Name Γ Z.q :=
  ⟨fun g => if h : g ∈ Z.U then f ⟨g,h⟩ else Z.code default⟩

theorem bm_sample : Measurable (E.sample i) :=
  measurable_pi_lambda _ (fun v =>
    count_map (measurable_pi_lambda _ (fun s : Z.T => (E.W.bm_color i s.val).comp
      ((measurable_const_smul v.val).comp C.bm_value))) Z.code)

variable (d : Option (Fin k))

theorem restores (α : X × J) :
    (Z.piece d).useAt (restore Z (E.sample i α)) = E.selected i d α ∧
    (Z.piece d).rep (restore Z (E.sample i α)) = E.rep i d α :=
  Z.localize d _ _ (fun g hg => by simp [restore,hg,sample])

theorem bm_selected : BM (E.selected i d) :=
  (BM.test (E.bm_sample i) (fun f => (Z.piece d).useAt (restore Z f))).of_iff
    (fun x => iff_of_eq (E.restores i d x).1)

theorem bm_label : Measurable (E.label i d) := by
  have h := pick_meas (g := fun x f => E.W.read i ((Z.piece d).rep (restore Z f) • C.value x))
    (E.bm_sample i) (fun f => (E.W.bm_read i).comp
      ((measurable_const_smul _).comp C.bm_value))
  have e : (fun x => E.W.read i ((Z.piece d).rep (restore Z (E.sample i x)) • C.value x)) =
      E.label i d := funext fun x => by rw [(E.restores i d x).2]; rfl
  exact e ▸ h

theorem matched (hx : E.W.good i x) (hu : u ∈ C.addr p) (hw : w ∈ C.addr p)
    (h : D.J r (C.value (x,u)) l (C.value (y,w))) (ha : a ∈ Z.U) :
    E.name i (y,w) a = E.name i (x,u) (a*l) ∧
    E.W.read i (a • C.value (y,w)) = E.W.read i ((a*l) • C.value (x,u)) := by
  have hr := C.to_root hu hw h
  have hg : (C.σ w)⁻¹*l*C.σ u ∈ rangeTest C p r Z :=
    Finset.mem_union_left _ (Finset.mem_union_left _ hr.disk)
  have hv : a*C.σ w ∈ rangeTest C p r Z := Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mul_mem_mul ha (Finset.mem_image_of_mem _ hw)))
  have hh (s : Γ) (hs : s ∈ Z.T) :=
    E.W.same i hx hr.front hg hv (Finset.mem_union_right _ hs)
  refine ⟨?_,?_⟩
  · apply congrArg Z.code
    funext s
    simpa [Config.value,mul_smul] using (hh _ s.property).2
  · simpa [Config.value,mul_smul] using (hh _ Z.one).1

theorem by_test (hs : f*a⁻¹ ∈ Z.T) (e : E.name i α a = E.name i α f) :
    E.W.read i (a • C.value α) = E.W.read i (f • C.value α) := by
  have h : E.W.color i (f*a⁻¹) (a • C.value α) = E.W.color i (f*a⁻¹) (f • C.value α) :=
    congrFun (Z.code.injective e) ⟨_,hs⟩
  have he : (f*a⁻¹) • a • C.value α = f • C.value α := by simp [mul_smul]
  exact (E.W.works i _ _ (by rwa [he])).trans (congrArg (E.W.read i) he)

end View

end Parallel
end SolvableHyperfinite
end
end

/- Source module SolvableProof.SlotCell -/
section
set_option maxHeartbeats 1700000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise IsMulCommutative
universe u v
variable {Γ G J : Type u} {X : Type v} [Group Γ] [Group G] [Group J]
  [MulAction Γ X] [MeasurableSpace X] [MeasurableConstSMul Γ X]
  {D : Sys Γ X} {H : Sys.Home D} {V : X → Prop}
  {π : Γ →* J} {φ : Γ →* G} {ρ : G →* J} {m n : ℕ}

namespace Parallel
open Sys Charts
variable [Countable Γ] [MeasurableEq X] [Countable J]
  [MeasurableSpace J] [MeasurableSingletonClass J] [MeasurableEq J]
  {p q s t k b : ℕ} {i : Bool} {x y z : X} {a f g l : Γ} {u w : J}

variable {C : Config D π} {r : ℕ} {α β γ : X × J}

variable {A : Subgroup Γ} {F : Finset Γ} {Z : Panel A k F (disk D.L r)}

scoped instance prodEq {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    [MeasurableEq U] [MeasurableEq V] : MeasurableEq (U × V) := by
  constructor
  change BM fun p : (U × V) × (U × V) => p.1 = p.2
  have h : BM (fun p : (U × V) × (U × V) => p.1.1 = p.2.1) :=
    BM.eq (measurable_fst.comp measurable_fst) (measurable_fst.comp measurable_snd)
  have h' : BM (fun p : (U × V) × (U × V) => p.1.2 = p.2.2) :=
    BM.eq (measurable_snd.comp measurable_fst) (measurable_snd.comp measurable_snd)
  exact (h.conj h').of_iff (fun _ => Prod.ext_iff.symm)

namespace View

variable (E : View C p r b Z) (i : Bool) (d : Option (Fin k))

def here (α : X × J) := E.W.good i α.1 ∧ α.2 ∈ C.addr p ∧ E.selected i d α

theorem bm_here : BM (E.here i d) :=
  ((E.W.bm_good i).pull measurable_fst).conj
    ((BM.test measurable_snd (· ∈ C.addr p)).conj (E.bm_selected i d))

def cell : Cell (product D J) :=
  Cell.label _ (E.bm_here i d) (E.bm_label i d)

theorem dom : (E.cell i d).dom α ↔ E.here i d α :=
  ⟨fun h => h.1,fun h => ⟨h,h,D.refl,rfl⟩⟩

theorem same (hx : E.here i d α) (hy : E.here i d β)
    (h : D.J r (C.value α) l (C.value β))
    (hl : l ∈ d.elim F (fun _ => disk D.L r)) : E.cell i d α β := by
  obtain ⟨x,u⟩ := α
  obtain ⟨y,w⟩ := β
  have hu : u ∈ C.addr p := hx.2.1
  have hw : w ∈ C.addr p := hy.2.1
  have e := Z.localize d (E.name i (y,w)) (l • E.name i (x,u))
    (fun _ h' => (E.matched i hx.1 hu hw h h').1)
  have he := Z.ok d (E.name i (x,u)) l hx.2.2 (e.1.mp hy.2.2) hl
  rw [←e.2] at he
  have h₁ := Z.mem d _ hx.2.2
  have h₂ := Z.mem d _ hy.2.2
  refine ⟨hx,hy,(C.to_root hu hw h).front.ambient,?_⟩
  exact (E.by_test i (Z.ratios _ h₁ _ h₂ l h.disk) he).trans
    (E.matched i hx.1 hu hw h (Z.sub h₂)).2.symm

def limit := (Z.R.sup (fun g => D.L.len g+1)) + (2*E.W.cost+1) +
  (Z.R.sup (fun g => D.L.len g+1))

theorem back (h : E.cell i d α β) :
    D.J E.limit (C.value α) ((E.rep i d β)⁻¹ * E.rep i d α) (C.value β) := by
  let v := E.rep i d α
  let w := E.rep i d β
  have h₁ : v ∈ Z.R := Z.mem _ _ h.1.2.2
  have h₂ : w ∈ Z.R := Z.mem _ _ h.2.1.2.2
  let m := Z.R.sup (fun g => D.L.len g+1)
  have a : D.J m (C.value α) v (v • C.value α) :=
    (act D _ _).mono (Finset.le_sup (f := fun g => D.L.len g+1) h₁)
  have c : D.J m (C.value β) w (w • C.value β) :=
    (act D _ _).mono (Finset.le_sup (f := fun g => D.L.len g+1) h₂)
  have e : D.link (C.value α) (C.value β) :=
    D.toAmbient.join (D.toAmbient.rev (D.orbit _ _))
      (D.toAmbient.join h.2.2.1 (D.orbit _ _))
  have g : D.Move E.W.cost (v • C.value α) 1 (w • C.value β) := by
    refine ⟨D.toAmbient.join a.rev.front.ambient (D.toAmbient.join e c.front.ambient),?_⟩
    rw [one_smul]
    exact E.W.bound i h.2.2.2.symm
  have j := g.j (p := 2*E.W.cost+1) (by omega) (by rw [D.L.len_one]; omega)
  have hh := (a.join j).join c.rev
  rw [one_mul] at hh
  exact hh

theorem bound (h : E.cell i d α β) : D.U (C.h p+E.limit+C.h p) α.1 β.1 :=
  (C.to_root h.1.2.1 h.2.1.2.1 (E.back i d h)).u

theorem horizontal (h : E.cell i none α β) :
    ∃ l ∈ A, D.J E.limit (C.value α) l (C.value β) :=
  ⟨_,A.mul_mem (A.inv_mem (Z.horiz _ h.2.1.2.2)) (Z.horiz _ h.1.2.2),E.back i none h⟩

end View

end Parallel
end SolvableHyperfinite
end
end

/- Source module SolvableProof.Project -/
section
set_option maxHeartbeats 1600000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise IsMulCommutative
universe u v
variable {Γ G J : Type u} {X : Type v} [Group Γ] [Group G] [Group J]
  [MulAction Γ X] [MeasurableSpace X] [MeasurableConstSMul Γ X]
  {D : Sys Γ X} {H : Sys.Home D} {V : X → Prop}
  {π : Γ →* J} {φ : Γ →* G} {ρ : G →* J} {m n : ℕ}

namespace Parallel
open Sys Charts
variable [Countable Γ] [MeasurableEq X] [Countable J]
  [MeasurableSpace J] [MeasurableSingletonClass J] [MeasurableEq J]
  {p q s t k b : ℕ} {i : Bool} {x y z : X} {a f g l : Γ} {u w : J}

variable {C : Config D π} {r : ℕ} {α β γ : X × J}

def Compatible (Y : Cell (product D J)) (s : ℕ) :=
  ∀ ⦃α β⦄, Y.dom α → Y.dom β → D.U s α.1 β.1 → Y α β

variable {Y : Cell (product D J)}

def project (h : Compatible Y s) : Cell D.toAmbient where
  rel x y := ∃ v w, Y (x,v) (y,w)
  br := BM.ex (fun v => BM.ex (fun w => Y.br.pull
    (measurable_fst.prodMk measurable_const) (measurable_snd.prodMk measurable_const)))
  ambient _ _ e := by obtain ⟨v,w,a⟩ := e; exact Y.ambient a
  rev _ _ e := by obtain ⟨v,w,a⟩ := e; exact ⟨w,v,Y.rev a⟩
  join _ _ _ e f := by
    obtain ⟨v,w,a⟩ := e
    obtain ⟨u,r,c⟩ := f
    exact ⟨v,r,Y.join a (Y.join (h (Y.dst a) (Y.src c) (U.refl _ _ _)) c)⟩

theorem project_dom (h : Compatible Y s) : (project h).dom x ↔ ∃ u, Y.dom (x,u) :=
  ⟨fun ⟨v,w,a⟩ => ⟨v,Y.src a⟩,fun ⟨v,a⟩ => ⟨v,v,a⟩⟩

theorem project_apart (h : Compatible Y s) : (project h).Apart (D.U s) := by
  intro x y hx hy e
  obtain ⟨v,a⟩ := (project_dom h).mp hx
  obtain ⟨w,c⟩ := (project_dom h).mp hy
  exact ⟨v,w,h a c e⟩

def number (k : ℕ) : (Bool × Fin k) ≃ Fin (2*k) :=
  Fintype.equivFinOfCardEq (by simp)

variable {A : Subgroup Γ} {F : Finset Γ} {Z : Panel A k F (disk D.L r)}

namespace View

variable (E : View C p r b Z) (hs : C.h p+s+C.h p ≤ r)

include hs in
theorem compatible (i : Bool) (d : Fin k) : Compatible (E.cell i (some d)) s := by
  rintro ⟨x,u⟩ ⟨y,w⟩ hx hy ⟨g,hg⟩
  have h := (C.to_slot hx.1.2.1 hy.1.2.1 hg).mono hs
  exact E.same i (some d) hx.1 hy.1 h h.disk

def aux (hs : C.h p+s+C.h p ≤ r) : Batch D.toAmbient (2*k) :=
  ⟨fun j => project (E.compatible hs ((number k).symm j).1 ((number k).symm j).2)⟩

theorem apart : (E.aux hs).Apart (D.U s) := fun j => project_apart (E.compatible hs ((number k).symm j).1 ((number k).symm j).2)

theorem aux_bound (h : (E.aux hs).test x y) : D.U (C.h p+E.limit+C.h p) x y := by
  rcases h with rfl|⟨d,u,w,e⟩
  · exact U.refl _ _ _
  exact E.bound _ _ e

theorem residual (h : ¬ (E.aux hs).dom x) (he : E.W.good i x) (hu : u ∈ C.addr p) :
    E.here i none (x,u) := by
  refine ⟨he,hu,Z.clear _ ?_⟩
  intro d hd
  apply h
  refine ⟨number k (i,d),?_⟩
  simp only [aux,Equiv.symm_apply_apply]
  exact (project_dom _).mpr ⟨u,(E.dom _ _).mpr ⟨he,hu,hd⟩⟩

end View

end Parallel
end SolvableHyperfinite
end
end

/- Source module SolvableProof.HorizontalTrial -/
section
set_option maxHeartbeats 1600000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise IsMulCommutative
universe u v
variable {Γ G J : Type u} {X : Type v} [Group Γ] [Group G] [Group J]
  [MulAction Γ X] [MeasurableSpace X] [MeasurableConstSMul Γ X]
  {D : Sys Γ X} {H : Sys.Home D} {V : X → Prop}
  {π : Γ →* J} {φ : Γ →* G} {ρ : G →* J} {m n : ℕ}

namespace Parallel
open Sys Charts
variable [Countable Γ] [MeasurableEq X] [Countable J]
  [MeasurableSpace J] [MeasurableSingletonClass J] [MeasurableEq J]
  {p q s t k b : ℕ} {i : Bool} {x y z : X} {a f g l : Γ} {u w : J}

variable {C : Config D π} {r : ℕ} {α β γ : X × J}

def radius (b p : ℕ) := b+p+b

structure Trial (C : Config D π) (p b s : ℕ) where
  aux : Batch D.toAmbient (2*Grid.size (C.Λ p))
  sep : aux.Apart (D.U s)
  d : ℕ
  bounded : ∀ ⦃x y⦄, aux.test x y → D.U d x y
  R : Bool → Cell (product D J)
  cost : ℕ
  level : ∀ i ⦃α β⦄, R i α β → D.U cost α.1 β.1 ∧
    ∃ l ∈ C.Λ p, D.J cost (C.value α) l (C.value β)
  pick : X → Bool
  bm : Measurable pick
  near : ∀ ⦃x y u⦄, D.U (radius b p) x y → ¬ aux.dom y → u ∈ C.addr p →
    (R (pick x)).dom (y,u)
  old : ∀ i ⦃α β⦄, (R i).dom α → (R i).dom β →
    (∃ l ∈ C.Λ p, D.J b (C.value α) l (C.value β)) → R i α β
  lift : ∀ i ⦃x g y u⦄, D.J p x g y → (R i).dom (x,u*π g) → (R i).dom (y,u) →
    R i (x,u*π g) (y,u)

theorem trial [IsMulCommutative π.ker] (C : Config D π) (p b s : ℕ) :
    Nonempty (Trial C p b s) := by
  let r := C.h p+p+C.h p + b + (C.h p+s+C.h p)
  let F := (disk D.L r).filter (· ∈ C.Λ p)
  obtain ⟨Z⟩ := panel C p F (disk D.L r) (fun _ h => (Finset.mem_filter.mp h).2)
  obtain ⟨E⟩ := view C p r (radius b p) Z
  have hs : C.h p+s+C.h p ≤ r := by unfold r; omega
  have same (i) (α β : X × J) (h : (E.cell i none).dom α) (h' : (E.cell i none).dom β)
      (l : Γ) (hl : l ∈ C.Λ p) (e : D.J r (C.value α) l (C.value β)) :
      E.cell i none α β :=
    E.same _ _ h.1 h'.1 e (Finset.mem_filter.mpr ⟨e.disk,hl⟩)
  refine ⟨{
    aux := E.aux hs
    sep := E.apart hs
    d := C.h p+E.limit+C.h p
    bounded := fun _ _ h => E.aux_bound hs h
    R := fun i => E.cell i none
    cost := C.h p+E.limit+C.h p
    level := ?_
    pick := E.W.pick
    bm := E.W.bm_pick
    near := fun _ _ _ e h hu => (E.dom _ _).mpr (E.residual hs h (E.W.covers e) hu)
    old := ?_
    lift := ?_
  }⟩
  · intro i α β h
    obtain ⟨l,hl,he⟩ := E.horizontal i h
    exact ⟨E.bound _ _ h,l,hl,he.mono (by omega)⟩
  · rintro i α β h h' ⟨l,hl,e⟩
    exact same _ _ _ h h' l hl (e.mono (by unfold r; omega))
  · intro i x g y u e h h'
    obtain ⟨l,hl,he⟩ := C.across h.1.2.1 h'.1.2.1 e
    exact same _ _ _ h h' l hl (he.mono (by unfold r; omega))

end Parallel
end SolvableHyperfinite
end
end

/- Source module SolvableProof.States -/
section
set_option maxHeartbeats 1600000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise IsMulCommutative
universe u v
variable {Γ G J : Type u} {X : Type v} [Group Γ] [Group G] [Group J]
  [MulAction Γ X] [MeasurableSpace X] [MeasurableConstSMul Γ X]
  {D : Sys Γ X} {H : Sys.Home D} {V : X → Prop}
  {π : Γ →* J} {φ : Γ →* G} {ρ : G →* J} {m n : ℕ}

namespace Parallel
open Sys Charts
variable [Countable Γ] [MeasurableEq X] [Countable J]
  [MeasurableSpace J] [MeasurableSingletonClass J] [MeasurableEq J]
  {p q s t k b : ℕ} {i : Bool} {x y z : X} {a f g l : Γ} {u w : J}

variable {C : Config D π} {r : ℕ} {α β γ : X × J}

/-- Bounds for both permanent equivalences at the end of a date. -/
structure State (C : Config D π) (p : ℕ) where
  W : Bool → Part (product D J)
  b : ℕ
  size : ∀ i ⦃α β⦄, W i α β → D.U b α.1 β.1
  wide : ∀ i ⦃α β⦄, W i α β → α = β ∨ β.2 ∈ C.addr p
  slot : ∀ i ⦃α β⦄, W i α β → ∃ l ∈ C.Λ p, D.J b (C.value α) l (C.value β)

def State.zero (C : Config D π) : State C 0 where
  W _ := Part.diag _
  b := 0
  size := by rintro i α β rfl; exact U.refl _ _ _
  wide _ _ _ e := Or.inl e
  slot := by rintro i α β rfl; exact ⟨1,(C.Λ 0).one_mem,Sys.J.refl _ _ _⟩

variable (B : State C p) (T : Trial C (p+1) B.b s)

namespace State

theorem wider (h : B.W i α β) (ha : α.2 ∈ C.addr (p+1)) : β.2 ∈ C.addr (p+1) := by
  rcases B.wide i h with rfl|e
  · exact ha
  · exact C.up (Nat.le_succ _) e

/-- Safety requires the entire old class to lie in the residual domain. -/
def safe (i : Bool) (α : X × J) :=
  ∀ β, B.W i α β → β.2 ∈ C.addr (p+1) ∧ (T.R i).dom β

theorem bm_safe (i : Bool) : BM (B.safe T i) :=
  (product D J).forall_of (f := id) measurable_id (fun _ _ e => (B.W i).ambient e)
    (fun _ hf => (B.W i).br.pull measurable_id hf)
    (fun _ hf => (BM.test (measurable_snd.comp hf) (· ∈ C.addr (p+1))).conj
      ((T.R i).bm.pull hf))

def onAt (i : Bool) (α : X × J) := ∀ β, B.W i α β →
  β.2 ∈ C.addr (p+1) ∧ ∀ y, D.U (p+1) β.1 y → ∀ u ∈ C.addr (p+1), B.safe T i (y,u)

theorem bm_on (i : Bool) : BM (B.onAt T i) := by
  apply (product D J).forall_of (f := id) measurable_id
  · exact fun _ _ h => (B.W i).ambient h
  · exact fun _ hf => (B.W i).br.pull measurable_id hf
  intro f hf
  apply (BM.test (measurable_snd.comp hf) (· ∈ C.addr (p+1))).conj
  apply D.toAmbient.forall_of (measurable_fst.comp hf)
  · exact fun _ _ e => e.ambient
  · exact fun _ hg => (D.br_u _).pull (measurable_fst.comp hf) hg
  intro g hg
  exact BM.all (fun u => (BM.const _).imp ((B.bm_safe T i).pull (hg.prodMk measurable_const)))

theorem const_on (h : B.W i α β) (ha : B.onAt T i α) : B.onAt T i β :=
  fun _ e => ha _ ((B.W i).join h e)

theorem good_on (h : ∀ y, D.U (radius B.b (p+1)) x y → ¬T.aux.dom y)
    (hu : u ∈ C.addr (p+1)) : B.onAt T (T.pick x) (x,u) := by
  intro β hb
  refine ⟨B.wider hb hu,?_⟩
  intro y hy v hv γ hc
  have e := B.wider hc hv
  have hr : D.U (radius B.b (p+1)) x γ.1 :=
    ((B.size _ hb).join hy).join (B.size _ hc)
  exact ⟨e,T.near hr (h _ hr) e⟩

def block (i : Bool) : Cell (product D J) := (T.R i).cut (B.bm_safe T i)

theorem stable (i : Bool) : (B.block T i).Stable (B.W i) := by
  intro α β ha e
  have h : B.safe T i α := ha.1
  have h' : B.safe T i β := fun _ f => h _ ((B.W i).join e f)
  obtain ⟨l,hl,hh⟩ := B.slot _ e
  exact ⟨h,h',T.old i ha.2.2 (h _ e).2 ⟨l,C.grow (Nat.le_succ _) hl,hh⟩⟩

def step : State C (p+1) where
  W i := (B.block T i).absorb (B.W i) (B.stable T i)
  b := B.b+T.cost
  size := by
    rintro i α β (h|h)
    · exact (T.level i h.2.2).1.mono (Nat.le_add_left _ _)
    · exact (B.size i h.2).mono (Nat.le_add_right _ _)
  wide := by
    rintro i α β (h|h)
    · exact Or.inr (h.2.1 β ((B.W i).refl β)).1
    · exact (B.wide i h.2).imp_right (fun e => C.up (Nat.le_succ _) e)
  slot := by
    rintro i α β (h|h)
    · obtain ⟨l,hl,hh⟩ := (T.level i h.2.2).2
      exact ⟨l,hl,hh.mono (Nat.le_add_left _ _)⟩
    · obtain ⟨l,hl,hh⟩ := B.slot i h.2
      exact ⟨l,C.grow (Nat.le_succ _) hl,hh.mono (Nat.le_add_right _ _)⟩

theorem extends_old (i : Bool) : (B.W i).nest ((B.step T).W i) :=
  Cell.absorb_nest _ _ (B.stable T i)

theorem links (h : B.onAt T i (x,w)) (e : D.J (p+1) x g y)
    (hu : u ∈ C.addr (p+1)) (hv : u*π g ∈ C.addr (p+1)) :
    (B.step T).W i (x,u*π g) (y,u) := by
  have hs := (h _ ((B.W i).refl _)).2
  have ha := hs x (U.refl _ _ _) _ hv
  have hb := hs y e.u _ hu
  exact Or.inl ⟨ha,hb,T.lift i e (ha _ ((B.W i).refl _)).2 (hb _ ((B.W i).refl _)).2⟩

end State

end Parallel
end SolvableHyperfinite
end
end

/- Source module SolvableProof.Advance -/
section
set_option maxHeartbeats 1600000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise IsMulCommutative
universe u v
variable {Γ G J : Type u} {X : Type v} [Group Γ] [Group G] [Group J]
  [MulAction Γ X] [MeasurableSpace X] [MeasurableConstSMul Γ X]
  {D : Sys Γ X} {H : Sys.Home D} {V : X → Prop}
  {π : Γ →* J} {φ : Γ →* G} {ρ : G →* J} {m n : ℕ}

namespace Parallel
open Sys Charts
variable [Countable Γ] [MeasurableEq X] [Countable J]
  [MeasurableSpace J] [MeasurableSingletonClass J] [MeasurableEq J]
  {p q s t k b : ℕ} {i : Bool} {x y z : X} {a f g l : Γ} {u w : J}

variable {C : Config D π} {r : ℕ} {α β γ : X × J}

def bounded (D : Sys Γ X) (F : Batch D.toAmbient k) (b : ℕ) :=
  ∀ ⦃x y⦄, F.test x y → D.U b x y

/-- Enlarge at the requested scale before applying division. -/
theorem enlarge (F : Batch D.toAmbient k) (b r s : ℕ)
    (hb : bounded D F b) (hF : F.Apart (D.U (r+s+r))) :
    ∃ Y : Batch D.toAmbient k, bounded D Y (r+b+r) ∧ Y.Apart (D.U s) ∧
      ∀ ⦃x y⦄, D.U r x y → F.dom y → Y.dom x := by
  let R := (Home.trivial D).ball r
  have he (i) : ∀ ⦃x y z⦄, (F.atI i).dom x → (F.atI i).dom y →
      R x z → R z y → F.atI i x y := by
    intro x y z hx hy a c
    exact hF i hx hy ((a.1.join c.1).mono (by omega))
  refine ⟨F.expand R he,?_,?_,?_⟩
  · intro x y e
    obtain ⟨u,v,hx,h,hy⟩ := F.expand_le (h := he) e
    exact (hx.1.join (hb h)).join hy.1

  · intro i x y hx hy h
    obtain ⟨u,hu,hux⟩ := ((F.atI i).expand_dom (h := he i)).mp hx
    obtain ⟨v,hv,hvy⟩ := ((F.atI i).expand_dom (h := he i)).mp hy
    exact ⟨u,v,hu,hF i hux hvy ((hu.1.rev.join h).join hv.1),R.rev hv⟩
  · intro x y h hy
    exact (F.expand_dom (h := he)).mpr ⟨y,⟨h,h.ambient⟩,hy⟩

structure Signal (C : Config D π) where
  hit : Bool → X × J → Prop
  bm : ∀ i, BM (hit i)

def Signal.Full (E : Signal C) (p : ℕ) (i : Bool) (x : X) :=
  ∀ u ∈ C.addr p, E.hit i (x,u)

def count (C : Config D π) (p : ℕ) := 2 * Grid.size (C.Λ p)

structure Shift (B : State C p) (B' : State C (p+1)) (E : Signal C) : Prop where
  nest : ∀ i, (B.W i).nest (B'.W i)
  keep : ∀ i ⦃α β⦄, B.W i α β → E.hit i α → E.hit i β
  lift : ∀ i ⦃x g y u w⦄, E.hit i (x,w) → D.J (p+1) x g y →
    u ∈ C.addr (p+1) → u*π g ∈ C.addr (p+1) → B'.W i (x,u*π g) (y,u)

theorem advance [IsMulCommutative π.ker] (B : State C p) (s : ℕ) :
    ∃ (B' : State C (p+1)) (E : Signal C), Shift B B' E ∧
      ∃ (Y : Batch D.toAmbient (count C (p+1))) (b : ℕ),
        bounded D Y b ∧ Y.Apart (D.U s) ∧
        ∀ ⦃x y⦄, (∀ i, ¬E.Full (p+1) i x) → D.U (p+1) x y → Y.dom y := by
  let r := p+1+radius B.b (p+1)
  obtain ⟨T⟩ := trial C (p+1) B.b (r+s+r)
  let E : Signal C := ⟨B.onAt T,B.bm_on T⟩
  have h : Shift B (B.step T) E := ⟨B.extends_old T,
    fun _ _ _ e => B.const_on T e,fun _ _ _ _ _ _ => B.links T⟩
  obtain ⟨Y,hY,hA,hD⟩ := enlarge T.aux T.d r s T.bounded T.sep
  refine ⟨_,E,h,Y,_,hY,hA,?_⟩
  intro x y hx e
  by_contra hn
  apply hx (T.pick x)
  intro u hu
  apply B.good_on T _ hu
  exact fun z hz h => hn (hD (e.rev.join hz) h)

end Parallel
end SolvableHyperfinite
end
end

/- Source module SolvableProof.Days -/
section
set_option maxHeartbeats 1600000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise IsMulCommutative
universe u v
variable {Γ G J : Type u} {X : Type v} [Group Γ] [Group G] [Group J]
  [MulAction Γ X] [MeasurableSpace X] [MeasurableConstSMul Γ X]
  {D : Sys Γ X} {H : Sys.Home D} {V : X → Prop}
  {π : Γ →* J} {φ : Γ →* G} {ρ : G →* J} {m n : ℕ}

namespace Parallel
open Sys Charts
variable [Countable Γ] [MeasurableEq X] [Countable J]
  [MeasurableSpace J] [MeasurableSingletonClass J] [MeasurableEq J]
  {p q s t k b : ℕ} {i : Bool} {x y z : X} {a f g l : Γ} {u w : J}

variable {C : Config D π} {r : ℕ} {α β γ : X × J}

/-- Blocks between consecutive squares give arbitrarily long runs.
The family count of a whole block is fixed before choosing the radii. -/
def dates (n : ℕ) := Finset.Ioc (n^2) ((n+1)^2)

theorem date_in (n p : ℕ) : p ∈ dates n ↔ n^2 < p ∧ p ≤ (n+1)^2 := Finset.mem_Ioc

theorem date_gt (h : p ∈ dates n) : n < p :=
  lt_of_le_of_lt (Nat.le_self_pow (by decide) n) ((date_in n p).mp h).1

abbrev Pieces (C : Config D π) (n : ℕ) := Σ p : dates n, Fin (count C p.val)

def total (C : Config D π) (n : ℕ) := Fintype.card (Pieces C n)

def enumerate (C : Config D π) (n : ℕ) : Pieces C n ≃ Fin (total C n) :=
  Fintype.equivFin _

def indexCost (C : Config D π) (n a : ℕ) := (4*total C (n+1)+4)*(n+a)

def request (C : Config D π) (p a : ℕ) :=
  (Finset.range (p+1)).sup (fun n => indexCost C n a)

theorem request_le (h : n ≤ p) (e : m ≤ b) : indexCost C n m ≤ request C p b :=
  (Nat.mul_le_mul_left (4*total C (n+1)+4) (Nat.add_le_add_left e n)).trans
    (Finset.le_sup (f := fun n => indexCost C n b) (Finset.mem_range.mpr (Nat.lt_succ_of_le h)))

structure Day (C : Config D π) (p : ℕ) where
  B : State C p
  E : Signal C
  F : Batch D.toAmbient (count C p)
  m : ℕ
  d : ℕ

structure Next (B : Day C p) (A : Day C (p+1)) : Prop where
  shift : Shift B.B A.B A.E
  cost : B.m + request C p B.m + A.d ≤ A.m
  bound : bounded D A.F A.d
  sep : A.F.Apart (D.U (request C p B.m))
  cover : ∀ ⦃x y⦄, (∀ i, ¬A.E.Full (p+1) i x) → D.U (p+1) x y → A.F.dom y

theorem next_day [IsMulCommutative π.ker] (B : Day C p) : ∃ A, Next B A := by
  obtain ⟨B',E,h,Y,d,hd,hs,hc⟩ := advance B.B (request C p B.m)
  exact ⟨⟨B',E,Y,B.m + request C p B.m + d,d⟩,h,le_rfl,hd,hs,hc⟩

structure Run (C : Config D π) where
  day : ∀ p, Day C p
  step : ∀ p, Next (day p) (day (p+1))

theorem run [IsMulCommutative π.ker] (C : Config D π) : Nonempty (Run C) := by
  let z : Day C 0 := ⟨State.zero _,⟨fun _ _ => False,fun _ => BM.const _⟩,.empty _ _,0,0⟩
  let f : ∀ p, Day C p := Nat.rec z (fun _ B => (next_day B).choose)
  exact ⟨f,fun p => (next_day (f p)).choose_spec⟩

namespace Run

variable (R : Run C)

theorem mono : Monotone (fun p => (R.day p).m) := by
  apply monotone_nat_of_le_succ
  intro p
  have h := (R.step p).cost
  exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans h)

def pool (n : ℕ) : Batch D.toAmbient (total C n) :=
  ⟨fun j => let d := (enumerate C n).symm j
            (R.day d.1.val).F.atI d.2⟩

theorem pool_dom (h : p ∈ dates n) (hx : (R.day p).F.dom x) :
    (R.pool n).dom x := by
  obtain ⟨j,hj⟩ := hx
  let A (d : Pieces C n) := ((R.day d.1.val).F.atI d.2).dom x
  obtain ⟨i,hi⟩ := (enumerate C n).symm.surjective ⟨⟨p,h⟩,j⟩
  refine ⟨i,?_⟩
  change A ((enumerate C n).symm i)
  rw [hi]
  exact hj

theorem pool_sub (e : (R.pool n).test x y) :
    x = y ∨ ∃ p ∈ dates n, (R.day p).F.test x y := by
  rcases e with a|⟨i,e⟩
  · exact Or.inl a
  let d := (enumerate C n).symm i
  exact Or.inr ⟨d.1.val,d.1.property,Or.inr ⟨d.2,e⟩⟩

end Run

end Parallel
end SolvableHyperfinite
end
end

/- Source module SolvableProof.Runs -/
section
set_option maxHeartbeats 1450000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise IsMulCommutative
universe u v
variable {Γ G J : Type u} {X : Type v} [Group Γ] [Group G] [Group J]
  [MulAction Γ X] [MeasurableSpace X] [MeasurableConstSMul Γ X]
  {D : Sys Γ X} {H : Sys.Home D} {V : X → Prop}
  {π : Γ →* J} {φ : Γ →* G} {ρ : G →* J} {m n : ℕ}

namespace Parallel
open Sys Charts
variable [Countable Γ] [MeasurableEq X] [Countable J]
  [MeasurableSpace J] [MeasurableSingletonClass J] [MeasurableEq J]
  {p q s t k b : ℕ} {i : Bool} {x y z : X} {a f g l : Γ} {u w : J}

variable {C : Config D π} {r : ℕ} {α β γ : X × J}

namespace Run

variable (R : Run C)

def start (n : ℕ) := (R.day (n^2)).m

theorem charge (hp : p+1 ∈ dates n) :
    indexCost C n (R.start n) ≤ request C p (R.day p).m := by
  have h := date_gt hp
  have ht := (date_in _ _).mp hp
  exact request_le (by omega) (R.mono (show n^2 ≤ p by omega))

theorem enough (hp : p+1 ∈ dates n) :
    indexCost C n (R.start n) + (R.day (p+1)).d ≤ R.start (n+1) := by
  have h := (R.step p).cost
  have a := R.charge hp
  have b : (R.day (p+1)).m ≤ R.start (n+1) := R.mono ((date_in _ _).mp hp).2
  omega

theorem pool_bound (h : (R.pool n).test x y) :
    ∃ b, D.U b x y ∧ indexCost C n (R.start n) + b ≤ R.start (n+1) := by
  rcases R.pool_sub h with rfl|⟨p,hp,e⟩
  · have ht : n^2+1 ∈ dates n := (date_in _ _).mpr
      ⟨Nat.lt_succ_self _,Nat.succ_le_of_lt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide))⟩
    exact ⟨_,U.refl _ _ _,R.enough ht⟩
  · cases p with
    | zero => exact (Nat.not_lt_zero _ (date_gt hp)).elim
    | succ p => exact ⟨_,(R.step p).bound e,R.enough hp⟩

theorem control (n : ℕ) : (Home.trivial D).Controls (R.pool n).test := by
  apply ((Home.trivial D).controls_ball (R.start (n+1))).sub
  intro x y h
  obtain ⟨b,hb,hl⟩ := R.pool_bound h
  exact ⟨hb.mono (by omega),hb.ambient⟩

theorem combined (h : (Home.trivial D).cap R.pool n ≤ (Home.trivial D).ball (R.start n)) :
    ((Home.trivial D).ball n).sum ((Home.trivial D).cap R.pool n) ≤
      (Home.trivial D).ball (n + R.start n) :=
  Test.sum_le ((Home.trivial D).up (Nat.le_add_right _ _))
    (le_trans h ((Home.trivial D).up (Nat.le_add_left _ _)))

theorem cap_bound (n : ℕ) :
    (Home.trivial D).cap R.pool n ≤ (Home.trivial D).ball (R.start n) := by
  let H := Home.trivial D
  induction n with
  | zero =>
    intro x y h
    have he : x = y := h
    subst y
    exact (H.ball _).self _
  | succ n ih =>
    intro x y h
    rw [Home.cap] at h
    obtain ⟨v,w,hx,hv,hy⟩ := h
    have ha := (H.along (Test.path_map hx (R.combined ih))).1
    have hc := (H.along (Test.path_map hy (R.combined ih))).1
    obtain ⟨b,hb,hl⟩ := R.pool_bound hv
    have h' := (ha.join hb).join hc
    refine ⟨h'.mono (le_trans ?_ hl),h'.ambient⟩
    unfold indexCost
    rw [show 4*total C (n+1)+4 = 2*(2*total C (n+1)+2) by omega,mul_assoc]
    omega

theorem apart (n : ℕ) : (R.pool n).Apart ((Home.trivial D).target R.pool n).rel := by
  intro j x y hx hy e
  have h : D.U (indexCost C n (R.start n)) x y :=
    ((Home.trivial D).along (Test.path_map e (R.combined (R.cap_bound n)))).1
  suffices aux : ∀ p ∈ dates n, (R.day p).F.Apart (D.U (indexCost C n (R.start n))) by
    let d := (enumerate C n).symm j
    exact aux _ d.1.property d.2 hx hy h
  rintro (_|p) hp j x y hx hy h
  · exact (Nat.not_lt_zero _ (date_gt hp)).elim
  · exact (R.step p).sep j hx hy (h.mono (R.charge hp))

def Rich (x : X) := ∀ a : ℕ, ∃ n ≥ a, ∀ p ∈ dates n, ∃ i, (R.day p).E.Full p i x

theorem rare : D.Small (fun x => ¬ R.Rich x) := by
  apply (Home.trivial D).divide_control R.pool R.control R.apart
  intro x hx y e
  unfold Rich at hx
  push Not at hx
  obtain ⟨a,ha⟩ := hx
  obtain ⟨k,hk⟩ := e.cost
  refine ⟨a+k,?_⟩
  intro n hn
  obtain ⟨p,hp,h⟩ := ha n (by omega)
  have hl := date_gt hp
  cases p with
  | zero => omega
  | succ p => exact R.pool_dom hp ((R.step p).cover h (hk.mono (by omega)))

end Run

end Parallel
end SolvableHyperfinite
end
end

/- Source module SolvableProof.Grouping -/
section
set_option maxHeartbeats 1450000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise IsMulCommutative
universe u v
variable {Γ G J : Type u} {X : Type v} [Group Γ] [Group G] [Group J]
  [MulAction Γ X] [MeasurableSpace X] [MeasurableConstSMul Γ X]
  {D : Sys Γ X} {H : Sys.Home D} {V : X → Prop}
  {π : Γ →* J} {φ : Γ →* G} {ρ : G →* J} {m n : ℕ}

namespace Parallel
open Sys Charts
variable [Countable Γ] [MeasurableEq X] [Countable J]
  [MeasurableSpace J] [MeasurableSingletonClass J] [MeasurableEq J]
  {p q s t k b : ℕ} {i : Bool} {x y z : X} {a f g l : Γ} {u w : J}

variable {C : Config D π} {r : ℕ} {α β γ : X × J}

namespace Run

variable (R : Run C)

def W (i : Bool) (p : ℕ) := (R.day p).B.W i
def bit (i : Bool) (p : ℕ) := (R.day p).E.hit i

theorem nest (i : Bool) (h : p ≤ q) : (R.W i p).nest (R.W i q) := by
  induction q, h using Nat.le_induction with
  | base => exact Part.nest.refl _
  | succ q _ ih => exact fun _ _ he => (R.step q).shift.nest i (ih he)

theorem stable (h : R.W i p α β) (hle : p < q) : R.bit i q α ↔ R.bit i q β := by
  cases q with
  | zero => omega
  | succ q =>
    have he := R.nest i (Nat.le_of_lt_succ hle) h
    exact ⟨(R.step q).shift.keep i he,(R.step q).shift.keep i ((R.W i q).rev he)⟩

theorem lifted (hp : 0 < p) (e : D.J p x g y) (hu : u ∈ C.addr p) (hv : u * π g ∈ C.addr p)
    (h : (∃ w, R.bit i p (x,w)) ∨ (∃ w, R.bit i p (y,w))) :
    R.W i p (x,u*π g) (y,u) := by
  cases p with
  | zero => omega
  | succ p =>
    rcases h with ⟨w,h⟩|⟨w,h⟩
    · exact (R.step p).shift.lift i h e hu hv
    have ht := (R.step p).shift.lift i (u := u*π g) h e.rev hv (by simpa)
    apply (R.W i _).rev
    simpa only [W,map_inv,mul_inv_cancel_right] using ht

/-- The tests are supplied after constructing the permanent equivalences. -/
structure Entries (i : Bool) where
  val : ℕ → ℕ → X × J → Prop
  bm : ∀ p j, BM (val p j)
  same : ∀ p j ⦃α β⦄, R.W i p α β → val p j α → val p j β

def chunk (k s p : ℕ) := k*s < p ∧ p ≤ k*(s+1)

theorem chunk_gt (h : chunk k s p) : s < p := by
  have h₀ : 1 ≤ k := Nat.pos_of_ne_zero (by rintro rfl; simp [chunk] at h; omega)
  exact lt_of_le_of_lt (by simpa using Nat.mul_le_mul_right s h₀) h.1

theorem chunk_lt (h : chunk k s p) (h' : chunk k t q) (hst : s < t) : p < q :=
  lt_of_le_of_lt (h.2.trans (Nat.mul_le_mul_left k hst)) h'.1

def lit (i : Bool) (k s : ℕ) (α : X × J) :=
  ∃ p, chunk k s p ∧ R.bit i p α

theorem bm_lit (i k s) : BM (R.lit i k s) :=
  BM.ex (fun p => (BM.const _).conj ((R.day p).E.bm i))

def written (e : R.Entries i) (k s j : ℕ) (α : X × J) :=
  ∃ p, chunk k s p ∧ R.bit i p α ∧ e.val p j α

theorem bm_written (e : R.Entries i) (k s j) : BM (R.written e k s j) :=
  BM.ex (fun p => (BM.const _).conj (((R.day p).E.bm i).conj (e.bm p j)))

def log (e : R.Entries i) (k : ℕ) : Log J (X × J) where
  L := C.L
  bit α s
    | 0 => decide (R.lit i k s α)
    | j+1 => decide (R.written e k s j α)
  borel := by
    intro s j
    cases j with
    | zero => exact (R.bm_lit _ _ _).bool
    | succ j => exact (R.bm_written e _ _ _).bool
  default := by
    rintro α s h (_|j)
    · exact Bool.eq_false_iff.mpr h
    · apply decide_eq_false
      rintro ⟨p,hp,hb,_⟩
      exact h (decide_eq_true (show R.lit i k s α from ⟨p,hp,hb⟩))

theorem lit_iff (e : R.Entries i) : (R.log e k).onAt α s ↔ R.lit i k s α :=
  decide_eq_true_iff

theorem written_iff (e : R.Entries i) (j) :
    (R.log e k).bit α s (j+1) = true ↔ R.written e k s j α := decide_eq_true_iff

theorem permanent (e : R.Entries i) (h : R.W i p α β)
    (hp : p ≤ k*s) (j : ℕ) : (R.log e k).bit α s j = (R.log e k).bit β s j := by
  have move {x y : X × J} (hh : R.W i p x y) (j : ℕ) :
      (R.log e k).bit x s j = true → (R.log e k).bit y s j = true := by
    cases j with
    | zero =>
      intro hx
      obtain ⟨q,hq,hb⟩ := (R.lit_iff e).mp hx
      exact (R.lit_iff e).mpr ⟨q,hq,(R.stable hh (hp.trans_lt hq.1)).mp hb⟩
    | succ j =>
      rw [R.written_iff,R.written_iff]
      rintro ⟨q,hq,hb,he⟩
      have h' := hp.trans_lt hq.1
      exact ⟨q,hq,(R.stable hh h').mp hb,e.same _ _ (R.nest _ h'.le hh) he⟩
  exact Bool.eq_iff_iff.mpr ⟨move h j,move ((R.W i p).rev h) j⟩

end Run

end Parallel
end SolvableHyperfinite
end
end

/- Source module SolvableProof.Permanence -/
section
set_option maxHeartbeats 1600000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise IsMulCommutative
universe u v
variable {Γ G J : Type u} {X : Type v} [Group Γ] [Group G] [Group J]
  [MulAction Γ X] [MeasurableSpace X] [MeasurableConstSMul Γ X]
  {D : Sys Γ X} {H : Sys.Home D} {V : X → Prop}
  {π : Γ →* J} {φ : Γ →* G} {ρ : G →* J} {m n : ℕ}

namespace Parallel
open Sys Charts
variable [Countable Γ] [MeasurableEq X] [Countable J]
  [MeasurableSpace J] [MeasurableSingletonClass J] [MeasurableEq J]
  {p q s t k b : ℕ} {i : Bool} {x y z : X} {a f g l : Γ} {u w : J}

variable {C : Config D π} {r : ℕ} {α β γ : X × J}

/-- Left multiplication on addresses. The roots of the records are fixed. -/
scoped instance addressAction {X J : Type*} [Group J] : MulAction J (X × J) where
  smul g z := (z.1,g*z.2)
  one_smul z := Prod.ext rfl (one_mul _)
  mul_smul g h z := Prod.ext rfl (mul_assoc _ _ _)

scoped instance measurableAction {X J : Type*} [Group J] [MeasurableSpace X]
    [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J] :
    MeasurableConstSMul J (X × J) :=
  ⟨fun g => measurable_fst.prodMk (count_map measurable_snd (fun v : J => g*v))⟩

theorem at_root (x : X) (u : J) : u • (x,(1 : J)) = (x,u) := Prod.ext rfl (mul_one _)

theorem wide (h : m ≤ n) : m*n^2 ≤ width n := by
  calc
    m*n^2 ≤ (n+1)*(n+1)^2 := by gcongr <;> omega
    _ = (n+1)^3 := by ring
    _ ≤ width n := Nat.le_mul_of_pos_left _ (by decide : 0 < 10)

theorem reach_room {a b h : ℕ} (hb : b ≤ h) (ha : a ≤ h^2) : a+b ≤ width h := by
  have h1 : h ≤ h^2 := Nat.le_self_pow (by decide) _
  have h2 : h^2 ≤ (h+1)^3 := by
    apply le_trans (Nat.pow_le_pow_left (Nat.le_succ h) 2)
    apply Nat.pow_le_pow_right <;> omega
  unfold width
  omega

namespace Run

variable (R : Run C) (e : R.Entries i)

def active (i : Bool) (k h : ℕ) (x : X) := ∃ u, R.lit i k h (x,u)

theorem activity {h : ℕ} (he : (R.log e k).onAt α h) : R.active i k h α.1 :=
  ⟨α.2,(R.lit_iff e).mp he⟩

theorem align {h : ℕ} (hd : D.J h x g y) (ht : h < t)
    (ha : R.active i k h x ∨ R.active i k h y)
    (hu : u ∈ C.addr h) (hv : u*π g ∈ C.addr h) (j : ℕ) :
    (R.log e k).bit (x,u*π g) t j = (R.log e k).bit (y,u) t j := by
  have hx : ∃ p, chunk k h p ∧
      ((∃ w, R.bit i p (x,w)) ∨ (∃ w, R.bit i p (y,w))) := by
    rcases ha with ⟨w,p,hp,hw⟩|⟨w,p,hp,hw⟩
    · exact ⟨p,hp,Or.inl ⟨w,hw⟩⟩
    · exact ⟨p,hp,Or.inr ⟨w,hw⟩⟩
  obtain ⟨p,hp,hb⟩ := hx
  have hl := chunk_gt hp
  have hw := R.lifted (Nat.zero_lt_of_lt hl) (hd.mono hl.le)
    (C.up hl.le hu) (C.up hl.le hv) hb
  exact R.permanent e hw (hp.2.trans (Nat.mul_le_mul_left _ ht)) j

theorem scans {N h : ℕ} (hN : 1 ≤ N) (hd : D.J N x g y) (hl : C.L.len (π g) ≤ N)
    (hh : 2*N ≤ h) (ht : h < t) (ha : R.active i k h x ∨ R.active i k h y) :
    (R.log e k).Agree N (x,π g) (y,1) h t := by
  intro u hu j _
  change N * C.L.len u ≤ h^2 at hu
  have hw := (Nat.le_mul_of_pos_left _ hN).trans hu
  have hm := reach_room (a := C.L.len u) (b := C.L.len (π g)) (h := h) (by omega) hw
  rw [at_root]
  exact R.align e (hd.mono (by omega : N ≤ h)) ht ha
    ((C.mem _ _).mpr (by omega)) ((C.mem _ _).mpr ((C.L.len_mul _ _).trans hm)) _

theorem forward (k : ℕ) (hd : D.Goes x g y) :
    (R.log e k).Tail (y,1) (π g • (x,1)) := by
  rw [at_root]
  obtain ⟨b,hb⟩ := hd.cost
  let N := b+C.L.len (π g)+1
  have hn : 1 ≤ N := by unfold N; omega
  have hl : C.L.len (π g) ≤ N := by unfold N; omega
  have h := hb.mono (by unfold N; omega : b ≤ N)
  refine ⟨N,hn,?_,?_⟩
  · intro t hr s hs
    obtain ⟨u,hu⟩ := hr.active hn
    exact (R.scans e hn h hl hr.min hs (Or.inr (R.activity e hu))).symm
  · intro t hr s hs
    obtain ⟨u,hu⟩ := hr.active hn
    exact R.scans e hn h hl hr.min hs (Or.inl (R.activity e hu))

end Run

end Parallel
end SolvableHyperfinite
end
end

/- Source module SolvableProof.Live -/
section
set_option maxHeartbeats 1450000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise IsMulCommutative
universe u v
variable {Γ G J : Type u} {X : Type v} [Group Γ] [Group G] [Group J]
  [MulAction Γ X] [MeasurableSpace X] [MeasurableConstSMul Γ X]
  {D : Sys Γ X} {H : Sys.Home D} {V : X → Prop}
  {π : Γ →* J} {φ : Γ →* G} {ρ : G →* J} {m n : ℕ}

namespace Parallel
open Sys Charts
variable [Countable Γ] [MeasurableEq X] [Countable J]
  [MeasurableSpace J] [MeasurableSingletonClass J] [MeasurableEq J]
  {p q s t k b : ℕ} {i : Bool} {x y z : X} {a f g l : Γ} {u w : J}

variable {C : Config D π} {r : ℕ} {α β γ : X × J}

namespace Run

variable (R : Run C)

def Live (e : R.Entries i) (k : ℕ) (x : X) := (R.log e k).Recurs (x,1)

theorem live_bm (e : R.Entries i) (k : ℕ) : BM (R.Live e k) :=
  (R.log e k).bm_recurs.pull (measurable_id.prodMk measurable_const)

theorem live_inv (e : R.Entries i) (k : ℕ) : D.Inv (R.Live e k) := by
  rintro x y ⟨g,hg⟩ hx
  obtain ⟨b,hb⟩ := hg.cost
  intro m l a
  obtain ⟨d,hd,h⟩ := hx (m+1) (l+1) (a+b+m+C.L.len (π g))
  refine ⟨d+1,by omega,?_⟩
  intro t ht ht' v hv
  change C.L.len v ≤ m*t^2 at hv
  have hfull := h t (by omega) (by omega)
  have hprev := h (t-1) (by omega) (by omega)
  have hl : C.L.len (π g) ≤ t^2 :=
    le_trans (by omega : C.L.len (π g) ≤ t) (Nat.le_self_pow (by decide) t)
  have hvg : C.L.len (v*π g) ≤ (m+1)*t^2 := by
    rw [add_mul,one_mul]
    exact (C.L.len_mul _ _).trans (Nat.add_le_add hv hl)
  have ha := (hfull (v*π g) hvg)
  have hh : (m+1)*t^2 ≤ width (t-1) := by
    unfold width
    rw [Nat.sub_add_cancel (show 1 ≤ t by omega)]
    exact (Nat.mul_le_mul_right _ (by omega : m+1 ≤ t)).trans
      (by rw [show t*t^2 = t^3 by ring]; exact Nat.le_mul_of_pos_left _ (by decide))
  have he := R.align e (hb.mono (by omega : b ≤ t-1)) (by omega : t-1 < t)
    (Or.inl (R.activity e hprev.center))
    ((C.mem v _).mpr ((by rw [add_mul,one_mul]; omega : C.L.len v ≤ (m+1)*t^2).trans hh))
    ((C.mem _ _).mpr (hvg.trans hh)) 0
  rw [at_root] at ha ⊢
  exact he.symm.trans ha

def fullGroup (i : Bool) (k s : ℕ) (x : X) :=
  ∃ p, chunk k s p ∧ (R.day p).E.Full p i x

theorem live_of_groups (e : R.Entries i)
    (h : ∀ l a : ℕ, ∃ b ≥ a, ∀ s, b < s → s ≤ b+l → R.fullGroup i k s x) :
    R.Live e k x := by
  intro m l a
  obtain ⟨b,hb,h⟩ := h l (a+m)
  refine ⟨b,by omega,?_⟩
  intro s hs ht u hu
  obtain ⟨p,hp,hf⟩ := h s hs ht
  change C.L.len u ≤ m*s^2 at hu
  rw [at_root]
  apply (R.lit_iff e).mpr
  exact ⟨p,hp,hf u (C.up (chunk_gt hp).le ((C.mem _ _).mpr (hu.trans (wide (by omega)))))⟩

theorem contains_chunk (k l a n : ℕ) (hk : 0 < k)
    (hn : k*a + k*(l+2) ≤ n) :
    ∃ b ≥ a, ∀ s, b < s → s ≤ b+l → ∀ p, chunk k s p → p ∈ dates n := by
  let b := n^2/k+1
  have h₁ : k*b ≤ n^2 + k := by
    unfold b
    rw [mul_add,mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  have h₂ : n^2 < k*b := by
    unfold b
    rw [mul_add,mul_one]
    have h := Nat.mod_add_div (n^2) k
    have ht := Nat.mod_lt (n^2) hk
    omega
  have hn' : n ≤ n^2 := Nat.le_self_pow (by decide) _
  refine ⟨b,?_,?_⟩
  · exact Nat.le_of_mul_le_mul_left (by omega : k*a ≤ k*b) hk
  intro s hs ht p hp
  rw [date_in]
  refine ⟨lt_trans h₂ ((Nat.mul_le_mul_left k hs.le).trans_lt hp.1),?_⟩
  have he : k*(s+1) ≤ k*(b+l+1) := Nat.mul_le_mul_left _ (by omega)
  have h₃ := hp.2.trans he
  rw [mul_add,mul_one,mul_add] at h₃
  rw [mul_add,mul_two] at hn
  rw [show (n+1)^2 = n^2 + n + n + 1 by ring]
  omega

theorem live_cover (e : ∀ i, R.Entries i) (hx : R.Rich x) :
    ∃ i k, R.Live (e i) k x := by
  by_cases h : ∀ l : ℕ, ∃ a, ∀ p, a < p → p ≤ a+l → (R.day p).E.Full p false x
  · refine ⟨false,1,R.live_of_groups _ ?_⟩
    intro l a
    obtain ⟨b,hb⟩ := h (a+l+1)
    refine ⟨b+a,by omega,?_⟩
    intro s hs ht
    exact ⟨s+1,by simp [chunk],hb _ (by omega) (by omega)⟩
  · push Not at h
    obtain ⟨k,hk⟩ := h
    have hk' : 0 < k := by obtain ⟨_,h₁,h₂,_⟩ := hk 0; omega
    refine ⟨true,k,R.live_of_groups _ ?_⟩
    intro l a
    obtain ⟨n,hn,h⟩ := hx (k*a+k*(l+2))
    obtain ⟨b,hb,hw⟩ := contains_chunk k l a n hk' hn
    refine ⟨b,hb,?_⟩
    intro s hs ht
    obtain ⟨p,hp,hp',hf⟩ := hk (k*s)
    have hc : chunk k s p := ⟨hp,by rwa [mul_add,mul_one]⟩
    obtain ⟨i,hi⟩ := h p (hw s hs ht p hc)
    cases i with
    | false => exact (hf hi).elim
    | true => exact ⟨p,hc,hi⟩

end Run

end Parallel
end SolvableHyperfinite
end
end

/- Source module SolvableProof.Abelian -/
section
set_option maxHeartbeats 1600000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise IsMulCommutative
universe u v
variable {Γ G J : Type u} {X : Type v} [Group Γ] [Group G] [Group J]
  [MulAction Γ X] [MeasurableSpace X] [MeasurableConstSMul Γ X]
  {D : Sys Γ X} {H : Sys.Home D} {V : X → Prop}
  {π : Γ →* J} {φ : Γ →* G} {ρ : G →* J} {m n : ℕ}

namespace Parallel
open Sys Charts
variable [Countable Γ] [MeasurableEq X] [Countable J]
  [MeasurableSpace J] [MeasurableSingletonClass J] [MeasurableEq J]
  {p q s t k b : ℕ} {i : Bool} {x y z : X} {a f g l : Γ} {u w : J}

variable {C : Config D π} {r : ℕ} {α β γ : X × J}

def pull (D : Sys Γ X) (P : Part (product D J)) : Part D.toAmbient where
  rel x y := P (x,1) (y,1)
  br := P.br.pull (measurable_fst.prodMk measurable_const) (measurable_snd.prodMk measurable_const)
  ambient _ _ h := P.ambient h
  equiv := ⟨fun _ => P.refl _,fun h => P.rev h,fun h k => P.join h k⟩

namespace Run

variable (R : Run C)

def Frequent (i : Bool) (x : X) := ∀ a : ℕ, ∃ p ≥ a, R.bit i p (x,1)

theorem freq (h : R.Rich x) : ∃ i, R.Frequent i x := by
  apply Home.finite_frequent (P := fun i p => R.bit i p (x,1))
  intro m
  obtain ⟨n,hn,he⟩ := h m
  have hp : n^2+1 ∈ dates n := (date_in _ _).mpr
    ⟨Nat.lt_succ_self _,Nat.succ_le_of_lt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide))⟩
  obtain ⟨i,hi⟩ := he _ hp
  exact ⟨_,hn.trans (date_gt hp).le,i,hi _ (C.root _)⟩

theorem freq_small (hπ : ∀ g, π g = 1) (i : Bool) : D.Small (R.Frequent i) := by
  apply small_uniform (fun p => pull D (R.W i p))
  · exact fun _ _ h _ _ e => R.nest i h e
  · exact fun p => ⟨_,fun _ _ h => (R.day p).B.size i h⟩
  rintro x hx y ⟨g,hg⟩
  obtain ⟨n,hn⟩ := hg.cost
  obtain ⟨p,hp,h⟩ := hx (n+1)
  have he := R.lifted (i := i) (u := 1) (by omega : 0 < p) (hn.mono (by omega))
    (C.root p) (by rw [hπ,one_mul]; exact C.root p) (Or.inl ⟨1,h⟩)
  rw [hπ,one_mul] at he
  exact ⟨p,he⟩

include R in
theorem collapse (hπ : ∀ g, π g = 1) : D.Regular := by
  apply R.rare.cover (Small.count (R.freq_small hπ))
  exact fun x => or_iff_not_imp_left.mpr (fun h => R.freq (not_not.mp h))

end Run

theorem base (D : Sys Γ X) (hΓ : derivedSeries Γ 1 = ⊥) : D.Regular := by
  letI : Countable (Level Γ 0) := (onto Γ _).countable
  letI : MeasurableSpace (Level Γ 0) := ⊤
  letI : MeasurableSingletonClass (Level Γ 0) := ⟨fun _ => trivial⟩
  letI : IsMulCommutative (proj Γ 0).ker := by rw [proj_ker]; exact last_comm hΓ
  obtain ⟨C⟩ := configure D (onto Γ 0)
  obtain ⟨R⟩ := run C
  apply R.collapse
  intro g
  apply MonoidHom.mem_ker.mp
  rw [proj_ker,derivedSeries_zero]
  trivial

end Parallel
end SolvableHyperfinite
end
end

/- Source module SolvableProof.Quotient -/
section
set_option maxHeartbeats 1450000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise IsMulCommutative
universe u v
variable {Γ G J : Type u} {X : Type v} [Group Γ] [Group G] [Group J]
  [MulAction Γ X] [MeasurableSpace X] [MeasurableConstSMul Γ X]
  {D : Sys Γ X} {H : Sys.Home D} {V : X → Prop}
  {π : Γ →* J} {φ : Γ →* G} {ρ : G →* J} {m n : ℕ}

namespace Parallel
open Sys Charts
variable [Countable Γ] [MeasurableEq X] [Countable J]
  [MeasurableSpace J] [MeasurableSingletonClass J] [MeasurableEq J]
  {p q s t k b : ℕ} {i : Bool} {x y z : X} {a f g l : Γ} {u w : J}

variable {C : Config D π} {r : ℕ} {α β γ : X × J}

namespace Run

variable (R : Run C)

variable (e : R.Entries i) (k : ℕ)

/-- Put a constant full log off the invariant part under consideration.
This lets all quotient systems use exactly the same ambient space. -/
def filled : Log J (X × J) where
  L := C.L
  bit z t j := if R.Live e k z.1 then (R.log e k).bit z t j else true
  borel t j := Measurable.ite ((R.live_bm e k).pull measurable_fst)
    ((R.log e k).borel t j) measurable_const
  default := by
    intro z t h j
    by_cases a : R.Live e k z.1
    · rw [if_pos a] at h ⊢
      exact (R.log e k).default _ _ h _
    · simp [a] at h

theorem same_at (h : R.Live e k α.1) (s j : ℕ) :
    (R.filled e k).bit α s j = (R.log e k).bit α s j := if_pos h

theorem filled_on (h : R.Live e k α.1) (t : ℕ) :
    (R.filled e k).onAt α t ↔ (R.log e k).onAt α t := by
  rw [Log.onAt,R.same_at e k h]
  rfl

theorem filled_recurs (α : X × J) : (R.filled e k).Recurs α := by
  obtain ⟨x,u⟩ := α
  by_cases hx : R.Live e k x
  · have h : (R.log e k).Recurs (x,u) := by
      rw [←at_root x u]
      exact Log.Recurs.shift hx _
    intro m l a
    obtain ⟨b,hb,he⟩ := h m l a
    exact ⟨b,hb,fun t ht hl v hv =>
      (R.filled_on e k (α := v • (x,u)) hx t).mpr (he t ht hl v hv)⟩
  · intro m l a
    refine ⟨a,le_rfl,?_⟩
    intro t ht hl v hv
    change (if R.Live e k x then _ else true) = true
    rw [if_neg hx]

theorem reach_raw (h : R.Live e k α.1) (hr : (R.filled e k).Reach n α p) :
    (R.log e k).Reach n α p := by
  induction hr with
  | start ho =>
    refine .start ⟨ho.1,?_⟩
    intro s hs hl v hv
    exact (R.filled_on e k (α := v • α) h s).mp (ho.2 _ hs hl _ hv)
  | @renew u t _ ht hf ih =>
    obtain ⟨v,hv,he⟩ := hf
    exact .renew ih ht ⟨v,hv,(R.filled_on e k (α := v • α) h _).mp he⟩

theorem pass_fill (he : R.Live e k α.1 ↔ R.Live e k β.1)
    (hp : (R.log e k).Pass n α β) : (R.filled e k).Pass n α β := by
  intro h hr t ht v hv j hj
  by_cases ha : R.Live e k α.1
  · rw [R.same_at e k (α := v • α) ha,R.same_at e k (α := v • β) (he.mp ha)]
    exact hp h (R.reach_raw e k ha hr) t ht v hv j hj
  · have hb := mt he.mpr ha
    change (if R.Live e k α.1 then _ else true) = (if R.Live e k β.1 then _ else true)
    rw [if_neg ha,if_neg hb]

def quotient : Sys J (X × J) where
  toLog := R.filled e k
  toAmbient := product D J
  orbit _ _ := D.refl
  live := R.filled_recurs e k

theorem quotient_pair (h : D.E x y) : (R.quotient e k).E (x,1) (y,1) := by
  obtain ⟨g,hg⟩ := h
  obtain ⟨b,hb,hb'⟩ := R.forward e k hg
  have hv := (R.live_inv e k).iff hg.e
  exact ⟨π g,hg.ambient,b,hb,R.pass_fill e k hv.symm hb'.1,R.pass_fill e k hv hb'.2⟩

end Run

end Parallel
end SolvableHyperfinite
end
end

/- Source module SolvableProof.Targets -/
section
set_option maxHeartbeats 1600000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise IsMulCommutative
universe u v
variable {Γ G J : Type u} {X : Type v} [Group Γ] [Group G] [Group J]
  [MulAction Γ X] [MeasurableSpace X] [MeasurableConstSMul Γ X]
  {D : Sys Γ X} {H : Sys.Home D} {V : X → Prop}
  {π : Γ →* J} {φ : Γ →* G} {ρ : G →* J} {m n : ℕ}

namespace Parallel
open Sys Charts
variable [Countable Γ] [MeasurableEq X] [Countable J]
  [MeasurableSpace J] [MeasurableSingletonClass J] [MeasurableEq J]
  {p q s t k b : ℕ} {i : Bool} {x y z : X} {a f g l : Γ} {u w : J}

variable {C : Config D π} {r : ℕ} {α β γ : X × J}

/-- A return test asks whether a prescribed set meets the return subgroup.
Its set must be invariant under conjugation by horizontal translations. -/
structure Target (π : Γ →* J) where
  set : Set Γ
  conj : ∀ ⦃g l⦄, g ∈ π.ker → l ∈ set → g*l*g⁻¹ ∈ set

namespace Target

variable (T : Target π)

def quick (D : Sys Γ X) (p : ℕ) (x : X) :=
  (∃ l ∈ T.set, l ∈ D.K x) → ∃ l ∈ T.set, D.J p x l x

theorem bm (p : ℕ) : BM (T.quick D p) :=
  (BM.ex (r := fun x g => g ∈ T.set ∧ g ∈ D.K x)
    (fun g => (BM.const _).conj ((D.br_goes g).pull measurable_id measurable_id))).imp
    (BM.ex (fun g => (BM.const _).conj ((D.br_j _ g).pull measurable_id measurable_id)))

theorem eventually (D : Sys Γ X) (x : X) : ∃ b, ∀ p ≥ b, T.quick D p x := by
  by_cases h : ∃ l ∈ T.set, l ∈ D.K x
  · obtain ⟨l,hl,he⟩ := h
    obtain ⟨b,hb⟩ := (show D.Goes x l x from he).cost
    exact ⟨b,fun _ hp _ => ⟨l,hl,hb.mono hp⟩⟩
  · exact ⟨0,fun _ _ e => (h e).elim⟩

theorem push (h : T.quick D p x) (e : D.J b x g y) (hg : g ∈ π.ker) :
    T.quick D (b+p+b) y := by
  rintro ⟨l,hl,he⟩
  have h' : D.Goes y l y := he
  have hl' := T.conj (π.ker.inv_mem hg) hl
  rw [inv_inv] at hl'
  have hm : D.Goes x (g⁻¹*l*g) x := by
    simpa only [mul_assoc] using (e.goes.join h').join e.goes.rev
  obtain ⟨f,hf,hj⟩ := h ⟨_,hl',hm⟩
  exact ⟨_,T.conj hg hf,by simpa only [mul_assoc] using (e.rev.join hj).join e⟩

theorem longer (h : T.quick D p x) (he : p ≤ q) : T.quick D q x := by
  intro a
  obtain ⟨l,hl,hj⟩ := h a
  exact ⟨l,hl,hj.mono he⟩

def point [IsMulCommutative π.ker] (g : π.ker) : Target π where
  set := {g.val}
  conj := by
    intro a l ha hl
    have h : l = g.val := hl
    have hc : a*g.val = g.val*a := congrArg Subtype.val (mul_comm (⟨a,ha⟩ : π.ker) g)
    change a*l*a⁻¹ = _
    rw [h,hc,mul_inv_cancel_right]

def fiber (φ : Γ →* G) (h : π.ker ≤ φ.ker) (u : G) : Target π where
  set := {g | φ g = u}
  conj := by
    intro a l ha hl
    have e : φ a = 1 := h ha
    change φ (a*l*a⁻¹) = u
    simp [e,show φ l = u from hl]

end Target

namespace Run

variable (R : Run C) (T : ℕ → Target π)

def tests (i : Bool) : R.Entries i where
  val p j α := ∃ x, R.W i p (x,1) α ∧ (T j).quick D p x
  bm := by
    intro p j
    apply D.toAmbient.exists_of (f := Prod.fst) measurable_fst
    · exact fun _ _ e => D.toAmbient.rev ((R.W i p).ambient e.1)
    · exact fun _ hf => ((R.W i p).br.pull (hf.prodMk measurable_const)
        measurable_id).conj ((T j).bm _ |>.pull hf)
  same := by
    rintro p j α β he ⟨x,hx,h⟩
    exact ⟨x,(R.W _ _).join hx he,h⟩

def cost (p : ℕ) := (R.day p).B.b + p + (R.day p).B.b

theorem necessary {j : ℕ} (h : (R.tests T i).val p j (y,1)) :
    (T j).quick D (R.cost p) y := by
  obtain ⟨x,hx,h⟩ := h
  obtain ⟨g,hg,he⟩ := (R.day p).B.slot i hx
  rw [C.at_one,C.at_one] at he
  exact (T j).push h he (band_le hg)

theorem sufficient (i : Bool) (j : ℕ) (x : X) (v : J) :
    ∃ a, ∀ p ≥ a, R.bit i p (x,v) → (R.tests T i).val p j (x,v) := by
  obtain ⟨b,hb⟩ := (T j).eventually D (C.σ v • x)
  let d := D.L.len (C.σ v)+1
  refine ⟨b+d+C.L.len v,?_⟩
  intro p hp h
  have hv : v ∈ C.addr p := (C.mem _ _).mpr
    (le_trans (by omega : C.L.len v ≤ p)
      (le_trans (Nat.le_self_pow (by decide : 2 ≠ 0) p) (reach_room (b := 0)
        (Nat.zero_le _) (by omega : p^2 ≤ p^2))))
  have h' := R.lifted (i := i) (u := 1) (by unfold d at *; omega : 0 < p)
    ((act D (C.σ v) x).mono (by unfold d at *; omega : D.L.len (C.σ v)+1 ≤ p))
    (C.root p) (by rwa [C.lift,one_mul]) (Or.inl ⟨v,h⟩)
  rw [C.lift,one_mul] at h'
  exact ⟨_,(R.W i p).rev h',hb p (by omega)⟩

end Run

end Parallel
end SolvableHyperfinite
end
end

/- Source module SolvableProof.Forced -/
section
set_option maxHeartbeats 1500000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise IsMulCommutative
universe u v
variable {Γ G J : Type u} {X : Type v} [Group Γ] [Group G] [Group J]
  [MulAction Γ X] [MeasurableSpace X] [MeasurableConstSMul Γ X]
  {D : Sys Γ X} {H : Sys.Home D} {V : X → Prop}
  {π : Γ →* J} {φ : Γ →* G} {ρ : G →* J} {m n : ℕ}

namespace Parallel
open Sys Charts
variable [Countable Γ] [MeasurableEq X] [Countable J]
  [MeasurableSpace J] [MeasurableSingletonClass J] [MeasurableEq J]
  {p q s t k b : ℕ} {i : Bool} {x y z : X} {a f g l : Γ} {u w : J}

variable {C : Config D π} {r : ℕ} {α β γ : X × J}

namespace Run

variable (R : Run C)

variable (T : ℕ → Target π) (i : Bool) (k : ℕ)

abbrev data := R.quotient (R.tests T i) k

def Good (x : X) := R.Live (R.tests T i) k x

theorem late_true (x : X) (v : J) (j : ℕ) :
    ∃ a, ∀ s ≥ a, (R.data T i k).onAt (x,v) s →
      (R.data T i k).bit (x,v) s (j+1) = true := by
  obtain ⟨b,hb⟩ := R.sufficient T i j x v
  refine ⟨b,?_⟩
  intro s hs h
  change (R.filled (R.tests T i) k).bit (x,v) _ _ = true
  by_cases hx : R.Live (R.tests T i) k x
  · rw [R.same_at _ _ (α := (x,v)) hx]
    have hh := (R.filled_on _ _ (α := (x,v)) hx s).mp h
    obtain ⟨p,hp,he⟩ := (R.lit_iff _).mp hh
    apply (R.written_iff _ _).mpr
    exact ⟨p,hp,he,hb p (hs.trans (chunk_gt hp).le) he⟩
  · simp [filled,hx]

theorem forced (x : X) (m N j : ℕ) :
    ∃ s, j+1 ≤ s ∧ ∀ v ∈ disk C.L m,
      (R.data T i k).Opening N (v • (x,1)) s ∧
      (R.data T i k).bit (v • (x,1)) (s+1) (j+1) = true := by
  let Q := R.data T i k
  let U := disk C.L m
  choose f hf using fun v : U => R.late_true T i k x v.val j
  let a := Finset.univ.sup f
  obtain ⟨b,hb,h⟩ := (Q.live (x,1)).full_late (N+m) (N+1) (a+2*N+j+1)
  let s := b+N
  have he : Q.Block (x,1) s N (N+m) := by
    intro t ht hl
    exact h t (by unfold s at *; omega) (by unfold s at *; omega)
  refine ⟨s,by unfold s; omega,?_⟩
  intro v hv
  have hw : Q.L.len v ≤ m := (mem_disk C.L m _).mp hv
  have h' : N+Q.L.len v ≤ N+m := Nat.add_le_add_left hw _
  refine ⟨⟨by unfold s; omega,he.translate h'⟩,?_⟩
  have hh : Q.onAt (v • (x,1)) (s+1) :=
    h (s+1) (by unfold s; omega) (by unfold s; omega) v (hw.trans (Nat.le_add_left _ _))
  rw [at_root] at hh ⊢
  have hg : f ⟨v,hv⟩ ≤ a := Finset.le_sup (Finset.mem_univ _)
  exact hf ⟨v,hv⟩ _ (by unfold s; omega) hh

theorem uniform (x : X) (m j : ℕ) :
    ∃ b, ∀ y, (R.data T i k).U m (x,1) (y,1) →
      R.Good T i k y → (T j).quick D b y := by
  let Q := R.data T i k
  obtain ⟨s,hs,h⟩ := R.forced T i k x m (12^m) j
  refine ⟨(Finset.range (k*(s+1+1)+1)).sup R.cost,?_⟩
  rintro y ⟨v,hv⟩ hy
  obtain ⟨hop,ht⟩ := h v hv.disk
  have he : Q.Agree (12^m) (v • (x,1)) (y,1) s (s+1) :=
    hv.front.pass.2 s (.start hop) _ (Nat.lt_succ_self _)
  have h' := he 1 (by rw [Q.L.len_one,mul_zero]; exact Nat.zero_le _) _ hs
  rw [one_smul,one_smul] at h'
  have hu : (R.filled (R.tests T i) k).bit (y,1) (s+1) (j+1) = true := h'.symm.trans ht
  rw [R.same_at _ _ (α := (y,1)) hy] at hu
  obtain ⟨p,hp,_,hp'⟩ := (R.written_iff _ _).mp hu
  exact (T j).longer (R.necessary T hp') (Finset.le_sup (f := R.cost)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hp.2)))

end Run

end Parallel
end SolvableHyperfinite
end
end

/- Source module SolvableProof.Catalog -/
section
set_option maxHeartbeats 1600000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise IsMulCommutative
universe u v
variable {Γ G J : Type u} {X : Type v} [Group Γ] [Group G] [Group J]
  [MulAction Γ X] [MeasurableSpace X] [MeasurableConstSMul Γ X]
  {D : Sys Γ X} {H : Sys.Home D} {V : X → Prop}
  {π : Γ →* J} {φ : Γ →* G} {ρ : G →* J} {m n : ℕ}

namespace Parallel
open Sys Charts
variable [Countable Γ] [MeasurableEq X] [Countable J]
  [MeasurableSpace J] [MeasurableSingletonClass J] [MeasurableEq J]
  {p q s t k b : ℕ} {i : Bool} {x y z : X} {a f g l : Γ} {u w : J}

variable {C : Config D π} {r : ℕ} {α β γ : X × J}

/-- All the tests used in one step down the derived series. -/
structure Catalog (Γ : Type u) [Group Γ] (n : ℕ) where
  list : ℕ → Target (proj Γ n)
  point : ∀ a ∈ (proj Γ n).ker, ∃ j, (list j).set = {a}
  fiber : ∀ m, m ≤ n → ∀ u : Level Γ m,
    ∃ j, (list j).set = {g | proj Γ m g = u}

theorem catalog [IsMulCommutative (proj Γ n).ker] : Nonempty (Catalog Γ n) := by
  let A := (proj Γ n).ker
  let I := A ⊕ (Fin (n+1) × Γ)
  have hker (m : Fin (n+1)) : (proj Γ n).ker ≤ (proj Γ m.val).ker := by
    rw [proj_ker,proj_ker]
    exact derivedSeries_antitone Γ (Nat.le_of_lt_succ m.isLt)
  let f : I → Target (proj Γ n)
    | .inl a => Target.point a
    | .inr (m,g) => Target.fiber _ (hker m) (proj Γ m.val g)
  obtain ⟨e,he⟩ := exists_surjective_nat I
  refine ⟨f ∘ e,?_,?_⟩
  · intro a ha
    obtain ⟨j,hj⟩ := he (.inl ⟨a,ha⟩)
    exact ⟨j,by rw [Function.comp_apply,hj]; rfl⟩
  · intro m hm u
    obtain ⟨g,rfl⟩ := onto Γ m u
    obtain ⟨j,hj⟩ := he (.inr (⟨m,Nat.lt_succ_of_le hm⟩,g))
    exact ⟨j,by rw [Function.comp_apply,hj]; rfl⟩

namespace Catalog

variable (Z : Catalog Γ n)

def Passed (H : Home D) (V : X → Prop) :=
  ∀ (j m : ℕ) (x : X), ∃ p, ∀ y, H.row m x y → V y → (Z.list j).quick D p y

variable {Z}

theorem Passed.lift (h : Z.Passed H V) (hm : m ≤ n) (u : Level Γ m) (b : ℕ) (x : X) :
    ∃ p, ∀ y, H.row b x y → V y → u ∈ (D.K y).map (proj Γ m) →
      ∃ l, proj Γ m l = u ∧ D.J p y l y := by
  obtain ⟨j,hj⟩ := Z.fiber m hm u
  obtain ⟨p,hp⟩ := h j b x
  refine ⟨p,?_⟩
  rintro y he hy ⟨g,hg,rfl⟩
  obtain ⟨l,hl,hl'⟩ := hp y he hy ⟨g,by rw [hj]; rfl,hg⟩
  rw [hj] at hl
  exact ⟨_,hl,hl'⟩

theorem Passed.lists (h : Z.Passed H V) (hm : m ≤ n) :
    H.Lists V (proj Γ m) := by
  intro u p x
  obtain ⟨b,hb⟩ := h.lift hm u p x
  refine ⟨disk D.L b,?_⟩
  intro y e hy hu
  obtain ⟨l,hl,hj⟩ := hb y e hy hu
  exact ⟨l,hj.disk,hj.goes,hl⟩

theorem Passed.low (h : Z.Passed H V) (ha : a ∈ (proj Γ n).ker) (m : ℕ) (x : X) :
    ∃ b, ∀ y, H.row m x y → V y → a ∈ D.K y → D.J b y a y := by
  obtain ⟨j,hj⟩ := Z.point a ha
  obtain ⟨b,hb⟩ := h j m x
  refine ⟨b,?_⟩
  intro y he hy hk
  obtain ⟨l,hl,hl'⟩ := hb y he hy ⟨a,by rw [hj]; exact Set.mem_singleton _,hk⟩
  rw [hj] at hl
  obtain rfl := Set.mem_singleton_iff.mp hl
  exact hl'

theorem Passed.heights (h : Z.Passed H V) : H.Heights V := by
  intro g m x
  let ρ := proj Γ n
  obtain ⟨p,hp⟩ := h.lift (m := n) le_rfl (ρ g) m x
  let F := (disk D.L p).filter (fun a => ρ a = ρ g)
  have hk (l : F) : g*l.val⁻¹ ∈ ρ.ker := by
    have he : ρ l.val = ρ g := (Finset.mem_filter.mp l.property).2
    simp [MonoidHom.mem_ker,he]
  have hw := Home.finite_bound
    (p := fun l : F => fun q => ∀ y, H.row m x y → V y →
      g*l.val⁻¹ ∈ D.K y → D.J q y (g*l.val⁻¹) y)
    (fun l => h.low (hk l) m x)
    (fun _ _ _ hh le y e hy hu => (hh y e hy hu).mono le)
  obtain ⟨b,hb⟩ := hw
  refine ⟨12^(p+b),?_⟩
  intro y e hy hg
  obtain ⟨l,hl,hl'⟩ := hp y e hy ⟨g,hg,rfl⟩
  have ha := hb ⟨l,Finset.mem_filter.mpr ⟨hl'.disk,hl⟩⟩ y e hy
    ((D.K y).mul_mem hg ((D.K y).inv_mem hl'.goes))
  change D.J b y (g*l⁻¹) y at ha
  simpa only [inv_mul_cancel_right] using (hl'.join ha).front

end Catalog

end Parallel
end SolvableHyperfinite
end
end

/- Source module SolvableProof.Induction -/
section
set_option maxHeartbeats 1500000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise IsMulCommutative
universe u v
variable {Γ G J : Type u} {X : Type v} [Group Γ] [Group G] [Group J]
  [MulAction Γ X] [MeasurableSpace X] [MeasurableConstSMul Γ X]
  {D : Sys Γ X} {H : Sys.Home D} {V : X → Prop}
  {π : Γ →* J} {φ : Γ →* G} {ρ : G →* J} {m n : ℕ}

namespace Parallel
open Sys Charts
variable [Countable Γ] [MeasurableEq X] [Countable J]
  [MeasurableSpace J] [MeasurableSingletonClass J] [MeasurableEq J]
  {p q s t k b : ℕ} {i : Bool} {x y z : X} {a f g l : Γ} {u w : J}

variable {C : Config D π} {r : ℕ} {α β γ : X × J}

namespace Run

variable (R : Run C)

variable (T : ℕ → Target π) (i : Bool) (k : ℕ)

def home (F : Tower (R.data T i k)) (hF : ∀ α, F.captures α) : Home D where
  row n := pull D (F.row n)
  mono _ _ h _ _ a := F.mono h a
  cover x y h := hF (x,1) (y,1) (R.quotient_pair _ _ h)

theorem quick_home (h : (R.data T i k).Regular) :
    ∃ H : Home D, ∀ j m x, ∃ b, ∀ y, H.row m x y → R.Good T i k y → (T j).quick D b y := by
  obtain ⟨F,hF⟩ := h
  refine ⟨R.home T i k F (fun z => hF z trivial),?_⟩
  intro j m x
  obtain ⟨b,hb⟩ := R.uniform T i k x m j
  exact ⟨b,fun _ e => hb _ (F.bound e)⟩

end Run

theorem pass (hΓ : derivedSeries Γ (n+1) = ⊥)
    [MeasurableSpace (Level Γ n)] [MeasurableSingletonClass (Level Γ n)] [Countable (Level Γ n)]
    {C : Config D (proj Γ n)} (R : Run C) (Z : Catalog Γ n)
    (hr : ∀ i k, (R.data Z.list i k).Regular) : D.Regular := by
  have small (i k) : D.Small (R.Good Z.list i k) := by
    obtain ⟨H,hH⟩ := R.quick_home Z.list i k (hr i k)
    have hp : Z.Passed H (R.Good Z.list i k) := hH
    exact criterion hΓ (R.live_bm _ _) (R.live_inv _ _) hp.heights (fun _ h => hp.lists h)
  apply R.rare.cover (Small.count (p := fun i => fun x => ∃ k, R.Good Z.list i k x)
    (fun i => Small.count (small i)))
  intro x
  exact or_iff_not_imp_left.mpr fun h => R.live_cover (R.tests Z.list) (not_not.mp h)

end Parallel

open Parallel

/-- Uniform induction, with enough space for one more address coordinate. -/
def RegularAt (n : ℕ) :=
  ∀ (Γ : Type u) [Group Γ] [Countable Γ] (X : Type (max u v)) [MeasurableSpace X]
    [MeasurableEq X] [MulAction Γ X] [MeasurableConstSMul Γ X] (D : Sys Γ X),
    derivedSeries Γ (n+1) = ⊥ → D.Regular

theorem records (n : ℕ) : RegularAt.{u,v} n := by
  induction n with
  | zero =>
    intro Γ _ _ X _ _ _ _ D h
    exact Parallel.base D h
  | succ n ih =>
    intro Γ _ _ X _ _ _ _ D h
    letI : Countable (Level Γ (n+1)) := (onto Γ _).countable
    letI : MeasurableSpace (Level Γ (n+1)) := ⊤
    letI : MeasurableSingletonClass (Level Γ (n+1)) := ⟨fun _ => trivial⟩
    letI : IsMulCommutative (proj Γ (n+1)).ker := by
      rw [proj_ker]
      exact last_comm h
    obtain ⟨C⟩ := configure D (onto Γ (n+1))
    obtain ⟨R⟩ := run C
    obtain ⟨Z⟩ := catalog (Γ := Γ) (n := n+1)
    exact pass h R Z (fun i k => ih _ _ _ (lower_level Γ (n+1)))

end SolvableHyperfinite
end
end

/- Source module SolvableProof.Orbit -/
section
set_option maxHeartbeats 1500000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite

universe u v
namespace Orbit

variable {Γ : Type u} {X : Type v} [Group Γ] [Countable Γ] [MulAction Γ X]
  [MeasurableSpace X] [MeasurableConstSMul Γ X]

def ambient (Γ X : Type*) [Group Γ] [Countable Γ] [MulAction Γ X]
    [MeasurableSpace X] [MeasurableConstSMul Γ X] : Ambient X :=
  Ambient.ofMap (fun x y => ∃ g : Γ, g • x = y)
    ⟨fun x => ⟨1,one_smul _ _⟩,by
      rintro x _ ⟨g,rfl⟩
      exact ⟨g⁻¹,inv_smul_smul _ _⟩,by
      rintro x _ _ ⟨g,rfl⟩ ⟨f,rfl⟩
      exact ⟨f*g,mul_smul _ _ _⟩⟩
    (fun g : Γ => fun x => g • x) (fun _ => measurable_const_smul _) (fun _ _ => Iff.rfl)

variable (Γ) {f : X → ℕ → Bool}

def system (hf : Measurable f) : Sys Γ X where
  toAmbient := ambient Γ X
  orbit g _ := ⟨g,rfl⟩
  toLog := {
    L := ProperIntegerLength.ofCountable Γ
    bit x _
      | 0 => true
      | n+1 => f x n
    borel := by
      rintro _ (_|n)
      · exact measurable_const
      · exact (measurable_pi_apply n).comp hf
    default := fun _ _ hn => (hn rfl).elim
  }
  live := fun _ _ _ a => ⟨a,le_rfl,fun _ _ _ _ _ => rfl⟩

theorem exact_at (hf : Measurable f) (hi : Function.Injective f)
    {x y : X} {N : ℕ} (h : (system Γ hf).P N x y) : x = y := by
  let D := system Γ hf
  apply hi
  funext n
  let a := 2*N+n+1
  have ho : D.Opening N x a := ⟨by unfold a; omega,fun _ _ _ _ _ => rfl⟩
  have he := h.1 a (.start ho) (a+1) (Nat.lt_succ_self _) 1
    (by rw [D.L.len_one,mul_zero]; exact Nat.zero_le _) (n+1) (by unfold a; omega)
  rw [one_smul,one_smul] at he
  exact he

theorem positive_length [Group.IsSolvable Γ] : ∃ n, derivedSeries Γ (n+1) = ⊥ := by
  obtain ⟨n,h⟩ := Group.IsSolvable.solvable (G := Γ)
  exact ⟨n,eq_bot_iff.mpr ((derivedSeries_antitone Γ (Nat.le_succ n)).trans (le_of_eq h))⟩

def Exhaust (Γ X : Type*) [Group Γ] [MulAction Γ X] [MeasurableSpace X] :=
  ∃ F : ℕ → X → X → Prop, (∀ n, Equivalence (F n)) ∧ (∀ n, BR (F n)) ∧
    (∀ n x, {y | F n x y}.Finite) ∧ (∀ n x y, F n x y → F (n+1) x y) ∧
    ∀ x y, (MulAction.orbitRel Γ X).r x y ↔ ∃ n, F n x y

theorem of_regular [MeasurableEq X] (hf : Measurable f) (hi : Function.Injective f)
    (h : (system Γ hf).Regular) : Exhaust Γ X := by
  let D := system Γ hf
  obtain ⟨F,hF⟩ := h
  refine ⟨fun n => (F.row n).rel,fun n => (F.row n).equiv,fun n => (F.row n).br,?_,
    fun n _ _ e => F.mono (Nat.le_succ n) e,?_⟩
  · intro n x
    apply ((D.L.finite_ball n).image (fun g => g • x)).subset
    intro y hy
    obtain ⟨g,hg⟩ := F.bound hy
    exact ⟨g,hg.len,(exact_at Γ hf hi hg.front.pass).symm⟩
  · intro x y
    constructor
    · rintro ⟨g,rfl⟩
      exact hF _ trivial _ (D.action g y 0).goes.rev.e
    · rintro ⟨n,hn⟩
      exact (F.row n).ambient ((F.row n).rev hn)

end Orbit
end SolvableHyperfinite
end
end

/- Source module SolvableProof.Exhaust -/
section
set_option maxHeartbeats 1400000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

universe u v
namespace Orbit

/-- A universe lift allows one to use countably many quotient coordinates
even when the group and the original action space have different universes. -/
theorem exhaust (Γ : Type u) (X : Type v) [Group Γ] [Countable Γ] [Group.IsSolvable Γ]
    [MulAction Γ X] [MeasurableSpace X] [StandardBorelSpace X] [MeasurableConstSMul Γ X] :
    Exhaust Γ X := by
  let Y := ULift.{u} X
  letI : MulAction Γ Y := {
    smul g x := ULift.up (g • x.down)
    one_smul x := congrArg ULift.up (one_smul Γ x.down)
    mul_smul g h x := congrArg ULift.up (mul_smul g h x.down)
  }
  letI : MeasurableConstSMul Γ Y :=
    ⟨fun g => measurable_up.comp ((measurable_const_smul g).comp measurable_down)⟩
  obtain ⟨f,hf,hi⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated (α := X)
  let f' : Y → ℕ → Bool := fun y => f y.down
  have hf' : Measurable f' := hf.comp measurable_down
  have hi' : Function.Injective f' := fun _ _ he => congrArg ULift.up (hi he)
  letI : MeasurableEq Y := by
    constructor
    change BM fun p : Y × Y => p.1 = p.2
    exact (BM.eq (hf'.comp measurable_fst) (hf'.comp measurable_snd)).of_iff
      (fun _ => hi'.eq_iff)
  obtain ⟨n,hn⟩ := positive_length Γ
  have h := records.{u,v} n Γ Y (system Γ hf') hn
  obtain ⟨F,hF,hb,hc,hm,he⟩ := of_regular Γ hf' hi' h
  refine ⟨fun n x y => F n (ULift.up x) (ULift.up y),?_,?_,?_,?_,?_⟩
  · intro n
    exact ⟨fun _ => (hF n).refl _,fun a => (hF n).symm a,fun a b => (hF n).trans a b⟩
  · intro n
    exact (hb n).pull (measurable_up.comp measurable_fst) (measurable_up.comp measurable_snd)
  · intro n x
    apply ((hc n (ULift.up x)).image ULift.down).subset
    exact fun y hy => ⟨ULift.up y,hy,rfl⟩
  · exact fun n x y a => hm n _ _ a
  · intro x y
    rw [←he]
    constructor
    · rintro ⟨g,hg⟩
      exact ⟨g,congrArg ULift.up hg⟩
    · rintro ⟨g,hg⟩
      exact ⟨g,congrArg ULift.down hg⟩

end Orbit
end SolvableHyperfinite
end
end

theorem solution (G X : Type*) [Group G] [Countable G] [Group.IsSolvable G]
    [MulAction G X] [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableConstSMul G X] :
    HellmanLevy.CBER.IsHyperfinite (MulAction.orbitRel G X).r := by
  exact SolvableHyperfinite.Orbit.exhaust G X
