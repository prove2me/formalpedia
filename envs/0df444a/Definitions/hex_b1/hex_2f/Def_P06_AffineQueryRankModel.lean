-- Prove2me | Definitions.hex_b1.hex_2f.Def_P06_AffineQueryRankModel
-- name    : P06_AffineQueryRankModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T10:17:16.452538+00:00
-- url     : https://prove2.me/theorems/b12f3e19-6ff6-5081-80e6-ea17bba9c80d
-- title:
--   F₂ matrix, unary/binary residual systems, and zero-sum support packing
-- statement:
--   A finite coordinate matrix action over F₂, homogeneous residual subspaces defined by unary zero pins and binary equality edges, their minimum query-rank model, and the maximum disjoint nonempty zero-sum column-support packing number.
-- source:
--   P06 research archive, execute-affine-rank.json; homogeneous unary/binary query-rank core of the affine characterization by disjoint zero-sum column supports.

import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
A checked linear-algebra component of the affine-query-rank argument.
For a matrix over F₂, a block indicator is in the homogeneous kernel exactly
when the columns indexed by that block sum to zero. This is the bridge from
the combinatorial packing quantity Z(A) to subspaces of ker A.
-/

open Finset

namespace AffineRank

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable {n m : ℕ}

/-- The F₂ indicator of a coordinate block. -/
def blockIndicator (S : Finset (Fin n)) : Fin n → ZMod 2 :=
  fun i => if i ∈ S then 1 else 0

/-- Matrix action, with rows indexed by `m` and columns by `n`. -/
def matrixAction (A : Fin n → Fin m → ZMod 2) (x : Fin n → ZMod 2) : Fin m → ZMod 2 :=
  fun j => ∑ i, x i * A i j

/-- Applying the matrix to a block indicator is exactly the sum of the
corresponding columns. -/
theorem matrixAction_blockIndicator (A : Fin n → Fin m → ZMod 2)
    (S : Finset (Fin n)) (j : Fin m) :
    matrixAction A (blockIndicator S) j = ∑ i ∈ S, A i j := by
  classical
  simp [matrixAction, blockIndicator]

/-- Thus the block indicator belongs to the homogeneous kernel iff its
columns form a zero-sum support. -/
theorem blockIndicator_in_kernel_iff (A : Fin n → Fin m → ZMod 2)
    (S : Finset (Fin n)) :
    (∀ j, matrixAction A (blockIndicator S) j = 0) ↔
      (∀ j, ∑ i ∈ S, A i j = 0) := by
  simp only [matrixAction_blockIndicator]

/-- The matrix action as a linear map. -/
def matrixActionLinearMap (A : Fin n → Fin m → ZMod 2) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) where
  toFun := matrixAction A
  map_add' := by
    intro x y
    funext j
    simp [matrixAction, add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro c x
    funext j
    simp [matrixAction, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- Disjoint nonempty block indicators are linearly independent over F₂. -/
theorem disjoint_blockIndicators_linearIndependent {ι : Type*} [Fintype ι]
    (B : ι → Finset (Fin n))
    (hne : ∀ i, (B i).Nonempty)
    (hdis : ∀ i j, i ≠ j → Disjoint (B i) (B j)) :
    LinearIndependent (ZMod 2) (fun i => blockIndicator (B i)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  obtain ⟨x, hx⟩ := hne i
  have hsum : ∑ j, c j * blockIndicator (B j) x = c i := by
    rw [Finset.sum_eq_single i]
    · simp [blockIndicator, hx]
    · intro j hj hji
      have hnot : x ∉ B j := by
        intro hxj
        exact (Finset.disjoint_left.mp (hdis i j (Ne.symm hji))) hx hxj
      simp [blockIndicator, hnot]
    · simp
  have heval := congrFun hc x
  simpa [hsum] using heval

/-- Each disjoint zero-sum packing gives that many independent kernel
vectors, hence bounds its size by the kernel dimension. -/
theorem zeroSum_packing_card_le_kernel_finrank {ι : Type*} [Fintype ι]
    (A : Fin n → Fin m → ZMod 2)
    (B : ι → Finset (Fin n))
    (hne : ∀ i, (B i).Nonempty)
    (hdis : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hz : ∀ i j, ∑ x ∈ B i, A x j = 0) :
    Fintype.card ι ≤ Module.finrank (ZMod 2) (LinearMap.ker (matrixActionLinearMap A)) := by
  let hbase := disjoint_blockIndicators_linearIndependent B hne hdis
  let v : ι → LinearMap.ker (matrixActionLinearMap A) :=
    fun i => ⟨blockIndicator (B i),
      LinearMap.mem_ker.mpr (funext fun j =>
        (blockIndicator_in_kernel_iff A (B i)).2 (hz i) j)⟩
  have hv : LinearIndependent (ZMod 2) v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    apply (Fintype.linearIndependent_iff.mp hbase) c ?_ i
    have hval := congrArg (fun z : LinearMap.ker (matrixActionLinearMap A) =>
      (z : Fin n → ZMod 2)) hc
    simpa [v] using hval
  simpa using hv.fintype_card_le_finrank


/-- A labeled family of nonempty, pairwise disjoint supports whose columns
sum to zero. -/
def IsZeroSumPacking (A : Fin n → Fin m → ZMod 2)
    (F : Finset (Finset (Fin n))) : Prop :=
  (∀ S ∈ F, S.Nonempty) ∧
  (∀ S ∈ F, ∀ T ∈ F, S ≠ T → Disjoint S T) ∧
  (∀ S ∈ F, ∀ j, ∑ i ∈ S, A i j = 0)

/-- The maximum packing number, represented as a maximum over all families
of coordinate supports. -/
noncomputable def zeroSumPackingNumber (A : Fin n → Fin m → ZMod 2) : ℕ := by
  classical
  exact Finset.univ.sup fun F : Finset (Finset (Fin n)) =>
    if IsZeroSumPacking A F then F.card else 0

/-- Every packing has cardinality at most `dim ker A`. -/
theorem finset_zeroSumPacking_card_le_kernel_finrank
    (A : Fin n → Fin m → ZMod 2)
    (F : Finset (Finset (Fin n)))
    (hF : IsZeroSumPacking A F) :
    F.card ≤ Module.finrank (ZMod 2) (LinearMap.ker (matrixActionLinearMap A)) := by
  let ι := {S // S ∈ F}
  let B : ι → Finset (Fin n) := fun S => S.1
  have hne : ∀ S, (B S).Nonempty := fun S => hF.1 S.1 S.2
  have hdis : ∀ S T, S ≠ T → Disjoint (B S) (B T) := by
    intro S T hneST
    exact hF.2.1 S.1 S.2 T.1 T.2 (by
      intro h
      apply hneST
      exact Subtype.ext h)
  have hz : ∀ S j, ∑ i ∈ B S, A i j = 0 := fun S j => hF.2.2 S.1 S.2 j
  have hbound := zeroSum_packing_card_le_kernel_finrank A B hne hdis hz
  simpa [ι] using hbound

/-- The defined disjoint-zero-sum packing number cannot exceed the kernel
dimension. -/
theorem zeroSumPackingNumber_le_kernel_finrank (A : Fin n → Fin m → ZMod 2) :
    zeroSumPackingNumber A ≤ Module.finrank (ZMod 2) (LinearMap.ker (matrixActionLinearMap A)) := by
  classical
  unfold zeroSumPackingNumber
  apply Finset.sup_le
  intro F hmem
  by_cases hF : IsZeroSumPacking A F
  · simp only [if_pos hF]
    exact finset_zeroSumPacking_card_le_kernel_finrank A F hF
  · simp only [if_neg hF]
    exact Nat.zero_le _


/-- The maximum in `zeroSumPackingNumber` is attained by an actual packing
(including the empty packing when the maximum is zero). -/
theorem exists_max_zeroSumPacking (A : Fin n → Fin m → ZMod 2) :
    ∃ F : Finset (Finset (Fin n)),
      IsZeroSumPacking A F ∧ F.card = zeroSumPackingNumber A := by
  classical
  obtain ⟨G, hG, hsup⟩ := Finset.exists_mem_eq_sup
    (Finset.univ : Finset (Finset (Finset (Fin n))))
    (Finset.univ_nonempty)
    (fun F : Finset (Finset (Fin n)) =>
      if IsZeroSumPacking A F then F.card else 0)
  by_cases hvalid : IsZeroSumPacking A G
  · refine ⟨G, hvalid, ?_⟩
    simpa [zeroSumPackingNumber, hvalid] using hsup.symm
  · have hzero : zeroSumPackingNumber A = 0 := by
      unfold zeroSumPackingNumber
      rw [hsup]
      simp [hvalid]
    refine ⟨∅, ?_, ?_⟩
    · simp [IsZeroSumPacking]
    · simp [hzero]


/-- An undirected binary-equation edge, represented by either orientation in `E`. -/
def parityEdge (E : Finset (Fin n × Fin n)) (i j : Fin n) : Prop :=
  (i, j) ∈ E ∨ (j, i) ∈ E

/-- Values satisfying every binary edge equation are constant along the
symmetric transitive closure of the edges. -/
theorem equal_on_parityEdge_closure
    (E : Finset (Fin n × Fin n)) (x : Fin n → ZMod 2)
    (hedge : ∀ i j, parityEdge E i j → x i = x j) :
    ∀ i j, Relation.EqvGen (parityEdge E) i j → x i = x j := by
  intro i j h
  induction h with
  | rel _ _ hij => exact hedge _ _ hij
  | refl _ => rfl
  | symm _ _ _ hih => exact hih.symm
  | trans _ _ _ _ _ hih₁ hih₂ => exact hih₁.trans hih₂

/-- Any edge-closure component containing a pinned coordinate has value zero. -/
theorem zero_on_pinned_parityEdge_closure
    (E : Finset (Fin n × Fin n)) (P : Finset (Fin n))
    (x : Fin n → ZMod 2)
    (hedge : ∀ i j, parityEdge E i j → x i = x j)
    (hpins : ∀ i ∈ P, x i = 0)
    {i p : Fin n} (hpin : p ∈ P)
    (hconn : Relation.EqvGen (parityEdge E) i p) :
    x i = 0 :=
  (equal_on_parityEdge_closure E x hedge i p hconn).trans (hpins p hpin)

/-- A unary homogeneous parity equation `x i = 0` is a pin. A binary
homogeneous equation `x i + x j = 0` is the edge equality `x i = x j`. -/
theorem binary_parity_zero_iff_equal (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  constructor
  · intro h
    have := congrArg (fun z : ZMod 2 => z - b) h
    simpa using this
  · rintro rfl
    exact ZModModule.add_self a


/-- The least representative of the finite component containing a coordinate. -/
theorem exists_least_parityComponent_representative
    (E : Finset (Fin n × Fin n)) (i : Fin n) :
    ∃ r, Relation.EqvGen (parityEdge E) i r ∧
      ∀ j, Relation.EqvGen (parityEdge E) i j → r ≤ j := by
  classical
  let C : Finset (Fin n) := Finset.univ.filter fun j =>
    Relation.EqvGen (parityEdge E) i j
  have hC : C.Nonempty := ⟨i, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Relation.EqvGen.refl i⟩⟩
  refine ⟨C.min' hC, ?_, ?_⟩
  · exact (Finset.mem_filter.mp (Finset.min'_mem C hC)).2
  · intro j hj
    exact Finset.min'_le C j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)

/-- Two least representatives of the same finite parity component coincide. -/
theorem least_parityComponent_representative_unique
    (E : Finset (Fin n × Fin n)) (r s : Fin n)
    (hr : (∀ j, Relation.EqvGen (parityEdge E) r j → r ≤ j))
    (hs : (∀ j, Relation.EqvGen (parityEdge E) s j → s ≤ j))
    (hrs : Relation.EqvGen (parityEdge E) r s) : r = s := by
  have hsr : Relation.EqvGen (parityEdge E) s r :=
    Relation.EqvGen.symm _ _ hrs
  exact le_antisymm (hr s hrs) (hs r hsr)


/-- The finite coordinate set of a parity-edge connected component. -/
noncomputable def parityComponent (E : Finset (Fin n × Fin n)) (r : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => Relation.EqvGen (parityEdge E) r i

/-- The union of all components containing a unary pin. -/
noncomputable def parityPinnedClosure (E : Finset (Fin n × Fin n)) (P : Finset (Fin n)) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i =>
    ∃ p, p ∈ P ∧ Relation.EqvGen (parityEdge E) i p

/-- Component membership is exactly edge-closure reachability. -/
theorem mem_parityComponent {E : Finset (Fin n × Fin n)} {r i : Fin n} :
    i ∈ parityComponent E r ↔ Relation.EqvGen (parityEdge E) r i := by
  classical
  simp [parityComponent]

/-- Each connected component is finite and nonempty. -/
theorem parityComponent_nonempty (E : Finset (Fin n × Fin n)) (r : Fin n) :
    (parityComponent E r).Nonempty :=
  ⟨r, mem_parityComponent.mpr (Relation.EqvGen.refl r)⟩

/-- Distinct edge components are disjoint. -/
theorem parityComponent_disjoint (E : Finset (Fin n × Fin n)) (r s : Fin n)
    (hrs : ¬ Relation.EqvGen (parityEdge E) r s) :
    Disjoint (parityComponent E r) (parityComponent E s) := by
  apply Finset.disjoint_left.mpr
  intro i hir his
  have hri := mem_parityComponent.mp hir
  have hsi := mem_parityComponent.mp his
  exact hrs (Relation.EqvGen.trans _ _ _ hri (Relation.EqvGen.symm _ _ hsi))

/-- The set of coordinates connected to any unary pin is closed under
edge reachability. -/
theorem parityPinnedClosure_closed
    (E : Finset (Fin n × Fin n)) (P : Finset (Fin n))
    {i j : Fin n} (hij : Relation.EqvGen (parityEdge E) i j)
    (hj : j ∈ parityPinnedClosure E P) :
    i ∈ parityPinnedClosure E P := by
  classical
  have hq : ∃ p, p ∈ P ∧ Relation.EqvGen (parityEdge E) j p := by
    simpa [parityPinnedClosure] using hj
  rcases hq with ⟨p, hp, hjp⟩
  simp [parityPinnedClosure]
  exact ⟨p, hp, Relation.EqvGen.trans _ _ _ hij hjp⟩


/-- The canonical least-coordinate representative of a parity component. -/
def isParityComponentRoot (E : Finset (Fin n × Fin n)) (r : Fin n) : Prop :=
  ∀ j, Relation.EqvGen (parityEdge E) r j → r ≤ j

/-- Representatives of the components disjoint from the pinned closure. -/
def freeParityComponentRoots (E : Finset (Fin n × Fin n)) (P : Finset (Fin n)) :=
  {r : Fin n // isParityComponentRoot E r ∧ r ∉ parityPinnedClosure E P}
noncomputable instance freeParityComponentRootsFintype
    (E : Finset (Fin n × Fin n)) (P : Finset (Fin n)) :
    Fintype (freeParityComponentRoots E P) := by
  classical
  letI : Finite (freeParityComponentRoots E P) :=
    Finite.of_injective Subtype.val Subtype.val_injective
  exact Fintype.ofFinite _


/-- The free component represented by a root. -/
noncomputable def freeParityComponent (E : Finset (Fin n × Fin n))
    (P : Finset (Fin n)) (r : freeParityComponentRoots E P) : Finset (Fin n) :=
  parityComponent E r.1

/-- Every free component is nonempty. -/
theorem freeParityComponent_nonempty (E : Finset (Fin n × Fin n))
    (P : Finset (Fin n)) (r : freeParityComponentRoots E P) :
    (freeParityComponent E P r).Nonempty :=
  parityComponent_nonempty E r.1

/-- Distinct free roots index disjoint components. -/
theorem freeParityComponent_pairwise_disjoint
    (E : Finset (Fin n × Fin n)) (P : Finset (Fin n))
    (r s : freeParityComponentRoots E P) (hrs : r ≠ s) :
    Disjoint (freeParityComponent E P r) (freeParityComponent E P s) := by
  apply parityComponent_disjoint
  intro hrel
  apply hrs
  apply Subtype.ext
  exact le_antisymm (r.2.1 s.1 hrel) (s.2.1 r.1 (Relation.EqvGen.symm _ _ hrel))


/-- Every unpinned coordinate lies in the component of a unique free root. -/
theorem exists_freeParityComponent_for_notPinned
    (E : Finset (Fin n × Fin n)) (P : Finset (Fin n))
    {i : Fin n} (hi : i ∉ parityPinnedClosure E P) :
    ∃ r : freeParityComponentRoots E P, i ∈ freeParityComponent E P r := by
  obtain ⟨r, hir, hmin⟩ := exists_least_parityComponent_representative E i
  have hroot : isParityComponentRoot E r := by
    intro j hrj
    exact hmin j (Relation.EqvGen.trans _ _ _ hir hrj)
  have hrfree : r ∉ parityPinnedClosure E P := by
    intro hrpin
    exact hi (parityPinnedClosure_closed E P hir hrpin)
  refine ⟨⟨r, hroot, hrfree⟩, ?_⟩
  exact mem_parityComponent.mpr (Relation.EqvGen.symm _ _ hir)

/-- Free component blocks are disjoint from the entire pinned closure. -/
theorem freeParityComponent_disjoint_pinned
    (E : Finset (Fin n × Fin n)) (P : Finset (Fin n))
    (r : freeParityComponentRoots E P) :
    Disjoint (freeParityComponent E P r) (parityPinnedClosure E P) := by
  apply Finset.disjoint_left.mpr
  intro i hir hip
  exact r.2.2 (parityPinnedClosure_closed E P
    (mem_parityComponent.mp hir) hip)

/-- An edge has both endpoints pinned, or both endpoints in one free component. -/
theorem parityEdge_partitioned_by_freeComponents
    (E : Finset (Fin n × Fin n)) (P : Finset (Fin n))
    (i j : Fin n) (hij : parityEdge E i j) :
    (i ∈ parityPinnedClosure E P ∧ j ∈ parityPinnedClosure E P) ∨
      ∃ r : freeParityComponentRoots E P,
        i ∈ freeParityComponent E P r ∧ j ∈ freeParityComponent E P r := by
  have hconn : Relation.EqvGen (parityEdge E) i j :=
    Relation.EqvGen.rel _ _ hij
  by_cases hip : i ∈ parityPinnedClosure E P
  · exact Or.inl ⟨hip,
      parityPinnedClosure_closed E P
        (Relation.EqvGen.symm _ _ hconn) hip⟩
  · obtain ⟨r, hir⟩ := exists_freeParityComponent_for_notPinned E P hip
    have hri : Relation.EqvGen (parityEdge E) r.1 i :=
      mem_parityComponent.mp hir
    exact Or.inr ⟨r, hir,
      mem_parityComponent.mpr (Relation.EqvGen.trans _ _ _ hri hconn)⟩

/-- The indicator of one free component satisfies all pins and edge
equalities of the homogeneous parity system. -/
theorem freeParityComponent_indicator_solution
    (E : Finset (Fin n × Fin n)) (P : Finset (Fin n))
    (r : freeParityComponentRoots E P) :
    (∀ i ∈ parityPinnedClosure E P,
      blockIndicator (freeParityComponent E P r) i = 0) ∧
    (∀ i j, parityEdge E i j →
      blockIndicator (freeParityComponent E P r) i =
        blockIndicator (freeParityComponent E P r) j) := by
  constructor
  · intro i hi
    have hnot : i ∉ freeParityComponent E P r := by
      intro hir
      exact (Finset.disjoint_left.mp
        (freeParityComponent_disjoint_pinned E P r)) hir hi
    simp [blockIndicator, hnot]
  · intro i j hij
    rcases parityEdge_partitioned_by_freeComponents E P i j hij with
      ⟨hip, hjp⟩ | ⟨q, hiq, hjq⟩
    · have hnoti : i ∉ freeParityComponent E P r :=
        fun h => (Finset.disjoint_left.mp
          (freeParityComponent_disjoint_pinned E P r)) h hip
      have hnotj : j ∉ freeParityComponent E P r :=
        fun h => (Finset.disjoint_left.mp
          (freeParityComponent_disjoint_pinned E P r)) h hjp
      simp [blockIndicator, hnoti, hnotj]
    · by_cases hqr : q = r
      · subst q
        simp [blockIndicator, hiq, hjq]
      · have hnoti : i ∉ freeParityComponent E P r := by
          intro hir
          exact (Finset.disjoint_left.mp
            (freeParityComponent_pairwise_disjoint E P q r hqr)) hiq hir
        have hnotj : j ∉ freeParityComponent E P r := by
          intro hjr
          exact (Finset.disjoint_left.mp
            (freeParityComponent_pairwise_disjoint E P q r hqr)) hjq hjr
        simp [blockIndicator, hnoti, hnotj]


/-- Every free component's vertices are connected by edge paths. -/
theorem freeParityComponent_connected
    (E : Finset (Fin n × Fin n)) (P : Finset (Fin n))
    (r : freeParityComponentRoots E P) {i j : Fin n}
    (hi : i ∈ freeParityComponent E P r)
    (hj : j ∈ freeParityComponent E P r) :
    Relation.EqvGen (parityEdge E) i j := by
  apply Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (mem_parityComponent.mp hi))
  exact mem_parityComponent.mp hj


/-- Pin membership propagates to every vertex in its edge component. -/
theorem parityPinnedClosure_propagates
    (E : Finset (Fin n × Fin n)) (P : Finset (Fin n))
    {i j : Fin n} (hij : Relation.EqvGen (parityEdge E) i j)
    (hj : j ∈ parityPinnedClosure E P) :
    i ∈ parityPinnedClosure E P := by
  classical
  have hq : ∃ p, p ∈ P ∧ Relation.EqvGen (parityEdge E) j p := by
    simpa [parityPinnedClosure] using hj
  rcases hq with ⟨p, hp, hjp⟩
  simp [parityPinnedClosure]
  exact ⟨p, hp, Relation.EqvGen.trans _ _ _ hij hjp⟩


/-- A linear combination of block indicators, evaluated at a coordinate. -/
def blockCombination {ι : Type*} [Fintype ι] (B : ι → Finset (Fin n))
    (c : ι → ZMod 2) (x : Fin n) : ZMod 2 :=
  ∑ k, c k * blockIndicator (B k) x

/-- Homogeneous unary pins and equality constraints within each free block. -/
def blockParitySolution {ι : Type*} [Fintype ι] (B : ι → Finset (Fin n))
    (P : Finset (Fin n)) (x : Fin n → ZMod 2) : Prop :=
  (∀ i ∈ P, x i = 0) ∧
  (∀ k i j, i ∈ B k → j ∈ B k → x i = x j)

/-- If `B` is a disjoint partition of the unpinned coordinates, the solutions
of the corresponding homogeneous pin/equality constraints are exactly the
span of the block indicators. This is the partition-level form of the
unary/binary parity-system characterization. -/
theorem blockParitySolution_iff_blockCombination {ι : Type*} [Fintype ι]
    (B : ι → Finset (Fin n)) (P : Finset (Fin n))
    (hne : ∀ k, (B k).Nonempty)
    (hdis : ∀ k l, k ≠ l → Disjoint (B k) (B l))
    (hpdis : ∀ k, Disjoint (B k) P)
    (hcover : ∀ x, x ∉ P → ∃ k, x ∈ B k)
    (x : Fin n → ZMod 2) :
    blockParitySolution B P x ↔
      ∃ c : ι → ZMod 2, ∀ i, blockCombination B c i = x i := by
  classical
  constructor
  · rintro ⟨hpins, hconst⟩
    let c : ι → ZMod 2 := fun k => x (Classical.choose (hne k))
    refine ⟨c, fun i => ?_⟩
    by_cases hip : i ∈ P
    · have hnot : ∀ k, i ∉ B k := by
        intro k hik
        exact (Finset.disjoint_left.mp (hpdis k)) hik hip
      simp [blockCombination, c, blockIndicator, hnot, hpins i hip]
    · obtain ⟨k, hik⟩ := hcover i hip
      have hsum : ∑ l, c l * blockIndicator (B l) i = c k := by
        rw [Finset.sum_eq_single k]
        · simp [blockIndicator, hik]
        · intro l hl hnekl
          have hnot : i ∉ B l := by
            intro hil
            exact (Finset.disjoint_left.mp (hdis k l (Ne.symm hnekl))) hik hil
          simp [blockIndicator, hnot]
        · simp
      have hrep : Classical.choose (hne k) ∈ B k := Classical.choose_spec (hne k)
      have hxrep := hconst k i (Classical.choose (hne k)) hik hrep
      simp [blockCombination, c, hsum, hxrep]
  · rintro ⟨c, hc⟩
    constructor
    · intro i hi
      have hnot : ∀ k, i ∉ B k := by
        intro k hik
        exact (Finset.disjoint_left.mp (hpdis k)) hik hi
      have hzero : blockCombination B c i = 0 := by
        simp [blockCombination, blockIndicator, hnot]
      simpa [hc i] using hzero
    · intro k i j hik hjk
      have hsame : blockCombination B c i = blockCombination B c j := by
        unfold blockCombination
        apply Finset.sum_congr rfl
        intro l _
        by_cases hkl : l = k
        · subst l
          simp [blockIndicator, hik, hjk]
        · have hnoti : i ∉ B l := by
            intro hil
            exact (Finset.disjoint_left.mp (hdis k l (Ne.symm hkl))) hik hil
          have hnotj : j ∉ B l := by
            intro hjl
            exact (Finset.disjoint_left.mp (hdis k l (Ne.symm hkl))) hjk hjl
          simp [blockIndicator, hnoti, hnotj]
      calc
        x i = blockCombination B c i := (hc i).symm
        _ = blockCombination B c j := hsame
        _ = x j := hc j


/-- For a partition into free edge-components and the pinned part `P`, the
homogeneous edge equations and unary pins have exactly the free-block
indicators as a spanning family. The component assumptions explicitly require
that edges stay inside a free component or inside `P`, and that vertices in a
free block are connected by edge paths. -/
theorem parityEdgeSystem_iff_blockCombination {ι : Type*} [Fintype ι]
    (E : Finset (Fin n × Fin n)) (P : Finset (Fin n))
    (B : ι → Finset (Fin n))
    (hne : ∀ k, (B k).Nonempty)
    (hdis : ∀ k l, k ≠ l → Disjoint (B k) (B l))
    (hpdis : ∀ k, Disjoint (B k) P)
    (hcover : ∀ x, x ∉ P → ∃ k, x ∈ B k)
    (hedgePartition : ∀ i j, parityEdge E i j →
      (i ∈ P ∧ j ∈ P) ∨ ∃ k, i ∈ B k ∧ j ∈ B k)
    (hconnected : ∀ k i j, i ∈ B k → j ∈ B k →
      Relation.EqvGen (parityEdge E) i j)
    (x : Fin n → ZMod 2) :
    (∀ i ∈ P, x i = 0) ∧ (∀ i j, parityEdge E i j → x i = x j) ↔
      ∃ c : ι → ZMod 2, ∀ i, blockCombination B c i = x i := by
  have hblock := blockParitySolution_iff_blockCombination B P hne hdis hpdis hcover x
  constructor
  · rintro ⟨hp, he⟩
    apply hblock.mp
    refine ⟨hp, fun k i j hik hjk => ?_⟩
    exact equal_on_parityEdge_closure E x he i j (hconnected k i j hik hjk)
  · intro hc
    have hs : blockParitySolution B P x := hblock.mpr hc
    refine ⟨hs.1, fun i j hij => ?_⟩
    rcases hedgePartition i j hij with ⟨hip, hjp⟩ | ⟨k, hik, hjk⟩
    · exact (hs.1 i hip).trans (hs.1 j hjp).symm
    · exact hs.2 k i j hik hjk



/-- The free component blocks form the required finite partition: nonempty,
pairwise disjoint, disjoint from the pinned closure, and covering its
complement. -/
theorem freeParityComponents_partition
    (E : Finset (Fin n × Fin n)) (P : Finset (Fin n)) :
    (∀ r : freeParityComponentRoots E P,
      (freeParityComponent E P r).Nonempty) ∧
    (∀ r s : freeParityComponentRoots E P, r ≠ s →
      Disjoint (freeParityComponent E P r) (freeParityComponent E P s)) ∧
    (∀ r : freeParityComponentRoots E P,
      Disjoint (freeParityComponent E P r) (parityPinnedClosure E P)) ∧
    (∀ i, i ∉ parityPinnedClosure E P →
      ∃ r : freeParityComponentRoots E P, i ∈ freeParityComponent E P r) :=
  ⟨freeParityComponent_nonempty E P,
    freeParityComponent_pairwise_disjoint E P,
    freeParityComponent_disjoint_pinned E P,
    fun i hi => exists_freeParityComponent_for_notPinned E P hi⟩

/-- Pins on any vertex are equivalent to pinning the entire components that
meet the unary pins, provided edge equations are imposed. -/
theorem parityPins_iff_pinnedClosure
    (E : Finset (Fin n × Fin n)) (P : Finset (Fin n))
    (x : Fin n → ZMod 2) :
    (∀ i ∈ P, x i = 0) ∧
      (∀ i j, parityEdge E i j → x i = x j) ↔
    (∀ i ∈ parityPinnedClosure E P, x i = 0) ∧
      (∀ i j, parityEdge E i j → x i = x j) := by
  constructor
  · rintro ⟨hp, he⟩
    refine ⟨?_, he⟩
    intro i hi
    have hreach : ∃ p, p ∈ P ∧ Relation.EqvGen (parityEdge E) i p := by
      simpa [parityPinnedClosure] using hi
    obtain ⟨p, hp', hconn⟩ := hreach
    exact (equal_on_parityEdge_closure E x he i p hconn).trans (hp p hp')
  · rintro ⟨hp, he⟩
    refine ⟨?_, he⟩
    intro i hi
    apply hp
    simp [parityPinnedClosure]
    exact ⟨i, hi, Relation.EqvGen.refl i⟩

/-- The original unary pins and binary equations have precisely the free
connected-component indicators as a spanning family. The finite component
partition is constructed from edge-closure classes, not assumed. -/
theorem paritySystem_freeComponents_iff_blockCombination
    (E : Finset (Fin n × Fin n)) (P : Finset (Fin n))
    (x : Fin n → ZMod 2) :
    (∀ i ∈ P, x i = 0) ∧
      (∀ i j, parityEdge E i j → x i = x j) ↔
    ∃ c : freeParityComponentRoots E P → ZMod 2,
      ∀ i, blockCombination (fun r => freeParityComponent E P r) c i = x i := by
  have hp := freeParityComponents_partition E P
  have hparts := parityEdgeSystem_iff_blockCombination E
    (parityPinnedClosure E P)
    (fun r : freeParityComponentRoots E P => freeParityComponent E P r)
    hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
    (parityEdge_partitioned_by_freeComponents E P)
    (fun r i j hi hj => freeParityComponent_connected E P r hi hj)
    x
  exact (parityPins_iff_pinnedClosure E P x).trans hparts


/-- Any subspace of a unary/binary parity system that is contained in `ker A`
has dimension at most `Z(A)`: its free component indicators form a valid
zero-sum packing. -/
theorem freeParityRoots_card_le_zeroSumPackingNumber
    (A : Fin n → Fin m → ZMod 2)
    (E : Finset (Fin n × Fin n)) (P : Finset (Fin n))
    (hker : ∀ x : Fin n → ZMod 2,
      ((∀ i ∈ parityPinnedClosure E P, x i = 0) ∧
        (∀ i j, parityEdge E i j → x i = x j)) →
      ∀ j, matrixAction A x j = 0) :
    Fintype.card (freeParityComponentRoots E P) ≤ zeroSumPackingNumber A := by
  classical
  let f : freeParityComponentRoots E P → Finset (Fin n) :=
    fun r => freeParityComponent E P r
  let F : Finset (Finset (Fin n)) := Finset.univ.image f
  have hinj : Set.InjOn f
      ((Finset.univ : Finset (freeParityComponentRoots E P)) : Set (freeParityComponentRoots E P)) := by
    intro r hr s hs hfs
    apply Subtype.ext
    have hrmem : r.1 ∈ f r := by
      exact mem_parityComponent.mpr (Relation.EqvGen.refl r.1)
    have hsreach : Relation.EqvGen (parityEdge E) s.1 r.1 := by
      apply mem_parityComponent.mp
      change r.1 ∈ f s
      rw [← hfs]
      exact hrmem
    have hrsreach : Relation.EqvGen (parityEdge E) r.1 s.1 :=
      Relation.EqvGen.symm _ _ hsreach
    exact le_antisymm (r.2.1 s.1 hrsreach) (s.2.1 r.1 hsreach)
  have hcard : F.card = Fintype.card (freeParityComponentRoots E P) := by
    dsimp [F]
    rw [Finset.card_image_iff.mpr hinj]
    simp
  have hvalid : IsZeroSumPacking A F := by
    refine ⟨?_, ?_, ?_⟩
    · intro S hS
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hS
      exact freeParityComponent_nonempty E P r
    · intro S hS T hT hST
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hS
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hT
      have hrs : r ≠ s := by
        intro hrs
        apply hST
        simpa [f] using congrArg f hrs
      exact freeParityComponent_pairwise_disjoint E P r s hrs
    · intro S hS j
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hS
      have hsol := freeParityComponent_indicator_solution E P r
      exact (blockIndicator_in_kernel_iff A (freeParityComponent E P r)).1
        (hker _ hsol) j
  have hle :
      (if IsZeroSumPacking A F then F.card else 0) ≤
        Finset.univ.sup (fun G : Finset (Finset (Fin n)) =>
          if IsZeroSumPacking A G then G.card else 0) := by
    exact Finset.le_sup (s := Finset.univ)
      (f := fun G : Finset (Finset (Fin n)) =>
        if IsZeroSumPacking A G then G.card else 0)
      (Finset.mem_univ F)
  unfold zeroSumPackingNumber
  calc
    Fintype.card (freeParityComponentRoots E P) = F.card := hcard.symm
    _ = (if IsZeroSumPacking A F then F.card else 0) := by simp [hvalid]
    _ ≤ Finset.univ.sup
        (fun G : Finset (Finset (Fin n)) =>
          if IsZeroSumPacking A G then G.card else 0) := hle


/-- The dimension of the free-component solution space is the number of free
components: their indicator family is linearly independent and spans exactly
the homogeneous parity solutions. -/
theorem freeParityComponent_span_finrank
    (E : Finset (Fin n × Fin n)) (P : Finset (Fin n)) :
    Fintype.card (freeParityComponentRoots E P) =
      (Set.range (fun r : freeParityComponentRoots E P =>
        blockIndicator (freeParityComponent E P r))).finrank (ZMod 2) := by
  apply (linearIndependent_iff_card_eq_finrank_span).mp
  exact disjoint_blockIndicators_linearIndependent
    (fun r : freeParityComponentRoots E P => freeParityComponent E P r)
    (freeParityComponent_nonempty E P)
    (freeParityComponent_pairwise_disjoint E P)

/-- The vector subspace of homogeneous unary pins and binary equality edges. -/
def paritySystemSubmodule
    (E : Finset (Fin n × Fin n)) (P : Finset (Fin n)) :
    Submodule (ZMod 2) (Fin n → ZMod 2) where
  carrier := {x | (∀ i ∈ P, x i = 0) ∧
    (∀ i j, parityEdge E i j → x i = x j)}
  zero_mem' := by
    constructor <;> simp
  add_mem' := by
    intro x y hx hy
    constructor
    · intro i hi
      change x i + y i = 0
      rw [hx.1 i hi, hy.1 i hi]
      simp
    · intro i j hij
      change x i + y i = x j + y j
      rw [hx.2 i j hij, hy.2 i j hij]
  smul_mem' := by
    intro c x hx
    constructor
    · intro i hi
      simp [hx.1 i hi]
    · intro i j hij
      simpa using congrArg (fun z : ZMod 2 => c * z) (hx.2 i j hij)

/-- A vector obtained by a coefficient combination of a finite family of
block indicators lies in their span. -/
def blockCombinationVector {ι : Type*} [Fintype ι]
    (B : ι → Finset (Fin n)) (c : ι → ZMod 2) : Fin n → ZMod 2 :=
  fun i => blockCombination B c i

theorem blockCombinationVector_mem_span {ι : Type*} [Fintype ι]
    (B : ι → Finset (Fin n)) (c : ι → ZMod 2) :
    blockCombinationVector B c ∈
      Submodule.span (ZMod 2) (Set.range (fun k => blockIndicator (B k))) := by
  have hrepr : blockCombinationVector B c =
      ∑ k, c k • blockIndicator (B k) := by
    funext i
    simp [blockCombinationVector, blockCombination, smul_eq_mul]
  rw [hrepr]
  exact Submodule.sum_mem _ (fun k hk =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))

/-- The homogeneous unary/binary solution subspace is exactly the span of its
free-component indicators. -/
theorem paritySystemSubmodule_eq_freeComponentSpan
    (E : Finset (Fin n × Fin n)) (P : Finset (Fin n)) :
    paritySystemSubmodule E P =
      Submodule.span (ZMod 2) (Set.range (fun r : freeParityComponentRoots E P =>
        blockIndicator (freeParityComponent E P r))) := by
  apply le_antisymm
  · intro x hx
    have hsys := (paritySystem_freeComponents_iff_blockCombination E P x).mp hx
    rcases hsys with ⟨c, hc⟩
    rw [← funext hc]
    exact blockCombinationVector_mem_span
      (fun r : freeParityComponentRoots E P => freeParityComponent E P r) c
  · apply Submodule.span_le.2
    rintro _ ⟨r, rfl⟩
    change (∀ i ∈ P, blockIndicator (freeParityComponent E P r) i = 0) ∧
      (∀ i j, parityEdge E i j →
        blockIndicator (freeParityComponent E P r) i =
          blockIndicator (freeParityComponent E P r) j)
    refine ⟨?_, (freeParityComponent_indicator_solution E P r).2⟩
    intro i hi
    have hip : i ∈ parityPinnedClosure E P := by
      simp [parityPinnedClosure]
      exact ⟨i, hi, Relation.EqvGen.refl i⟩
    exact (freeParityComponent_indicator_solution E P r).1 i hip

/-- A residual space is legal when it is the actual homogeneous solution
space of a unary/binary parity system and is contained in `ker A`. -/
def LegalResidualSpace (A : Fin n → Fin m → ZMod 2)
    (E : Finset (Fin n × Fin n)) (P : Finset (Fin n)) : Prop :=
  paritySystemSubmodule E P ≤ LinearMap.ker (matrixActionLinearMap A)

/-- Query rank required to reduce the original homogeneous kernel to a legal
unary/binary residual space. -/
noncomputable def residualQueryRank (A : Fin n → Fin m → ZMod 2)
    (E : Finset (Fin n × Fin n)) (P : Finset (Fin n)) : ℕ :=
  Module.finrank (ZMod 2) (LinearMap.ker (matrixActionLinearMap A)) -
    Module.finrank (ZMod 2) (paritySystemSubmodule E P)

/-- At least one legal residual system exists: pinning every coordinate gives
the zero subspace. -/
theorem exists_legalResidualQueryRank (A : Fin n → Fin m → ZMod 2) :
    ∃ k : ℕ, ∃ E P,
      LegalResidualSpace A E P ∧ residualQueryRank A E P = k := by
  classical
  let E : Finset (Fin n × Fin n) := ∅
  let P : Finset (Fin n) := Finset.univ
  have hlegal : LegalResidualSpace A E P := by
    intro x hx
    have hx0 : x = 0 := by
      funext i
      exact hx.1 i (by simp [P])
    apply LinearMap.mem_ker.mpr
    change (matrixActionLinearMap A) x = 0
    rw [hx0]
    simp
  exact ⟨residualQueryRank A E P, E, P, hlegal, rfl⟩

/-- The minimum query rank over all actual unary/binary residual systems. -/
noncomputable def minimumResidualQueryRank (A : Fin n → Fin m → ZMod 2) : ℕ := by
  classical
  exact Nat.find (exists_legalResidualQueryRank A)

/-- The finite index type of supports in a packing. -/
abbrev PackingIndex (F : Finset (Finset (Fin n))) := ↥F

noncomputable instance packingIndexFintype (F : Finset (Finset (Fin n))) :
    Fintype (PackingIndex F) := by
  classical
  exact Fintype.ofFinset F (fun _ => Iff.rfl)

/-- Equality edges connecting every pair of coordinates inside each block. -/
noncomputable def packingBlockEdges (F : Finset (Finset (Fin n))) :
    Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter fun e =>
    ∃ S, S ∈ F ∧ e.1 ∈ S ∧ e.2 ∈ S

/-- Coordinates outside every block are pinned to zero. -/
noncomputable def packingOutsidePins (F : Finset (Finset (Fin n))) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => ∀ S, S ∈ F → i ∉ S


/-- Under the partition hypotheses, the actual parity-system subspace is
exactly the span of the block indicators. -/
theorem paritySystemSubmodule_eq_blockSpan {ι : Type*} [Fintype ι]
    (E : Finset (Fin n × Fin n)) (P : Finset (Fin n))
    (B : ι → Finset (Fin n))
    (hne : ∀ k, (B k).Nonempty)
    (hdis : ∀ k l, k ≠ l → Disjoint (B k) (B l))
    (hpdis : ∀ k, Disjoint (B k) P)
    (hcover : ∀ x, x ∉ P → ∃ k, x ∈ B k)
    (hedgePartition : ∀ i j, parityEdge E i j →
      (i ∈ P ∧ j ∈ P) ∨ ∃ k, i ∈ B k ∧ j ∈ B k)
    (hconnected : ∀ k i j, i ∈ B k → j ∈ B k →
      Relation.EqvGen (parityEdge E) i j) :
    paritySystemSubmodule E P =
      Submodule.span (ZMod 2) (Set.range (fun k => blockIndicator (B k))) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨c, hc⟩ :=
      (parityEdgeSystem_iff_blockCombination E P B hne hdis hpdis hcover
        hedgePartition hconnected x).mp hx
    rw [← funext hc]
    exact blockCombinationVector_mem_span B c
  · apply Submodule.span_le.2
    intro x hx
    obtain ⟨k, rfl⟩ := hx
    change (∀ i ∈ P, blockIndicator (B k) i = 0) ∧
      (∀ i j, parityEdge E i j →
        blockIndicator (B k) i = blockIndicator (B k) j)
    constructor
    · intro i hi
      have hnot : i ∉ B k := by
        intro hik
        exact (Finset.disjoint_left.mp (hpdis k)) hik hi
      simp [blockIndicator, hnot]
    · intro i j hij
      rcases hedgePartition i j hij with ⟨hip, hjp⟩ | ⟨l, hil, hjl⟩
      · have hnoti : i ∉ B k := fun hik =>
          (Finset.disjoint_left.mp (hpdis k)) hik hip
        have hnotj : j ∉ B k := fun hjk =>
          (Finset.disjoint_left.mp (hpdis k)) hjk hjp
        simp [blockIndicator, hnoti, hnotj]
      · by_cases hkl : k = l
        · subst l
          simp [blockIndicator, hil, hjl]
        · have hnoti : i ∉ B k := by
            intro hik
            exact (Finset.disjoint_left.mp (hdis k l hkl)) hik hil
          have hnotj : j ∉ B k := by
            intro hjk
            exact (Finset.disjoint_left.mp (hdis k l hkl)) hjk hjl
          simp [blockIndicator, hnoti, hnotj]




/-- Every pair of vertices in the same packing block is an equality edge. -/
theorem packingBlockEdge_mem (F : Finset (Finset (Fin n)))
    (S : PackingIndex F) {i j : Fin n} (hi : i ∈ S.1) (hj : j ∈ S.1) :
    (i, j) ∈ packingBlockEdges F := by
  classical
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_univ _, ⟨S.1, S.2, hi, hj⟩⟩


set_option maxHeartbeats 800000 in
/-- The support family of a packing, with outside coordinates pinned, satisfies
all hypotheses of the parity-system block theorem using within-block edges. -/
theorem packingBlockEdges_partitionData
    (A : Fin n → Fin m → ZMod 2)
    (F : Finset (Finset (Fin n))) (hF : IsZeroSumPacking A F) :
    (∀ S : PackingIndex F, S.1.Nonempty) ∧
    (∀ S T : PackingIndex F, S ≠ T → Disjoint S.1 T.1) ∧
    (∀ S : PackingIndex F, Disjoint S.1 (packingOutsidePins F)) ∧
    (∀ i, i ∉ packingOutsidePins F → ∃ S : PackingIndex F, i ∈ S.1) ∧
    (∀ i j, parityEdge (packingBlockEdges F) i j →
      (i ∈ packingOutsidePins F ∧ j ∈ packingOutsidePins F) ∨
        ∃ S : PackingIndex F, i ∈ S.1 ∧ j ∈ S.1) ∧
    (∀ S : PackingIndex F, ∀ i j, i ∈ S.1 → j ∈ S.1 →
      Relation.EqvGen (parityEdge (packingBlockEdges F)) i j) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro S
    exact hF.1 S.1 S.2
  · intro S T hST
    exact hF.2.1 S.1 S.2 T.1 T.2 (by
      intro h
      apply hST
      exact Subtype.ext h)
  · intro S
    apply Finset.disjoint_left.mpr
    intro i hi hip
    have hp : ∀ T, T ∈ F → i ∉ T := by
      simpa [packingOutsidePins] using hip
    exact hp S.1 S.2 hi
  · intro i hi
    by_contra hnone
    have hpin : ∀ S, S ∈ F → i ∉ S := by
      intro S hSF hmem
      exact hnone ⟨⟨S, hSF⟩, hmem⟩
    exact hi (by simpa [packingOutsidePins] using hpin)
  · intro i j hij
    rcases hij with hij | hji
    · have hmem : (i, j) ∈ packingBlockEdges F := hij
      change (i, j) ∈ Finset.univ.filter
        (fun e => ∃ S, S ∈ F ∧ e.1 ∈ S ∧ e.2 ∈ S) at hmem
      rcases (Finset.mem_filter.mp hmem).2 with ⟨S, hSF, hi, hj⟩
      exact Or.inr ⟨⟨S, hSF⟩, hi, hj⟩
    · have hmem : (j, i) ∈ packingBlockEdges F := hji
      change (j, i) ∈ Finset.univ.filter
        (fun e => ∃ S, S ∈ F ∧ e.1 ∈ S ∧ e.2 ∈ S) at hmem
      rcases (Finset.mem_filter.mp hmem).2 with ⟨S, hSF, hj, hi⟩
      exact Or.inr ⟨⟨S, hSF⟩, hi, hj⟩
  · intro S i j hi hj
    apply Relation.EqvGen.rel _ _
    exact Or.inl (packingBlockEdge_mem F S hi hj)


/-- Every zero-sum packing yields a legal within-block equality system whose
homogeneous solution space has exactly the packing cardinality. -/
theorem packingBlockResidual_legal
    (A : Fin n → Fin m → ZMod 2)
    (F : Finset (Finset (Fin n))) (hF : IsZeroSumPacking A F) :
    LegalResidualSpace A (packingBlockEdges F) (packingOutsidePins F) ∧
    Module.finrank (ZMod 2)
      (paritySystemSubmodule (packingBlockEdges F) (packingOutsidePins F)) =
        F.card := by
  classical
  let E := packingBlockEdges F
  let P := packingOutsidePins F
  let B : PackingIndex F → Finset (Fin n) := fun S => S.1
  have hd := packingBlockEdges_partitionData A F hF
  have hspan : paritySystemSubmodule E P =
      Submodule.span (ZMod 2) (Set.range (fun S : PackingIndex F =>
        blockIndicator (B S))) :=
    paritySystemSubmodule_eq_blockSpan E P B
      hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2
  have hker : Submodule.span (ZMod 2) (Set.range (fun S : PackingIndex F =>
      blockIndicator (B S))) ≤ LinearMap.ker (matrixActionLinearMap A) := by
    apply Submodule.span_le.2
    rintro _ ⟨S, rfl⟩
    apply LinearMap.mem_ker.mpr
    funext j
    exact (blockIndicator_in_kernel_iff A (B S)).2
      (fun j => hF.2.2 S.1 S.2 j) j
  have hli : LinearIndependent (ZMod 2) (fun S : PackingIndex F =>
      blockIndicator (B S)) :=
    disjoint_blockIndicators_linearIndependent B hd.1 hd.2.1
  refine ⟨?_, ?_⟩
  · change paritySystemSubmodule E P ≤ LinearMap.ker (matrixActionLinearMap A)
    rw [hspan]
    exact hker
  · rw [hspan]
    calc
      Module.finrank (ZMod 2)
          (Submodule.span (ZMod 2) (Set.range (fun S : PackingIndex F =>
            blockIndicator (B S)))) =
          Fintype.card (PackingIndex F) :=
        finrank_span_eq_card hli
      _ = F.card := by
        change Fintype.card (PackingIndex F) = F.card
        exact Fintype.card_coe F


/-- The dimension of the actual unary/binary homogeneous solution subspace is
the number of its free connected components. -/
theorem paritySystemSubmodule_finrank
    (E : Finset (Fin n × Fin n)) (P : Finset (Fin n)) :
    Module.finrank (ZMod 2) (paritySystemSubmodule E P) =
      Fintype.card (freeParityComponentRoots E P) := by
  rw [paritySystemSubmodule_eq_freeComponentSpan]
  exact (freeParityComponent_span_finrank E P).symm


/-- Every legal residual space has dimension at most the zero-sum packing
number, because its free edge-components yield a packing. -/
theorem legalResidual_finrank_le_zeroSumPackingNumber
    (A : Fin n → Fin m → ZMod 2)
    (E : Finset (Fin n × Fin n)) (P : Finset (Fin n))
    (hlegal : LegalResidualSpace A E P) :
    Module.finrank (ZMod 2) (paritySystemSubmodule E P) ≤
      zeroSumPackingNumber A := by
  rw [paritySystemSubmodule_finrank]
  apply freeParityRoots_card_le_zeroSumPackingNumber A E P
  intro x hx j
  have hsys : (∀ i ∈ P, x i = 0) ∧
      (∀ i j, parityEdge E i j → x i = x j) :=
    (parityPins_iff_pinnedClosure E P x).2 hx
  change x ∈ paritySystemSubmodule E P at hsys
  change paritySystemSubmodule E P ≤ LinearMap.ker (matrixActionLinearMap A) at hlegal
  have hxker : x ∈ LinearMap.ker (matrixActionLinearMap A) := hlegal hsys
  exact congrFun (LinearMap.mem_ker.mp hxker) j


end AffineRank


