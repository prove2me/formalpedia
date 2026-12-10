-- Prove2me | Definitions.hex_71.hex_5e.Def_GRHPackT000
-- name    : GRHPackT000
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-10T17:30:27.048267+00:00
-- url     : https://prove2.me/theorems/715e8e4a-ca29-52dc-bd7c-1114d6131ffb
-- title:
--   Definitions bundle GRHPackT000 — the prelude modules of the compact GRH proof (GRHPack, level 1)
-- statement:
--   A definitions bundle of the first top-down cut of the compact Lean proof of GRH for Dirichlet $L$-functions ([lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src) at commit 72fead1, folder `grh-compact/src`; Anthropic, Apache-2.0; the proof is Levent Alpöge's, with Claude), in its port to Lean 4.33.1 and Mathlib 0df444a3 with every declaration under the namespace `GRHPack`.
--
--   It holds the port's two prelude modules whole, `Lib/General/LinearAlgebra/Base.lean` and `Lib/Compat.lean`: library-level lemmas and compatibility names (determinants and block matrices, products of reals at most one, `HasUniqueDiv`, `IsVoid`, `SubmoduleElem`, `Functor.Elements.homMk` and `isoMk`, a scoped `d⁄dX` notation for power-series derivatives, a few instances), together with the global attributes these modules set. Every carved file of the proof imports this bundle so that it elaborates with those attributes in force, as in the source; the definitions of the level-1 statements are in `Def_GRHPackT001`. The declarations are the source's, carved mechanically: the carve reorders them and restates the namespaces and `open`s each needs. The source's project options `maxHeartbeats 4000000` and `maxSynthPendingDepth 3`, which the verifier does not set, are stated as `set_option` lines.
--
--   **Contents.** 64 declarations: 5 definitions or abbreviations, 8 instances, 48 theorems and 3 notations.
-- source:
--   Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions, https://github.com/lsernau/grh-lean (commit 72fead1, folder grh-compact/src; Apache-2.0); ported to Lean 4.33.1 and Mathlib 0df444a3 and every declaration moved under the namespace GRHLean. The proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf); Lib/General/LinearAlgebra/Base.lean, Lib/Compat.lean, the two prelude modules of the port, whole Packed copy for a shorter route: namespace GRHLean renamed GRHPack, imports pointed at the packed GRHPack bundles, and the per-section scaffolding repeated from the source modules (empty sections, unused variable/open lines, repeated set_option) removed. Declarations are unchanged. Original: GRHLeanT000 (a7a998b9-cb1d-4a6f-a77a-3e824c0bf7a2).

import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.GradedMonoid
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.LieRinehartAlgebra.Defs
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.NonAssoc.LieAdmissible.Defs
import Mathlib.Algebra.NonAssoc.PreLie.Basic
import Mathlib.Algebra.Order.Group.Cone
import Mathlib.Algebra.Order.Quantale
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.Ring.CentroidHom
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.CategoryTheory.Action.Concrete
import Mathlib.CategoryTheory.Countable
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Grp
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Data.FinEnum
import Mathlib.Data.FunLike.Fintype
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.RootSystem.Defs
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Order.CompletePartialOrder
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.Coalgebra.Hom
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.Valuation.Extension
import Mathlib.Tactic.Have
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Algebra.ValuativeRel.ValuativeTopology
import Mathlib.Topology.Algebra.Valued.ValuationTopology
import Mathlib.Topology.Connected.Separation

set_option maxHeartbeats 4000000

namespace GRHPack
-- module Solutions.GRHPack.Lib.Compat
set_option maxSynthPendingDepth 3

open GRHPack

/-! Compatibility shims for building this tree on Lean v4.33.1 + Mathlib 0df444a3.

The sources were written for Lean v4.35.0 + Mathlib 56a00585.  Each declaration below restates a
lemma or class of that newer toolchain (same name, same statement up to the typeclass
generality available here) and proves it from what the older toolchain provides. -/

universe u

/-! ### Lean core v4.35: `if_pos`/`if_neg`/`dif_pos`/`dif_neg` were renamed. -/

theorem ite_eq_left {c : Prop} {h : Decidable c} (hc : c) {α : Sort u} {t e : α} :
    (ite c t e) = t := if_pos hc

theorem ite_eq_right {c : Prop} {h : Decidable c} (hnc : ¬c) {α : Sort u} {t e : α} :
    (ite c t e) = e := if_neg hnc

theorem dite_eq_left {c : Prop} {h : Decidable c} (hc : c) {α : Sort u} {t : c → α}
    {e : ¬ c → α} : (dite c t e) = t hc := dif_pos hc

theorem dite_eq_right {c : Prop} {h : Decidable c} (hnc : ¬c) {α : Sort u} {t : c → α}
    {e : ¬ c → α} : (dite c t e) = e hnc := dif_neg hnc

/-! ### Mathlib 56a00585: `IsConcreteLE.le_iff` (was `SetLike.le_def`). -/

namespace IsConcreteLE
open _root_.IsConcreteLE

variable {A B : Type*} [SetLike A B]

theorem le_iff [LE A] [IsConcreteLE A B] {S T : A} : S ≤ T ↔ ∀ ⦃x⦄, x ∈ S → x ∈ T :=
  SetLike.le_def

theorem not_le_iff_exists [LE A] [IsConcreteLE A B] {p q : A} : ¬p ≤ q ↔ ∃ x ∈ p, x ∉ q :=
  SetLike.not_le_iff_exists

theorem lt_iff_le_and_exists [PartialOrder A] [IsConcreteLE A B] {p q : A} :
    p < q ↔ p ≤ q ∧ ∃ x ∈ q, x ∉ p := SetLike.lt_iff_le_and_exists

theorem exists_of_lt [PartialOrder A] [IsConcreteLE A B] {p q : A} (h : p < q) : ∃ x ∈ q, x ∉ p :=
  SetLike.exists_of_lt h

end IsConcreteLE

/-! ### Mathlib 56a00585: `HasUniqueDiv` (here `IsAddTorsionFree` carries the same field). -/

/-- An additive monoid has unique divisibility if `n • ·` is injective for every `n ≠ 0`. -/
abbrev HasUniqueDiv (M : Type*) [AddMonoid M] := IsAddTorsionFree M

alias HasUniqueDiv.of_isTorsionFree := IsAddTorsionFree.of_isTorsionFree

/-! ### Mathlib 56a00585: `Matrix.linearIndependent_col_iff_isUnit` over Artinian rings. -/

namespace Matrix
open _root_.Matrix

variable {m : Type*} [DecidableEq m] [Fintype m]

theorem linearIndependent_row_iff_isUnit {R : Type*} [Ring R] [IsArtinianRing R]
    {A : Matrix m m R} : LinearIndependent R A.row ↔ IsUnit A := by
  rw [IsArtinianRing.isUnit_iff_isRightRegular, isRightRegular_iff_vecMul_injective,
    vecMul_injective_iff]

theorem linearIndependent_col_iff_isUnit {R : Type*} [CommRing R] [IsArtinianRing R]
    {A : Matrix m m R} : LinearIndependent R A.col ↔ IsUnit A := by
  rw [← row_transpose, linearIndependent_row_iff_isUnit, isUnit_transpose]

end Matrix

/-! ### Mathlib 56a00585: `DoubleCoset.mk_out_eq_mul` with bounded quantifiers.

Mathlib 0df444a3 states it as `∃ h k : G, h ∈ H ∧ k ∈ K ∧ _`; uses in this tree that rely on the
newer shape call this restatement instead. -/

open _root_.DoubleCoset in
theorem DoubleCoset.mk_out_eq_mul_v2 {G : Type*} [Group G] (H K : Subgroup G) (g : G) :
    ∃ h ∈ H, ∃ k ∈ K, (DoubleCoset.mk H K g : DoubleCoset.Quotient ↑H ↑K).out = h * g * k :=
  let ⟨h, k, hh, hk, e⟩ := DoubleCoset.mk_out_eq_mul H K g; ⟨h, hh, k, hk, e⟩

/-! ### Mathlib 56a00585: assorted renamed lemmas (stated as upstream, proved from the old names). -/

namespace Finset
open _root_.Finset

variable {ι R : Type*} [CommMonoidWithZero R] [Preorder R] [ZeroLEOneClass R] [PosMulMono R]
  {f g : ι → R} {s t : Finset ι}

lemma prod_le_prod₀ (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := prod_le_prod h0 h1

lemma prod_le_one₀ (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 :=
  prod_le_one h0 h1

lemma one_le_prod₀ (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := one_le_prod hf

lemma prod_le_prod_of_subset_of_le_one₀ (h : s ⊆ t) (hf₀ : ∀ i ∈ t, 0 ≤ f i)
    (hf : ∀ i ∈ t, i ∉ s → f i ≤ 1) : ∏ i ∈ t, f i ≤ ∏ i ∈ s, f i :=
  prod_le_prod_of_subset_of_le_one h hf₀ hf

end Finset

namespace Finset
open _root_.Finset

variable {ι R : Type*} [CommMonoidWithZero R] [PartialOrder R] [ZeroLEOneClass R] [PosMulStrictMono R]
  [Nontrivial R] {f g : ι → R} {s : Finset ι}

lemma prod_lt_prod₀ (hf : ∀ i ∈ s, 0 < f i) (hfg : ∀ i ∈ s, f i ≤ g i)
    (hlt : ∃ i ∈ s, f i < g i) : ∏ i ∈ s, f i < ∏ i ∈ s, g i := prod_lt_prod hf hfg hlt

lemma prod_lt_prod_of_nonempty₀ (hf : ∀ i ∈ s, 0 < f i) (hfg : ∀ i ∈ s, f i < g i)
    (h_ne : s.Nonempty) : ∏ i ∈ s, f i < ∏ i ∈ s, g i := prod_lt_prod_of_nonempty hf hfg h_ne

end Finset

open _root_.WithZero in
lemma WithZero.inv_exp {G : Type*} [AddGroup G] (a : G) :
    (WithZero.exp a)⁻¹ = WithZero.exp (-a) := rfl

theorem multiplicity_eq_zero_of_not_dvd {α : Type*} [Monoid α] {a b : α} (h : ¬ a ∣ b) :
    multiplicity a b = 0 := multiplicity_eq_zero.mpr h

theorem isIntegral_ratCast_iff {R : Type*} [CommRing R] {K : Type*} [DivisionRing K] [CharZero K]
    [Algebra R ℚ] [Algebra R K] [IsScalarTower R ℚ K] {q : ℚ} :
    IsIntegral R (q : K) ↔ IsIntegral R q := isIntegral_algebraMap_iff (A := ℚ) (RingHom.injective _)

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Limits.Pi in
alias CategoryTheory.Limits.Pi.lift_comp_π := CategoryTheory.Limits.Pi.lift_π
open _root_.Subgroup in
alias Subgroup.isClosed_of_discreteTopology := Subgroup.isClosed_of_discrete
open _root_.AddSubgroup in
alias AddSubgroup.isClosed_of_discreteTopology := AddSubgroup.isClosed_of_discrete
open _root_.LinearMap in
alias LinearMap.baseChange_eq_lTensor := LinearMap.baseChange_eq_ltensor
open _root_.PowerSeries in
alias PowerSeries.order_zero_of_isUnit := PowerSeries.order_zero_of_unit
open _root_.HasEnoughRootsOfUnity in
alias HasEnoughRootsOfUnity.exists_isPrimitiveRoot := HasEnoughRootsOfUnity.exists_primitiveRoot
open _root_.Ideal _root_.Ideal.IsIntegral in
alias Ideal.IsIntegral.under_ne_bot := Ideal.IsIntegral.comap_ne_bot
open _root_.Set in
alias Set.equivOfEq := Equiv.setCongr
open _root_.Set in
alias Set.equivOfEq_apply := Equiv.setCongr_apply
open _root_.Set in
alias Set.equivOfEq_symm_apply := Equiv.setCongr_symm_apply

open _root_.IsAlgClosed in
theorem IsAlgClosed.isSquare {k : Type*} [Field k] [IsAlgClosed k] (x : k) : IsSquare x :=
  IsAlgClosed.exists_eq_mul_self x

open _root_.Measurable in
theorem Measurable.of_eval {α δ : Type*} {X : δ → Type*} [MeasurableSpace α]
    [∀ a, MeasurableSpace (X a)] {f : α → ∀ a, X a} (hf : ∀ a, Measurable fun c => f c a) :
    Measurable f := measurable_pi_lambda f hf

open _root_.DoubleCoset in
/-- Mathlib 56a00585's `DoubleCoset.eq`, with all arguments implicit. -/
theorem DoubleCoset.eq_v2 {G : Type*} [Group G] {H K : Subgroup G} {a b : G} :
    DoubleCoset.mk H K a = DoubleCoset.mk H K b ↔ ∃ h ∈ H, ∃ k ∈ K, b = h * a * k :=
  DoubleCoset.eq H K a b

/-! ### Mathlib 56a00585: `CategoryOfElements` API moved to the `Functor.Elements` namespace.

(Upstream also turned `Functor.Elements` into a structure; here it is still a sigma type, and
proofs that build elements anonymously were adjusted at the use site.) -/

namespace CategoryTheory
open _root_.CategoryTheory

universe w' v' u'

open _root_.CategoryTheory.Functor _root_.CategoryTheory.Functor.Elements in
/-- Constructor for morphisms in the category of elements (56a00585 binders). -/
abbrev Functor.Elements.homMk {C : Type u'} [Category.{v'} C] {F : C ⥤ Type w'} {x y : F.Elements}
    (f : x.1 ⟶ y.1) (hf : F.map f x.2 = y.2 := by cat_disch) : x ⟶ y :=
  CategoryOfElements.homMk x y f hf

open _root_.CategoryTheory.Functor _root_.CategoryTheory.Functor.Elements in
/-- Constructor for isomorphisms in the category of elements (56a00585 binders). -/
def Functor.Elements.isoMk {C : Type u'} [Category.{v'} C] {F : C ⥤ Type w'} {x y : F.Elements}
    (e : x.1 ≅ y.1) (he : F.map e.hom x.2 = y.2 := by cat_disch) : x ≅ y :=
  CategoryOfElements.isoMk x y e he
open _root_.CategoryTheory.Functor _root_.CategoryTheory.Functor.Elements in
alias Functor.Elements.hom_ext := CategoryOfElements.ext
open _root_.CategoryTheory.Functor _root_.CategoryTheory.Functor.Elements in
alias Functor.Elements.comp_hom := CategoryOfElements.comp_val
open _root_.CategoryTheory.Functor _root_.CategoryTheory.Functor.Elements in
alias Functor.Elements.id_hom := CategoryOfElements.id_val
open _root_.CategoryTheory.Functor _root_.CategoryTheory.Functor.Elements in
alias Functor.Elements.Hom.map_val := CategoryOfElements.map_snd
open _root_.CategoryTheory.Functor _root_.CategoryTheory.Functor.Elements in
alias Functor.Elements.π := CategoryOfElements.π

end CategoryTheory

open _root_.LinearMap in
@[simp] protected theorem LinearMap.coe_add {R S M M₂ : Type*} [Semiring R] [Semiring S]
    [AddCommMonoid M] [AddCommMonoid M₂] [Module R M] [Module S M₂] {σ₁₂ : R →+* S}
    (f g : M →ₛₗ[σ₁₂] M₂) : ⇑(f + g) = ⇑f + ⇑g := rfl

open _root_.Subgroup in
alias Subgroup.tendsto_coe_cofinite_of_isDiscrete := Subgroup.tendsto_coe_cofinite_of_discrete
open _root_.AddSubgroup in
alias AddSubgroup.tendsto_coe_cofinite_of_isDiscrete := AddSubgroup.tendsto_coe_cofinite_of_discrete
open _root_.MonoidHom in
alias MonoidHom.tendsto_coe_cofinite_of_isDiscrete := MonoidHom.tendsto_coe_cofinite_of_discrete
open _root_.AddMonoidHom in
alias AddMonoidHom.tendsto_coe_cofinite_of_isDiscrete :=
  AddMonoidHom.tendsto_coe_cofinite_of_discrete

/-! ### Mathlib 56a00585: tensor-product induction without a `zero` case.

Registered as the `induction` eliminator, as upstream, so `induction x with | tmul | add` works. -/

open scoped _root_.TensorProduct in
open _root_.TensorProduct in
@[elab_as_elim, induction_eliminator]
protected theorem TensorProduct.inductionOn {R : Type*} [CommSemiring R] {M N : Type*}
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N] {motive : M ⊗[R] N → Prop}
    (z : M ⊗[R] N) (tmul : ∀ x y, motive <| x ⊗ₜ[R] y)
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive z :=
  TensorProduct.induction_on z (by simpa using tmul 0 0) tmul add

open _root_.List in
alias List.sum_le_length_nsmul := List.sum_le_card_nsmul
open _root_.List in
alias List.prod_le_pow_length := List.prod_le_pow_card

/-! ### Mathlib 56a00585: `PowerSeries.derivative` infers its ring.

Here `derivative R` takes `R` explicitly; this overload of the scoped `d⁄dX` notation lets
`d⁄dX f` elaborate as `derivative _ f` (the original `d⁄dX R f` form still works). -/

namespace PowerSeries
open _root_.PowerSeries
scoped notation "d⁄dX" => _root_.PowerSeries.derivative _
end PowerSeries

end GRHPack
namespace GRHPack
-- module Solutions.GRHPack.Lib.General.LinearAlgebra.Base
set_option maxSynthPendingDepth 3

open GRHPack

/-! General lemmas of linear algebra and matrices (textbook or folklore).

This file: Instance priorities, shortcut instances, simp set-up; Mathlib matrix lemmas restated with
classical decidability. -/

/-- The proposition that α is empty, that is, has no elements; a synonym for `IsEmpty α`. -/
def IsVoid := IsEmpty
@[simp 1001] lemma isEmpty_iff_isVoid α : IsEmpty α ↔ IsVoid α := .rfl
attribute [instance 20] MonTypeEquivalenceMon.monMonoid
  CommMonTypeEquivalenceCommMon.commMonCommMonoid GrpTypeEquivalenceGrp.grpGroup
  IsPurelyInseparable.isIntegral NonUnitalNonAssocSemiring.toAddCommMonoid
  IsDedekindDomain.toIsDomain SetLike.GradeZero.instCommSemiring SetLike.GradeZero.instMonoid
  SetLike.GradeZero.instSemiring SetLike.GradeZero.instRing SetLike.GradeZero.instCommRing
  SetLike.GradeZero.instCommMonoid MulSemiringAction.toDistribMulAction AddQuantale.instAddLeftMono
  AddQuantale.instAddRightMono LieAdmissibleAlgebra.toModule RightPreLieAlgebra.toModule
  LeftPreLieAlgebra.toModule LieAlgebra.toModule LieRing.toAddCommGroup
  Action.FintypeCat.instMulActionObjFiniteOf NonarchimedeanRing.toIsTopologicalRing
  NonarchimedeanAddGroup.toIsTopologicalAddGroup LieRinehartAlgebra.toIsScalarTower
  GroupConeClass.toSubmonoidClass  
  instNontrivialOfCharZero MeasureTheory.instSFiniteOfCountable
  CategoryTheory.Limits.instHasProductsOfShapeOfHasCountableProductsOfCountable
  CategoryTheory.Limits.instHasCoproductsOfShapeOfHasCountableCoproductsOfCountable
  Torsor.toMulAction GradedMonoid.GradeZero.smul Prod.distribMulAction Prod.instStarModule
  PerfectField.ofFinite littleWedderburn BooleanRing.toRing BooleanRing.toCommRing
  FunLike.toDecidableEq
  Module.free_of_finite_type_torsion_free' IsOrderedCancelAddMonoid.toIsCancelAdd
  instIsLeftCancelAddOfAddLeftReflectLE instSMulZeroClass NonUnitalAlgSemiHomClass.toMulHomClass
  NonUnitalAlgSemiHomClass.toDistribMulActionSemiHomClass CoalgHomClass.toSemilinearMapClass
  RingHomClass.toLinearMapClassNNRat RingHomClass.toLinearMapClassRat
  SemilinearMapClass.toAddHomClass CentroidHomClass.toAddMonoidHomClass BialgHomClass.toAlgHomClass
  MonoidWithZeroHomClass.toZeroHomClass Function.locallyCompactSpace IsAlgClosure.isAlgebraic
  IsPurelyInseparable.normal Quantale.instMulRightMono Quantale.instMulLeftMono
  NonUnitalNonAssocRing.toAddCommGroup CategoryTheory.CountableCategory.countableObj
  CStarAlgebra.instPosPart AddCommMonoidWithOne.toAddCommMonoid BialgHomClass.toMonoidHomClass
  ProperSMul.toContinuousSMul LieAdmissibleRing.toNonUnitalNonAssocRing
  IsValuativeTopology.instIsTopologicalAddGroup SemilinearIsometryClass.toSemilinearMapClass
  AlexandrovDiscrete.toLocallyCompactSpace Valuation.HasExtension.instIsScalarTower_valuationSubring
  OreLocalization.instDistribMulActionOfIsScalarTower Pi.starRing'
  CompletePartialOrder.toPartialOrder Valued.toUniformSpace TotallySeparatedSpace.t2Space
  Lean.Grind.OrderedRing.instIsCharPOfNatNatOfLawfulOrderLT Prod.continuousSMul Prod.isCentralScalar
  Prod.distribSMul Prod.smulZeroClass Prod.continuousConstSMul
  IsSemitopologicalSemiring.toContinuousAdd IsSemitopologicalSemiring.toSeparatelyContinuousMul
  CategoryTheory.Limits.hasColimitsOfShape_discrete Algebra.IsAlgebraic.isIntegral
attribute [instance 1100] MonoidHomClass.toMulHomClass RingHomClass.toAddMonoidHomClass
attribute [instance 900] DivisionRing.toRing AddMonoidWithOne.toAddMonoid AddGroupWithOne.toAddGroup
attribute [instance high] Pi.locallyCompactSpace_of_finite Pi.borelSpace
  AddEquivClass.instAddMonoidHomClass secondCountableTopologyEither_of_left
instance instSecondCountableTopologyComplex_solutions : SecondCountableTopology ℂ := inferInstance
instance instBorelSpaceForallComplexOfFintype_solutions {n} [Fintype n] : BorelSpace (n → ℂ) := inferInstance
instance instSecondCountableTopologyForallComplexOfFintype_solutions {n} [Fintype n] : SecondCountableTopology (n → ℂ) := inferInstance
instance instIsCharPMatrixRingChar_solutions {n R} [Ring R] [Fintype n] [DecidableEq n] :
  Lean.Grind.IsCharP (Matrix n n R) (ringChar (Matrix n n R)) := inferInstance
variable {G A M} [Group G] (H : Subgroup G) [Semiring A] [AddCommMonoid M] [Module A M]
/-- The type of elements of a submodule S of a module M over a semiring A. -/
abbrev SubmoduleElem (S : Submodule A M) := ↥S
instance instCoeSortSubmoduleType_solutions : CoeSort (Submodule A M) (Type _) := ⟨SubmoduleElem⟩
@[to_additive] instance instMulOneClassSubtypeMemSubgroup_solutions : MulOneClass H := inferInstance
@[to_additive] instance instMonoidSubtypeMemSubgroup_solutions : Monoid H := inferInstance
@[to_additive] instance instDivisionMonoidSubtypeMemSubgroup_solutions : DivisionMonoid H := inferInstance
-- Equality is classical: every proposition is decidable (by choice), and the instances that compute
-- equality on the types used as index sets rank below, so that each index set has one instance.
-- `open Calc` brings eight of these computing instances back.
attribute [instance low] Classical.propDecidable
attribute [instance 101] Classical.decEq
attribute [instance 20] instDecidableEqSum instDecidableEqProd instDecidableEqPUnit FinEnum.decEq
  instDecidableEqFin instDecidableEqSigma Sigma.instDecidableEqSigma Subtype.instDecidableEq
  instDecidableEqEmpty Fintype.decidablePiFintype LinearOrder.toDecidableEq ZMod.decidableEq
  Matrix.decidableEq
scoped[GRHPack.Calc] attribute [instance] instDecidableEqSum instDecidableEqProd instDecidableEqPUnit
  instDecidableEqFin Sigma.instDecidableEqSigma Subtype.instDecidableEq Fintype.decidablePiFintype
  ZMod.decidableEq
scoped[GRHPack.Fint] attribute [instance low] Fintype.ofFinite
-- erases these simp lemmas for every importer; the lemmas are only named in order to be erased
set_option warning.simp.varHead false in
attribute [simp ←, simp] Matrix.conjTranspose_eq_transpose_of_trivial MonoidHom.CompTriple.comp_eq
  LinearMap.identityMapOfZeroModuleIsZero LowerAdjoint.closure_le_closed_iff_le smul_left_cancel_iff
  PartialOrder.mkOfAddGroupCone_le_iff mul_cancel_left_mem_nonZeroDivisors IsAddKleinFour.card_four'
  MeasureTheory.lintegral_of_isEmpty PartialOrder.mkOfGroupCone_le_iff Nat.card_eq_zero_of_infinite
  IsRegular.smul_eq_zero_iff_right
  Unitary.star_mul_self_of_mem Representation.isTrivial_def inv_mul_cancel_of_invertible bot_eq_one'
  EmbeddingLike.map_eq_one_iff Submodule.smul_coe_torsionBy Valuation.IsUniformizer.val star_trivial
  SetLike.GradeZero.coe_ofNat Associates.coe_unit_eq_one inv_mul_cancel_comm_assoc nsmul_eq_zero_iff
  SetLike.GradeZero.coe_mul RingHomCompTriple.comp_eq Finset.Ioc_eq_empty_of_le Finset.univ_eq_empty
  IsRegular.smul_right_inj IsAddKleinFour.card_four RootPairing.indexNeg_neg BooleanRing.mul_add_mul
  Submodule.smul_mem_iff' IsKleinFour.card_four' Nat.sub_eq_zero_of_le IsUnit.inv_mul_cancel
  IsUnit.mul_inv_cancel GroupWithZero.dvd_iff Ring.inverse_non_unit ciSup_of_not_bddAbove tsum_empty
  inv_mul_cancel_comm mul_inv_cancel_comm Set.iInter_of_empty CharP.cast_eq_zero IsEmpty.exists_iff
  IsMin.finsetIio_eq Set.Icc_eq_empty RCLike.star_def map_one_eq_zero inf_of_le_right inf_of_le_left
  FunLike.coe_mul Nat.card_unique map_inv_eq_map map_neg_eq_map nhds_discrete smul_left_inj norm_map
  RKHS.coe_smul tsum_comp_neg Nat.sub_self conj_trivial bot_eq_zero'
attribute [simp] ZMod.natCast_self Finset.prod_mul_distrib Finset.sum_add_distrib
  MeasureTheory.integral_const_mul Matrix.mulVec_diagonal Matrix.mul_inv_rev
  MeasureTheory.integral_mul_const Ideal.map_span Complex.norm_exp Set.range_subset_iff
  Nat.factorial_ne_zero finrank_real_of_complex Subgroup.mem_subgroupOf Matrix.sub_mulVec
  Matrix.add_mulVec Matrix.blockTriangular_diagonal Matrix.mulVec_smul Matrix.smul_mulVec
  Module.finrank_pi_fintype Matrix.mulVec_add Pi.single_apply sub_eq_zero
  Subgroup.index_ne_zero_of_finite
-- directions of library equivalences, for dot notation; the adjoint of a matrix
open _root_.Function _root_.Function.Injective in
alias ⟨_, Function.Injective.of_ker⟩ := injective_iff_map_eq_zero
open _root_.Function _root_.Function.Bijective in
alias ⟨_, Function.Bijective.of_existsUnique⟩ := Function.bijective_iff_existsUnique
open _root_.IsCompact in
alias ⟨IsCompact.compactSpace, _⟩ := isCompact_iff_compactSpace
open _root_.Continuous in
alias ⟨_, Continuous.of_at⟩ := continuous_iff_continuousAt
open _root_.Filter _root_.Filter.Eventually in
alias ⟨_, Filter.Eventually.all⟩ := Filter.eventually_all
open _root_.CharP in
alias ⟨_, CharP.of_eq_zero⟩ := CharP.charP_iff_prime_eq_zero
open _root_.GRHPack.Matrix _root_.Matrix in lemma star_mulVec_dotProduct {m n} [Fintype m] [Fintype n] [StarRing A] (B : Matrix m
  n A) x y : star (B *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ Bᴴ *ᵥ y := by rw [star_mulVec, dotProduct_mulVec]
-- Mathlib states these lemmas with the computing instance; here they are for the classical one.
attribute [simp ←, simp] Matrix.fromBlocks_one
open _root_.GRHPack.Matrix _root_.Matrix _root_.Kronecker
variable {m n R : Type*}
@[simp] lemma diagonal_classical {i} [Zero R] d : @diagonal n R i _ d = diagonal d := by congr!
@[simp] lemma one_classical {i} [Zero R] [One R] :
  @OfNat.ofNat _ 1 (@One.toOfNat1 _ (@one n R i _ _)) = 1 := by congr!
@[simp] lemma fromBlocks_one' [Zero R] [One R] :
  fromBlocks 1 0 0 1 = (1 : Matrix (m ⊕ n) (m ⊕ n) R) := by simp [← ext_iff, one_apply]
variable [CommRing R] [Fintype m] [Fintype n] (A : Matrix m m R) (D : Matrix n n R)
@[simp] lemma det_classical {i} : @det m i _ R _ A = A.det := by congr
@[simp] lemma det_fromBlocks_zero₁₂' C : (fromBlocks A 0 C D).det = A.det * D.det := by
  convert A.det_fromBlocks_zero₁₂ ..
@[simp] lemma det_fromBlocks_zero₂₁' B : (fromBlocks A B 0 D).det = A.det * D.det := by
  convert A.det_fromBlocks_zero₂₁ ..
@[simp] lemma det_fromBlocks_one₁₁' (B : Matrix m n R) C : (fromBlocks 1 B C D).det =
  (D - C * B).det := by convert B.det_fromBlocks_one₁₁ ..
@[simp] lemma det_fromBlocks_one₂₂' (B : Matrix m n R) C : (fromBlocks A B C 1).det =
  (A - B * C).det := by convert A.det_fromBlocks_one₂₂ ..
@[simp] lemma charpoly_fromBlocks_zero₂₁' B : (fromBlocks A B 0 D).charpoly =
  A.charpoly * D.charpoly := by convert A.charpoly_fromBlocks_zero₂₁ ..
lemma inv_fromBlocks_zero₂₁_of_isUnit_iff' B (h : IsUnit A ↔ IsUnit D) : (fromBlocks A B 0 D)⁻¹ =
  fromBlocks A⁻¹ (-(A⁻¹ * B * D⁻¹)) 0 D⁻¹ := by convert A.inv_fromBlocks_zero₂₁_of_isUnit_iff B D h
lemma det_kronecker' : (A ⊗ₖ D).det = A.det ^ Fintype.card n * D.det ^ Fintype.card m := by
  convert A.det_kronecker D
lemma twoBlockTriangular_det₀ p [DecidablePred p] (h : ∀ i, ¬p i → ∀ j, p j → A i j = 0) :
    A.det = (A.toSquareBlockProp p).det * (A.toSquareBlockProp (¬p ·)).det := by
  convert A.twoBlockTriangular_det p h
variable {A D}
@[simp] lemma isUnit_fromBlocks_zero₂₁' {B} : IsUnit (fromBlocks A B 0 D) ↔ IsUnit A ∧ IsUnit D :=
  by convert Matrix.isUnit_fromBlocks_zero₂₁
@[simp] lemma isUnit_fromBlocks_zero₁₂' {C} : IsUnit (fromBlocks A 0 C D) ↔ IsUnit A ∧ IsUnit D :=
  by convert Matrix.isUnit_fromBlocks_zero₁₂
variable {k : ℕ} (A : Matrix (Fin k.succ) (Fin k.succ) R)
lemma det_succ_row' i : A.det = ∑ j, (-1) ^ (i.1 + j.1) * A i j *
  (A.submatrix i.succAbove j.succAbove).det := by convert A.det_succ_row i
lemma det_succ_column' j : A.det = ∑ i, (-1) ^ (i.1 + j.1) * A i j *
  (A.submatrix i.succAbove j.succAbove).det := by convert A.det_succ_column j
lemma det_succ_row_zero' : A.det = ∑ j, (-1) ^ j.1 * A 0 j *
  (A.submatrix .succ j.succAbove).det := by convert A.det_succ_row_zero
lemma det_succ_column_zero' : A.det = ∑ i, (-1) ^ i.1 * A i 0 *
  (A.submatrix i.succAbove .succ).det := by convert A.det_succ_column_zero
lemma adjugate_fin_succ_eq_det_submatrix' i j : A.adjugate i j = (-1) ^ (j.1 + i) * (A.submatrix
  j.succAbove i.succAbove).det := by convert A.adjugate_fin_succ_eq_det_submatrix ..
lemma det_vandermonde_ne_zero_iff' [IsDomain R] {v : Fin k → R} : (vandermonde v).det ≠ 0 ↔
  v.Injective := by convert Matrix.det_vandermonde_ne_zero_iff (v := v)

end GRHPack


