-- Prove2me | Definitions.hex_fb.hex_65.Def_WeilConjectures_CurveTrace_PerfectTensorHomInverse
-- name    : WeilConjectures_CurveTrace_PerfectTensorHomInverse
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:48:29.203483+00:00
-- url     : https://prove2.me/theorems/fb6561dc-d892-5cd5-9b0c-752330952c59
-- title:
--   For $P$ finite projective over a group algebra $\Lambda$, the evaluation map $P\otimes_\Lambda\operatorname{Hom}_\Lambda(Q,\Lambda)\to\operatorname{Hom}_\Lambda(Q,P)$ is an isomorphism
-- statement:
--   Let $k$ be a commutative ring, $G$ a group, $\Lambda=k[G]$, and $Q$, $P$ two $\Lambda$-modules. Write $P^{\mathrm r}$ for $P$ as a right $\Lambda$-module through the antipode, $Q^\vee$ for `TensorHom.dualObject`, that is $\operatorname{Hom}_\Lambda(Q,\Lambda)$ as a left $\Lambda$-module, $P^{\mathrm r}\otimes_\Lambda Q^\vee$ for `Balanced.Tensor`, and $\mathrm{ev}$ for the $k$-linear map `tensorEvaluation` from $P^{\mathrm r}\otimes_\Lambda Q^\vee$ to $\operatorname{Hom}_\Lambda(Q,P)$, sending $p\otimes f$ to $q\mapsto f(q)\cdot p$. A dual basis $b$ of $P$ indexed by a finite type $\iota$ (`DualBasis`) consists of elements $e_i\in P$ and $\Lambda$-linear maps $c_i\colon P\to\Lambda$ with $p=\sum_ic_i(p)\,e_i$ for all $p$.
--
--   - `TensorHom.postcompose`: for a $\Lambda$-linear map $\varphi\colon P\to\Lambda$, the $k$-linear map $u\mapsto\varphi\circ u$ from $\operatorname{Hom}_\Lambda(Q,P)$ to $\operatorname{Hom}_\Lambda(Q,\Lambda)$.
--
--   In the following declarations a dual basis $b$ of $P$ is given.
--
--   - `TensorHom.fromHom`: the $k$-linear map from $\operatorname{Hom}_\Lambda(Q,P)$ to $P^{\mathrm r}\otimes_\Lambda Q^\vee$ sending $u$ to $\sum_ie_i\otimes(c_i\circ u)$; `TensorHom.fromHom_apply` states this formula.
--   - `TensorHom.evaluation_fromHom`: $\mathrm{ev}(\texttt{fromHom}(u))=u$.
--   - `TensorHom.coordinateScalar`: for $p\in P^{\mathrm r}$ and $i$, the element of $\Lambda$ whose image under the antipode is $c_i(p)$; `TensorHom.antipode_coordinate` states this property.
--   - `TensorHom.coordinate_dual`: the element of $Q^\vee$ corresponding to $c_i\circ\mathrm{ev}(p\otimes f)$ is `coordinateScalar` of $(p,i)$ times $f$.
--   - `TensorHom.sum_right_coordinates`: $p$ is the sum over $i$ of $e_i$ acted on from the right by `coordinateScalar` of $(p,i)$.
--   - `TensorHom.fromHom_evaluation_mk`, `TensorHom.fromHom_evaluation`: `fromHom` applied to $\mathrm{ev}(z)$ is $z$, for $z=p\otimes f$ and for every $z$.
--   - `TensorHom.tensorHomEquiv`: the $k$-linear isomorphism between $P^{\mathrm r}\otimes_\Lambda Q^\vee$ and $\operatorname{Hom}_\Lambda(Q,P)$ with direct map $\mathrm{ev}$ and inverse `fromHom`.
--   - `TensorHom.finiteProjectiveTensorHomEquiv`: if $P$ is a finite projective $\Lambda$-module, the isomorphism `tensorHomEquiv` for a chosen dual basis of $P$ (`SomeDualBasis.ofFiniteProjective`).
--
--   **Formalization Note.** $k$ and $G$ are in `Type`; $Q$ is in universe $0$ and $P$ in universe $1$; the index type of the dual basis is universe polymorphic. No hypothesis on $Q$ is made.
-- source:
--   Auxiliary statement of this formalization (standard algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Group.Equiv.Opposite
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Module.Equiv.Opposite
import Mathlib.Algebra.Module.Opposite
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Opposite
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.Finiteness.Projective
import Definitions.hex_b6.hex_d6.Def_WeilConjectures_CurveTrace_PerfectBalanced
import Definitions.hex_48.hex_c5.Def_WeilConjectures_CurveTrace_PerfectBalancedComplex
import Definitions.hex_30.hex_6a.Def_WeilConjectures_CurveTrace_PerfectCanonicalDual
import Definitions.hex_81.hex_38.Def_WeilConjectures_CurveTrace_PerfectGroupRingOpposite
import Definitions.hex_1e.hex_61.Def_WeilConjectures_CurveTrace_PerfectTensorHomEvaluation
import Definitions.hex_46.hex_81.Def_WeilConjectures_CurveTrace_PerfectTrace
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.Balanced.coeffModule
attribute [local instance] WeilConjectures.CurveTrace.Balanced.coeffTower
attribute [local instance] WeilConjectures.CurveTrace.TensorHom.coeffModule
attribute [local instance] WeilConjectures.CurveTrace.TensorHom.coeffTower

noncomputable section

open CategoryTheory MulOpposite

open scoped BigOperators

namespace WeilConjectures.CurveTrace.TensorHom

variable (k : Type) [CommRing k] (G : Type) [Group G]
  (Q : ModuleCat.{0} (WeilConjectures.CurveTrace.TensorHom.algebra k G)) (P : ModuleCat.{1} (WeilConjectures.CurveTrace.TensorHom.algebra k G))

attribute [local instance] WeilConjectures.CurveTrace.TensorHom.coeffModule WeilConjectures.CurveTrace.TensorHom.coeffTower WeilConjectures.CurveTrace.Balanced.coeffModule WeilConjectures.CurveTrace.Balanced.coeffTower

def _root_.WeilConjectures.CurveTrace.TensorHom.postcompose (φ : P →ₗ[WeilConjectures.CurveTrace.TensorHom.algebra k G] WeilConjectures.CurveTrace.TensorHom.algebra k G) :
    (Q →ₗ[WeilConjectures.CurveTrace.TensorHom.algebra k G] P) →ₗ[k] (Q →ₗ[WeilConjectures.CurveTrace.TensorHom.algebra k G] WeilConjectures.CurveTrace.TensorHom.algebra k G) where
  toFun u := φ.comp u
  map_add' u v := by apply LinearMap.ext; intro q; exact φ.map_add _ _
  map_smul' r u := by apply LinearMap.ext; intro q; exact (φ.restrictScalars k).map_smul r (u q)

variable {ι : Type*} [Fintype ι] (b : WeilConjectures.CurveTrace.DualBasis ι (R := WeilConjectures.CurveTrace.TensorHom.algebra k G) (M := P))

def _root_.WeilConjectures.CurveTrace.TensorHom.fromHom : (Q →ₗ[WeilConjectures.CurveTrace.TensorHom.algebra k G] P) →ₗ[k]
    WeilConjectures.CurveTrace.Balanced.Tensor k (WeilConjectures.CurveTrace.TensorHom.algebra k G) ((WeilConjectures.CurveTrace.GroupRingOpposite.rightFunctor k G).obj P) (WeilConjectures.CurveTrace.TensorHom.dualObject k G Q) :=
  ∑ i, (WeilConjectures.CurveTrace.Balanced.mk k (WeilConjectures.CurveTrace.TensorHom.algebra k G) _ _ (WeilConjectures.CurveTrace.TensorHom.rightCoeffEquiv k G P (b.base i))).comp
    ((WeilConjectures.CurveTrace.TensorHom.dualCoeffEquiv k G Q).symm.toLinearMap.comp (WeilConjectures.CurveTrace.TensorHom.postcompose k G Q P (b.coord i)))

theorem _root_.WeilConjectures.CurveTrace.TensorHom.fromHom_apply (u : Q →ₗ[WeilConjectures.CurveTrace.TensorHom.algebra k G] P) :
    WeilConjectures.CurveTrace.TensorHom.fromHom k G Q P b u =
      ∑ i, WeilConjectures.CurveTrace.Balanced.mk k (WeilConjectures.CurveTrace.TensorHom.algebra k G) _ _ (WeilConjectures.CurveTrace.TensorHom.rightCoeffEquiv k G P (b.base i))
        ((WeilConjectures.CurveTrace.TensorHom.dualCoeffEquiv k G Q).symm ((b.coord i).comp u)) := by
  simp only [WeilConjectures.CurveTrace.TensorHom.fromHom, LinearMap.sum_apply, LinearMap.comp_apply, WeilConjectures.CurveTrace.TensorHom.postcompose]
  rfl

theorem _root_.WeilConjectures.CurveTrace.TensorHom.evaluation_fromHom (u : Q →ₗ[WeilConjectures.CurveTrace.TensorHom.algebra k G] P) :
    WeilConjectures.CurveTrace.TensorHom.tensorEvaluation k G Q P (WeilConjectures.CurveTrace.TensorHom.fromHom k G Q P b u) = u := by
  rw [WeilConjectures.CurveTrace.TensorHom.fromHom_apply, map_sum]
  apply LinearMap.ext
  intro q
  simp only [LinearMap.sum_apply, WeilConjectures.CurveTrace.TensorHom.tensorEvaluation_mk]
  change (∑ i, b.coord i (u q) • b.base i) = u q
  exact (b.sum_coord (u q)).symm

def _root_.WeilConjectures.CurveTrace.TensorHom.coordinateScalar (p : (WeilConjectures.CurveTrace.GroupRingOpposite.rightFunctor k G).obj P) (i : ι) : WeilConjectures.CurveTrace.TensorHom.algebra k G :=
  ((WeilConjectures.CurveTrace.GroupRingOpposite.antipode k G).symm (b.coord i (show P from p))).unop

@[simp] theorem _root_.WeilConjectures.CurveTrace.TensorHom.antipode_coordinate (p : (WeilConjectures.CurveTrace.GroupRingOpposite.rightFunctor k G).obj P) (i : ι) :
    WeilConjectures.CurveTrace.GroupRingOpposite.antipode k G (op (WeilConjectures.CurveTrace.TensorHom.coordinateScalar k G P b p i)) =
      b.coord i (show P from p) := (WeilConjectures.CurveTrace.GroupRingOpposite.antipode k G).apply_symm_apply _

theorem _root_.WeilConjectures.CurveTrace.TensorHom.coordinate_dual (p : (WeilConjectures.CurveTrace.GroupRingOpposite.rightFunctor k G).obj P)
    (f : WeilConjectures.CurveTrace.TensorHom.dualObject k G Q) (i : ι) :
    (WeilConjectures.CurveTrace.TensorHom.dualCoeffEquiv k G Q).symm ((b.coord i).comp
      (WeilConjectures.CurveTrace.TensorHom.tensorEvaluation k G Q P (WeilConjectures.CurveTrace.Balanced.mk k (WeilConjectures.CurveTrace.TensorHom.algebra k G) _ _ p f))) =
        WeilConjectures.CurveTrace.TensorHom.coordinateScalar k G P b p i • f := by
  apply (WeilConjectures.CurveTrace.TensorHom.dualCoeffEquiv k G Q).injective
  apply LinearMap.ext
  intro q
  change b.coord i (WeilConjectures.CurveTrace.TensorHom.dualMap k G Q f q • (show P from p)) =
    WeilConjectures.CurveTrace.TensorHom.dualMap k G Q (WeilConjectures.CurveTrace.TensorHom.coordinateScalar k G P b p i • f) q
  rw [WeilConjectures.CurveTrace.TensorHom.dual_apply_smul, WeilConjectures.CurveTrace.TensorHom.antipode_coordinate]
  exact (b.coord i).map_smul _ _

theorem _root_.WeilConjectures.CurveTrace.TensorHom.sum_right_coordinates (p : (WeilConjectures.CurveTrace.GroupRingOpposite.rightFunctor k G).obj P) :
    ∑ i, op (WeilConjectures.CurveTrace.TensorHom.coordinateScalar k G P b p i) • WeilConjectures.CurveTrace.TensorHom.rightCoeffEquiv k G P (b.base i) = p := by
  change (∑ i, WeilConjectures.CurveTrace.GroupRingOpposite.antipode k G (op (WeilConjectures.CurveTrace.TensorHom.coordinateScalar k G P b p i)) • b.base i) =
    (show P from p)
  simp only [WeilConjectures.CurveTrace.TensorHom.antipode_coordinate]
  exact (b.sum_coord (show P from p)).symm

theorem _root_.WeilConjectures.CurveTrace.TensorHom.fromHom_evaluation_mk (p : (WeilConjectures.CurveTrace.GroupRingOpposite.rightFunctor k G).obj P)
    (f : WeilConjectures.CurveTrace.TensorHom.dualObject k G Q) :
    WeilConjectures.CurveTrace.TensorHom.fromHom k G Q P b (WeilConjectures.CurveTrace.TensorHom.tensorEvaluation k G Q P (WeilConjectures.CurveTrace.Balanced.mk k (WeilConjectures.CurveTrace.TensorHom.algebra k G) _ _ p f)) =
      WeilConjectures.CurveTrace.Balanced.mk k (WeilConjectures.CurveTrace.TensorHom.algebra k G) _ _ p f := by
  rw [WeilConjectures.CurveTrace.TensorHom.fromHom_apply]
  simp_rw [WeilConjectures.CurveTrace.TensorHom.coordinate_dual]
  calc
    (∑ i, WeilConjectures.CurveTrace.Balanced.mk k (WeilConjectures.CurveTrace.TensorHom.algebra k G) _ _ (WeilConjectures.CurveTrace.TensorHom.rightCoeffEquiv k G P (b.base i))
        (WeilConjectures.CurveTrace.TensorHom.coordinateScalar k G P b p i • f)) =
      ∑ i, WeilConjectures.CurveTrace.Balanced.mk k (WeilConjectures.CurveTrace.TensorHom.algebra k G) _ _
        (op (WeilConjectures.CurveTrace.TensorHom.coordinateScalar k G P b p i) • WeilConjectures.CurveTrace.TensorHom.rightCoeffEquiv k G P (b.base i)) f := by
          apply Finset.sum_congr rfl
          intro i _
          exact (WeilConjectures.CurveTrace.Balanced.mk_balance _ _ _).symm
    _ = WeilConjectures.CurveTrace.Balanced.mk k (WeilConjectures.CurveTrace.TensorHom.algebra k G) _ _
        (∑ i, op (WeilConjectures.CurveTrace.TensorHom.coordinateScalar k G P b p i) • WeilConjectures.CurveTrace.TensorHom.rightCoeffEquiv k G P (b.base i)) f := by
          rw [map_sum, LinearMap.sum_apply]
    _ = WeilConjectures.CurveTrace.Balanced.mk k (WeilConjectures.CurveTrace.TensorHom.algebra k G) _ _ p f := by rw [WeilConjectures.CurveTrace.TensorHom.sum_right_coordinates]

theorem _root_.WeilConjectures.CurveTrace.TensorHom.fromHom_evaluation
    (z : WeilConjectures.CurveTrace.Balanced.Tensor k (WeilConjectures.CurveTrace.TensorHom.algebra k G) ((WeilConjectures.CurveTrace.GroupRingOpposite.rightFunctor k G).obj P) (WeilConjectures.CurveTrace.TensorHom.dualObject k G Q)) :
    WeilConjectures.CurveTrace.TensorHom.fromHom k G Q P b (WeilConjectures.CurveTrace.TensorHom.tensorEvaluation k G Q P z) = z := by
  obtain ⟨t, rfl⟩ := (WeilConjectures.CurveTrace.Balanced.relations k (WeilConjectures.CurveTrace.TensorHom.algebra k G)
    ((WeilConjectures.CurveTrace.GroupRingOpposite.rightFunctor k G).obj P) (WeilConjectures.CurveTrace.TensorHom.dualObject k G Q)).mkQ_surjective z
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul p f => exact WeilConjectures.CurveTrace.TensorHom.fromHom_evaluation_mk k G Q P b p f
  | add x y hx hy => simpa only [map_add, hx, hy]

def _root_.WeilConjectures.CurveTrace.TensorHom.tensorHomEquiv :
    WeilConjectures.CurveTrace.Balanced.Tensor k (WeilConjectures.CurveTrace.TensorHom.algebra k G) ((WeilConjectures.CurveTrace.GroupRingOpposite.rightFunctor k G).obj P) (WeilConjectures.CurveTrace.TensorHom.dualObject k G Q) ≃ₗ[k]
      (Q →ₗ[WeilConjectures.CurveTrace.TensorHom.algebra k G] P) :=
  { WeilConjectures.CurveTrace.TensorHom.tensorEvaluation k G Q P with
    invFun := WeilConjectures.CurveTrace.TensorHom.fromHom k G Q P b
    left_inv := WeilConjectures.CurveTrace.TensorHom.fromHom_evaluation k G Q P b
    right_inv := WeilConjectures.CurveTrace.TensorHom.evaluation_fromHom k G Q P b }

def _root_.WeilConjectures.CurveTrace.TensorHom.finiteProjectiveTensorHomEquiv [Module.Finite (WeilConjectures.CurveTrace.TensorHom.algebra k G) P]
    [Module.Projective (WeilConjectures.CurveTrace.TensorHom.algebra k G) P] :
    WeilConjectures.CurveTrace.Balanced.Tensor k (WeilConjectures.CurveTrace.TensorHom.algebra k G) ((WeilConjectures.CurveTrace.GroupRingOpposite.rightFunctor k G).obj P) (WeilConjectures.CurveTrace.TensorHom.dualObject k G Q) ≃ₗ[k]
      (Q →ₗ[WeilConjectures.CurveTrace.TensorHom.algebra k G] P) :=
  WeilConjectures.CurveTrace.TensorHom.tensorHomEquiv k G Q P (WeilConjectures.CurveTrace.SomeDualBasis.ofFiniteProjective (R := WeilConjectures.CurveTrace.TensorHom.algebra k G) (M := P)).toDualBasis

end WeilConjectures.CurveTrace.TensorHom

end


