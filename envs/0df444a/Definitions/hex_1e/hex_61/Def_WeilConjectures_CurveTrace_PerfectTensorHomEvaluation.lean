-- Prove2me | Definitions.hex_1e.hex_61.Def_WeilConjectures_CurveTrace_PerfectTensorHomEvaluation
-- name    : WeilConjectures_CurveTrace_PerfectTensorHomEvaluation
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:30:58.035065+00:00
-- url     : https://prove2.me/theorems/1e612dad-6c76-5747-854d-0ca2aac7b49b
-- title:
--   The evaluation map from $P\otimes_\Lambda\operatorname{Hom}_\Lambda(Q,\Lambda)$ to $\operatorname{Hom}_\Lambda(Q,P)$ for modules over a group algebra $\Lambda=k[G]$
-- statement:
--   Let $k$ be a commutative ring, $G$ a group, $\Lambda=k[G]$ (`TensorHom.algebra`), and $Q$, $P$ two $\Lambda$-modules. `GroupRingOpposite.rightFunctor` turns $P$ into a right $\Lambda$-module through the antipode, `TensorHom.dualObject` is $\operatorname{Hom}_\Lambda(Q,\Lambda)$ as a left $\Lambda$-module, `TensorHom.dualMap` gives the underlying $\Lambda$-linear map $Q\to\Lambda$ of an element of the dual, and `Balanced.Tensor` is the tensor product over $\Lambda$ of a right and a left module, defined as a quotient of the tensor product over $k$.
--
--   - `TensorHom.evaluation`: the $k$-bilinear map $P\to\operatorname{Hom}_\Lambda(Q,\Lambda)\to\operatorname{Hom}_\Lambda(Q,P)$ sending $(p,f)$ to $q\mapsto f(q)\cdot p$.
--   - `TensorHom.bilinear`: the same map, with source the right module attached to $P$ and the module `dualObject`; `TensorHom.bilinear_apply`: its value at $(p,f)$ sends $q$ to $f(q)\cdot p$.
--   - `TensorHom.bilinear_balance`: for $a\in\Lambda$, the values at $(p\cdot a,f)$ and at $(p,a\cdot f)$ are equal.
--   - `TensorHom.tensorEvaluation`: the induced $k$-linear map from the tensor product over $\Lambda$ of the right module attached to $P$ with `dualObject` to $\operatorname{Hom}_\Lambda(Q,P)$.
--   - `TensorHom.tensorEvaluation_mk`: its value on the class of $p\otimes f$ sends $q$ to $f(q)\cdot p$.
--
--   **Formalization Note.** $k$ and $G$ are in `Type`; $Q$ is in universe $0$ and $P$ in universe $1$. The file does not state that `tensorEvaluation` is bijective; no finiteness or projectivity hypothesis on $Q$ appears.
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
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.Balanced.coeffModule
attribute [local instance] WeilConjectures.CurveTrace.Balanced.coeffTower
attribute [local instance] WeilConjectures.CurveTrace.TensorHom.coeffModule
attribute [local instance] WeilConjectures.CurveTrace.TensorHom.coeffTower

noncomputable section

open CategoryTheory MulOpposite

namespace WeilConjectures.CurveTrace.TensorHom

variable (k : Type) [CommRing k] (G : Type) [Group G]
  (Q : ModuleCat.{0} (WeilConjectures.CurveTrace.TensorHom.algebra k G)) (P : ModuleCat.{1} (WeilConjectures.CurveTrace.TensorHom.algebra k G))

attribute [local instance] WeilConjectures.CurveTrace.TensorHom.coeffModule WeilConjectures.CurveTrace.TensorHom.coeffTower WeilConjectures.CurveTrace.Balanced.coeffModule WeilConjectures.CurveTrace.Balanced.coeffTower

def _root_.WeilConjectures.CurveTrace.TensorHom.evaluation : P →ₗ[k] (Q →ₗ[WeilConjectures.CurveTrace.TensorHom.algebra k G] WeilConjectures.CurveTrace.TensorHom.algebra k G) →ₗ[k] (Q →ₗ[WeilConjectures.CurveTrace.TensorHom.algebra k G] P) where
  toFun p :=
    { toFun f :=
        { toFun q := f q • p
          map_add' x y := by rw [map_add, add_smul]
          map_smul' a q := by
            change f (a • q) • p = a • (f q • p)
            rw [f.map_smul]
            exact mul_smul _ _ _ }
      map_add' f g := by apply LinearMap.ext; intro q; exact add_smul (f q) (g q) p
      map_smul' r f := by
        apply LinearMap.ext
        intro q
        change (r • f q) • p = r • (f q • p)
        exact smul_assoc _ _ _ }
  map_add' p p' := by
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro q
    exact smul_add _ _ _
  map_smul' r p := by
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro q
    exact smul_comm _ _ _

def _root_.WeilConjectures.CurveTrace.TensorHom.bilinear : ((WeilConjectures.CurveTrace.GroupRingOpposite.rightFunctor k G).obj P) →ₗ[k]
    WeilConjectures.CurveTrace.TensorHom.dualObject k G Q →ₗ[k] (Q →ₗ[WeilConjectures.CurveTrace.TensorHom.algebra k G] P) :=
  ((WeilConjectures.CurveTrace.TensorHom.evaluation k G Q P).comp (WeilConjectures.CurveTrace.TensorHom.rightCoeffEquiv k G P).symm.toLinearMap).compl₂
    (WeilConjectures.CurveTrace.TensorHom.dualCoeffEquiv k G Q).toLinearMap

@[simp] theorem _root_.WeilConjectures.CurveTrace.TensorHom.bilinear_apply (p : (WeilConjectures.CurveTrace.GroupRingOpposite.rightFunctor k G).obj P)
    (f : WeilConjectures.CurveTrace.TensorHom.dualObject k G Q) (q : Q) :
    WeilConjectures.CurveTrace.TensorHom.bilinear k G Q P p f q = WeilConjectures.CurveTrace.TensorHom.dualMap k G Q f q • (show P from p) := rfl

theorem _root_.WeilConjectures.CurveTrace.TensorHom.bilinear_balance (a : WeilConjectures.CurveTrace.TensorHom.algebra k G)
    (p : (WeilConjectures.CurveTrace.GroupRingOpposite.rightFunctor k G).obj P) (f : WeilConjectures.CurveTrace.TensorHom.dualObject k G Q) :
    WeilConjectures.CurveTrace.TensorHom.bilinear k G Q P (op a • p) f = WeilConjectures.CurveTrace.TensorHom.bilinear k G Q P p (a • f) := by
  apply LinearMap.ext
  intro q
  simp only [WeilConjectures.CurveTrace.TensorHom.bilinear_apply, WeilConjectures.CurveTrace.TensorHom.dual_apply_smul]
  change WeilConjectures.CurveTrace.TensorHom.dualMap k G Q f q • (WeilConjectures.CurveTrace.GroupRingOpposite.antipode k G (op a) • (show P from p)) =
    (WeilConjectures.CurveTrace.TensorHom.dualMap k G Q f q * WeilConjectures.CurveTrace.GroupRingOpposite.antipode k G (op a)) • (show P from p)
  exact (mul_smul _ _ _).symm

def _root_.WeilConjectures.CurveTrace.TensorHom.tensorEvaluation :
    WeilConjectures.CurveTrace.Balanced.Tensor k (WeilConjectures.CurveTrace.TensorHom.algebra k G) ((WeilConjectures.CurveTrace.GroupRingOpposite.rightFunctor k G).obj P) (WeilConjectures.CurveTrace.TensorHom.dualObject k G Q) →ₗ[k]
      (Q →ₗ[WeilConjectures.CurveTrace.TensorHom.algebra k G] P) :=
  WeilConjectures.CurveTrace.Balanced.lift (WeilConjectures.CurveTrace.TensorHom.bilinear k G Q P) (WeilConjectures.CurveTrace.TensorHom.bilinear_balance k G Q P)

@[simp] theorem _root_.WeilConjectures.CurveTrace.TensorHom.tensorEvaluation_mk (p : (WeilConjectures.CurveTrace.GroupRingOpposite.rightFunctor k G).obj P)
    (f : WeilConjectures.CurveTrace.TensorHom.dualObject k G Q) (q : Q) :
    WeilConjectures.CurveTrace.TensorHom.tensorEvaluation k G Q P (WeilConjectures.CurveTrace.Balanced.mk k (WeilConjectures.CurveTrace.TensorHom.algebra k G) _ _ p f) q =
      WeilConjectures.CurveTrace.TensorHom.dualMap k G Q f q • (show P from p) := rfl

end WeilConjectures.CurveTrace.TensorHom

end


