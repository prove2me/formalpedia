-- Prove2me | Definitions.hex_30.hex_6a.Def_WeilConjectures_CurveTrace_PerfectCanonicalDual
-- name    : WeilConjectures_CurveTrace_PerfectCanonicalDual
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:18:24.756512+00:00
-- url     : https://prove2.me/theorems/306ac413-8d0f-447c-a3ad-15df627a6c08
-- title:
--   The dual of a module over a group algebra, as a left module through the antipode
-- statement:
--   Let $k$ be a commutative ring, $G$ a group and $\Lambda=k[G]$. The antipode $g\mapsto g^{-1}$ extends to an isomorphism between $\Lambda$ and its opposite ring. Let $Q$ be a $\Lambda$-module.
--
--   - `TensorHom.algebra`: the group algebra $\Lambda$ (an abbreviation).
--   - `TensorHom.transposeAnti`: the ring isomorphism $\Lambda\cong\Lambda^{\mathrm{op}}$ induced by the antipode; `transposeAnti_algebraMap`: it is compatible with $k$.
--   - `TensorHom.dualObject`: the $\Lambda$-module $\operatorname{Hom}_\Lambda(Q,\Lambda)$, a right $\Lambda$-module turned into a left module through this isomorphism (an abbreviation).
--   - `TensorHom.dualMap`: the $\Lambda$-linear map $Q\to\Lambda$ underlying an element of the dual.
--   - `TensorHom.dual_apply_smul`: $(a\cdot f)(q)=f(q)\cdot S(a)$, where $S$ is the antipode; `dual_apply_coeff_smul`: $(r\cdot f)(q)=r\,f(q)$ for $r\in k$.
--   - `TensorHom.dualCoeffEquiv`: the $k$-linear identification of the dual object with $\operatorname{Hom}_\Lambda(Q,\Lambda)$.
--   - `TensorHom.rightCoeffEquiv`: for a $\Lambda$-module $P$, the $k$-linear identification of $P$ with the same module viewed as a right $\Lambda$-module through the antipode.
--
--   **Formalization Note.** $k$, $G$ are in `Type`; $Q$ is in universe $0$ and $P$ in universe $1$. Two local instances give a $\Lambda$-module its $k$-module structure. The file also declares the local instances `coeffModule`, `coeffTower`, not named above.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Definitions.hex_48.hex_c5.Def_WeilConjectures_CurveTrace_PerfectBalancedComplex
import Definitions.hex_81.hex_38.Def_WeilConjectures_CurveTrace_PerfectGroupRingOpposite
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.Balanced.coeffModule
attribute [local instance] WeilConjectures.CurveTrace.Balanced.coeffTower

noncomputable section

open CategoryTheory MulOpposite

namespace WeilConjectures.CurveTrace.TensorHom

universe v

variable (k : Type) [CommRing k] (G : Type) [Group G]

abbrev _root_.WeilConjectures.CurveTrace.TensorHom.algebra := MonoidAlgebra k G

def _root_.WeilConjectures.CurveTrace.TensorHom.transposeAnti : WeilConjectures.CurveTrace.TensorHom.algebra k G ≃+* (WeilConjectures.CurveTrace.TensorHom.algebra k G)ᵐᵒᵖ :=
  (RingEquiv.opOp (WeilConjectures.CurveTrace.TensorHom.algebra k G)).trans (RingEquiv.op (WeilConjectures.CurveTrace.GroupRingOpposite.antipode k G))

@[simp] theorem _root_.WeilConjectures.CurveTrace.TensorHom.transposeAnti_algebraMap (r : k) :
    WeilConjectures.CurveTrace.TensorHom.transposeAnti k G (algebraMap k (WeilConjectures.CurveTrace.TensorHom.algebra k G) r) = algebraMap k (WeilConjectures.CurveTrace.TensorHom.algebra k G)ᵐᵒᵖ r := by
  change op (WeilConjectures.CurveTrace.GroupRingOpposite.antipode k G (algebraMap k (WeilConjectures.CurveTrace.TensorHom.algebra k G)ᵐᵒᵖ r)) =
    op (algebraMap k (WeilConjectures.CurveTrace.TensorHom.algebra k G) r)
  rw [WeilConjectures.CurveTrace.GroupRingOpposite.antipode_algebraMap]

local instance _root_.WeilConjectures.CurveTrace.TensorHom.coeffModule (P : ModuleCat.{v} (WeilConjectures.CurveTrace.TensorHom.algebra k G)) : Module k P :=
  Module.compHom P (algebraMap k (WeilConjectures.CurveTrace.TensorHom.algebra k G))

local instance _root_.WeilConjectures.CurveTrace.TensorHom.coeffTower (P : ModuleCat.{v} (WeilConjectures.CurveTrace.TensorHom.algebra k G)) : IsScalarTower k (WeilConjectures.CurveTrace.TensorHom.algebra k G) P :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

variable (Q : ModuleCat.{0} (WeilConjectures.CurveTrace.TensorHom.algebra k G))

abbrev _root_.WeilConjectures.CurveTrace.TensorHom.dualObject : ModuleCat.{0} (WeilConjectures.CurveTrace.TensorHom.algebra k G) :=
  (ModuleCat.restrictScalars (WeilConjectures.CurveTrace.TensorHom.transposeAnti k G).toRingHom).obj
    (ModuleCat.of (WeilConjectures.CurveTrace.TensorHom.algebra k G)ᵐᵒᵖ (Q →ₗ[WeilConjectures.CurveTrace.TensorHom.algebra k G] WeilConjectures.CurveTrace.TensorHom.algebra k G))

def _root_.WeilConjectures.CurveTrace.TensorHom.dualMap (f : WeilConjectures.CurveTrace.TensorHom.dualObject k G Q) : Q →ₗ[WeilConjectures.CurveTrace.TensorHom.algebra k G] WeilConjectures.CurveTrace.TensorHom.algebra k G := f

@[simp] theorem _root_.WeilConjectures.CurveTrace.TensorHom.dual_apply_smul (a : WeilConjectures.CurveTrace.TensorHom.algebra k G) (f : WeilConjectures.CurveTrace.TensorHom.dualObject k G Q) (q : Q) :
    WeilConjectures.CurveTrace.TensorHom.dualMap k G Q (a • f) q = WeilConjectures.CurveTrace.TensorHom.dualMap k G Q f q * WeilConjectures.CurveTrace.GroupRingOpposite.antipode k G (op a) := rfl

theorem _root_.WeilConjectures.CurveTrace.TensorHom.dual_apply_coeff_smul (r : k) (f : WeilConjectures.CurveTrace.TensorHom.dualObject k G Q) (q : Q) :
    WeilConjectures.CurveTrace.TensorHom.dualMap k G Q (r • f) q = r • WeilConjectures.CurveTrace.TensorHom.dualMap k G Q f q := by
  change WeilConjectures.CurveTrace.TensorHom.dualMap k G Q f q * (WeilConjectures.CurveTrace.TensorHom.transposeAnti k G (algebraMap k (WeilConjectures.CurveTrace.TensorHom.algebra k G) r)).unop = r • WeilConjectures.CurveTrace.TensorHom.dualMap k G Q f q
  rw [WeilConjectures.CurveTrace.TensorHom.transposeAnti_algebraMap]
  rw [MulOpposite.algebraMap_apply, MulOpposite.unop_op, Algebra.smul_def]
  exact (Algebra.commutes r (WeilConjectures.CurveTrace.TensorHom.dualMap k G Q f q)).symm

def _root_.WeilConjectures.CurveTrace.TensorHom.dualCoeffEquiv : WeilConjectures.CurveTrace.TensorHom.dualObject k G Q ≃ₗ[k] (Q →ₗ[WeilConjectures.CurveTrace.TensorHom.algebra k G] WeilConjectures.CurveTrace.TensorHom.algebra k G) where
  toFun f := f
  invFun f := f
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r f := LinearMap.ext (fun q => WeilConjectures.CurveTrace.TensorHom.dual_apply_coeff_smul k G Q r f q)

variable (P : ModuleCat.{1} (WeilConjectures.CurveTrace.TensorHom.algebra k G))

attribute [local instance] WeilConjectures.CurveTrace.Balanced.coeffModule WeilConjectures.CurveTrace.Balanced.coeffTower

def _root_.WeilConjectures.CurveTrace.TensorHom.rightCoeffEquiv : P ≃ₗ[k] (WeilConjectures.CurveTrace.GroupRingOpposite.rightFunctor k G).obj P where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r x := by
    change algebraMap k (WeilConjectures.CurveTrace.TensorHom.algebra k G) r • x =
      WeilConjectures.CurveTrace.GroupRingOpposite.antipode k G (algebraMap k (WeilConjectures.CurveTrace.TensorHom.algebra k G)ᵐᵒᵖ r) • x
    rw [WeilConjectures.CurveTrace.GroupRingOpposite.antipode_algebraMap]

end WeilConjectures.CurveTrace.TensorHom

end


