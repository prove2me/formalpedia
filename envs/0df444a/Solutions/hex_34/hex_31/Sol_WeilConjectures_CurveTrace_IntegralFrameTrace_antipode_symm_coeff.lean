-- Prove2me | solution 1 for WeilConjectures.CurveTrace.IntegralFrameTrace.antipode_symm_coeff
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T14:24:28.894115+00:00
-- url     : https://prove2.me/submissions/759e5dd5-1817-401d-a9d9-636ba7cd694e

import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Group.Equiv.Opposite
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Module.Equiv.Opposite
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MonoidAlgebra.Opposite
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Finiteness.Projective
import Definitions.hex_81.hex_38.Def_WeilConjectures_CurveTrace_PerfectGroupRingOpposite
import Definitions.hex_20.hex_3d.Def_WeilConjectures_CurveTrace_PerfectParallelIntegralFrameAntipode
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.IntegralFrameTrace.antipodeRegularFinite
attribute [local instance] WeilConjectures.CurveTrace.IntegralFrameTrace.antipodeRegularFree

section

noncomputable section

open CategoryTheory MulOpposite

namespace WeilConjectures.CurveTrace.GroupRingOpposite

variable (R : Type) [CommRing R] (G : Type) [Group G]

@[simp] theorem _root_.WeilConjectures.CurveTrace.GroupRingOpposite.antipode_symm_single (g : G) (r : R) :
    (WeilConjectures.CurveTrace.GroupRingOpposite.antipode R G).symm (MonoidAlgebra.single g r) = op (MonoidAlgebra.single g⁻¹ r) := by
  apply (WeilConjectures.CurveTrace.GroupRingOpposite.antipode R G).injective
  rw [(WeilConjectures.CurveTrace.GroupRingOpposite.antipode R G).apply_symm_apply, WeilConjectures.CurveTrace.GroupRingOpposite.antipode_single, inv_inv]

end WeilConjectures.CurveTrace.GroupRingOpposite

end

end

section

noncomputable section

set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

open scoped BigOperators

namespace WeilConjectures.CurveTrace.IntegralFrameTrace

variable (k G : Type) [CommRing k] [Group G] [Fintype G]

omit [Fintype G] in
theorem _root_.solution (a : MonoidAlgebra k G) (g : G) :
    (MulOpposite.unop ((WeilConjectures.CurveTrace.GroupRingOpposite.antipode k G).symm a)).coeff g =
      a.coeff g⁻¹ := by
  classical
  let ev (h : G) : MonoidAlgebra k G →+ k :=
    { toFun := fun b => b.coeff h
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let inv : MonoidAlgebra k G →+ MonoidAlgebra k G :=
    MulOpposite.opAddEquiv.symm.toAddMonoidHom.comp
      (WeilConjectures.CurveTrace.GroupRingOpposite.antipode k G).symm.toAddMonoidHom
  have he : (ev g).comp inv = ev g⁻¹ := by
    apply MonoidAlgebra.addMonoidHom_ext
    intro h r
    change (MulOpposite.unop ((WeilConjectures.CurveTrace.GroupRingOpposite.antipode k G).symm
      (MonoidAlgebra.single h r))).coeff g = (MonoidAlgebra.single h r).coeff g⁻¹
    rw [WeilConjectures.CurveTrace.GroupRingOpposite.antipode_symm_single]
    simp only [MulOpposite.unop_op, MonoidAlgebra.coeff_single, Finsupp.single_apply,
      inv_eq_iff_eq_inv]
  exact DFunLike.congr_fun he a

end WeilConjectures.CurveTrace.IntegralFrameTrace

end

end
