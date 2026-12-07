-- Prove2me | Definitions.hex_b7.hex_ce.Def_WeilConjectures_CurveTrace_PerfectFrobeniusDual
-- name    : WeilConjectures_CurveTrace_PerfectFrobeniusDual
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:23:22.93323+00:00
-- url     : https://prove2.me/theorems/b7ce1cb3-4dc5-5e83-b2f9-7a6e32f46fde
-- title:
--   For a finite group, the dual over the group algebra is isomorphic to the dual over the coefficient ring
-- statement:
--   Let $k$ be a commutative ring, $G$ a finite group, $\Lambda=k[G]$ and $Q$ a $\Lambda$-module.
--
--   - `TensorHom.regularHomEquiv`: a bijection $\operatorname{Hom}_\Lambda(Q,\Lambda)\simeq\operatorname{Hom}_k(Q,k)$; `regularHomEquiv_apply`: it sends $f$ to $q\mapsto$ (coefficient of $1\in G$ in $f(q)$).
--   - `TensorHom.regularHomLinearEquiv`: the same bijection as a $k$-linear isomorphism.
--   - `TensorHom.dualFrobeniusEquiv`: the resulting $k$-linear isomorphism between the dual object `dualObject k G Q` and $\operatorname{Hom}_k(Q,k)$; `dualFrobeniusEquiv_apply` gives the same formula.
--   - `TensorHom.dualFrobeniusEquiv_group_action`: under this isomorphism, the action of $g\in G$ on the dual object corresponds to precomposition with the action of $g^{-1}$ on $Q$.
--
--   **Formalization Note.** $k$, $G$ are in `Type`, $Q$ in universe $0$. The bijection uses the isomorphism between $\Lambda$ and the coextension of $k$ (`GroupAlgebra.frobeniusIso`).
-- source:
--   Auxiliary statement of this formalization (standard algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Group.Equiv.Opposite
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.Equiv.Opposite
import Mathlib.Algebra.Module.Opposite
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.MonoidAlgebra.Opposite
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.Finiteness.Projective
import Definitions.hex_30.hex_6a.Def_WeilConjectures_CurveTrace_PerfectCanonicalDual
import Definitions.hex_93.hex_e3.Def_WeilConjectures_CurveTrace_PerfectCoeff
import Definitions.hex_be.hex_5f.Def_WeilConjectures_CurveTrace_PerfectGroupAlgebraInjective
import Definitions.hex_81.hex_38.Def_WeilConjectures_CurveTrace_PerfectGroupRingOpposite
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.TensorHom.coeffModule
attribute [local instance] WeilConjectures.CurveTrace.TensorHom.coeffTower

noncomputable section

open CategoryTheory

namespace WeilConjectures.CurveTrace.TensorHom

variable (k : Type) [CommRing k] (G : Type) [Group G] [Finite G]
  (Q : ModuleCat.{0} (WeilConjectures.CurveTrace.TensorHom.algebra k G))

attribute [local instance] WeilConjectures.CurveTrace.TensorHom.coeffModule WeilConjectures.CurveTrace.TensorHom.coeffTower

def _root_.WeilConjectures.CurveTrace.TensorHom.regularHomEquiv : (Q →ₗ[WeilConjectures.CurveTrace.TensorHom.algebra k G] WeilConjectures.CurveTrace.TensorHom.algebra k G) ≃ (Q →ₗ[k] k) :=
  (ModuleCat.homAddEquiv (M := Q) (N := ModuleCat.of (WeilConjectures.CurveTrace.TensorHom.algebra k G) (WeilConjectures.CurveTrace.TensorHom.algebra k G))).symm.toEquiv |>.trans
    ((Iso.homCongr (Iso.refl Q) (WeilConjectures.CurveTrace.GroupAlgebra.frobeniusIso k G)).trans
      (((ModuleCat.restrictCoextendScalarsAdj (algebraMap k (WeilConjectures.CurveTrace.TensorHom.algebra k G))).homEquiv Q
        (ModuleCat.of k k)).symm.trans
          (ModuleCat.homAddEquiv
            (M := (ModuleCat.restrictScalars (algebraMap k (WeilConjectures.CurveTrace.TensorHom.algebra k G))).obj Q)
            (N := ModuleCat.of k k)).toEquiv))

theorem _root_.WeilConjectures.CurveTrace.TensorHom.regularHomEquiv_apply (f : Q →ₗ[WeilConjectures.CurveTrace.TensorHom.algebra k G] WeilConjectures.CurveTrace.TensorHom.algebra k G) (q : Q) :
    WeilConjectures.CurveTrace.TensorHom.regularHomEquiv k G Q f q = (f q).coeff 1 := by
  change ((1 : WeilConjectures.CurveTrace.TensorHom.algebra k G) * f q).coeff 1 = (f q).coeff 1
  rw [one_mul]

def _root_.WeilConjectures.CurveTrace.TensorHom.regularHomLinearEquiv : (Q →ₗ[WeilConjectures.CurveTrace.TensorHom.algebra k G] WeilConjectures.CurveTrace.TensorHom.algebra k G) ≃ₗ[k] (Q →ₗ[k] k) :=
  { WeilConjectures.CurveTrace.TensorHom.regularHomEquiv k G Q with
    map_add' := fun f g => by
      apply LinearMap.ext
      intro q
      change WeilConjectures.CurveTrace.TensorHom.regularHomEquiv k G Q (f + g) q = WeilConjectures.CurveTrace.TensorHom.regularHomEquiv k G Q f q + WeilConjectures.CurveTrace.TensorHom.regularHomEquiv k G Q g q
      rw [WeilConjectures.CurveTrace.TensorHom.regularHomEquiv_apply, WeilConjectures.CurveTrace.TensorHom.regularHomEquiv_apply, WeilConjectures.CurveTrace.TensorHom.regularHomEquiv_apply]
      exact congrArg (fun z : G →₀ k => z 1) (MonoidAlgebra.coeff_add (f q) (g q))
    map_smul' := fun r f => by
      apply LinearMap.ext
      intro q
      change WeilConjectures.CurveTrace.TensorHom.regularHomEquiv k G Q (r • f) q = r • WeilConjectures.CurveTrace.TensorHom.regularHomEquiv k G Q f q
      rw [WeilConjectures.CurveTrace.TensorHom.regularHomEquiv_apply, WeilConjectures.CurveTrace.TensorHom.regularHomEquiv_apply]
      change (r • f q).coeff 1 = r • (f q).coeff 1
      simp }

def _root_.WeilConjectures.CurveTrace.TensorHom.dualFrobeniusEquiv : WeilConjectures.CurveTrace.TensorHom.dualObject k G Q ≃ₗ[k] (Q →ₗ[k] k) :=
  (WeilConjectures.CurveTrace.TensorHom.dualCoeffEquiv k G Q).trans (WeilConjectures.CurveTrace.TensorHom.regularHomLinearEquiv k G Q)

theorem _root_.WeilConjectures.CurveTrace.TensorHom.dualFrobeniusEquiv_apply (f : WeilConjectures.CurveTrace.TensorHom.dualObject k G Q) (q : Q) :
    WeilConjectures.CurveTrace.TensorHom.dualFrobeniusEquiv k G Q f q = (WeilConjectures.CurveTrace.TensorHom.dualMap k G Q f q).coeff 1 := by
  exact WeilConjectures.CurveTrace.TensorHom.regularHomEquiv_apply k G Q (WeilConjectures.CurveTrace.TensorHom.dualMap k G Q f) q

theorem _root_.WeilConjectures.CurveTrace.TensorHom.dualFrobeniusEquiv_group_action (g : G) (f : WeilConjectures.CurveTrace.TensorHom.dualObject k G Q) (q : Q) :
    WeilConjectures.CurveTrace.TensorHom.dualFrobeniusEquiv k G Q ((MonoidAlgebra.single g 1 : WeilConjectures.CurveTrace.TensorHom.algebra k G) • f) q =
      WeilConjectures.CurveTrace.TensorHom.dualFrobeniusEquiv k G Q f ((MonoidAlgebra.single g⁻¹ 1 : WeilConjectures.CurveTrace.TensorHom.algebra k G) • q) := by
  rw [WeilConjectures.CurveTrace.TensorHom.dualFrobeniusEquiv_apply, WeilConjectures.CurveTrace.TensorHom.dualFrobeniusEquiv_apply, WeilConjectures.CurveTrace.TensorHom.dual_apply_smul,
    WeilConjectures.CurveTrace.GroupRingOpposite.antipode_single, (WeilConjectures.CurveTrace.TensorHom.dualMap k G Q f).map_smul]
  change (WeilConjectures.CurveTrace.TensorHom.dualMap k G Q f q * MonoidAlgebra.single g⁻¹ 1).coeff 1 =
    (MonoidAlgebra.single g⁻¹ 1 * WeilConjectures.CurveTrace.TensorHom.dualMap k G Q f q).coeff 1
  exact WeilConjectures.CurveTrace.coeff_one_mul_comm _ _

end WeilConjectures.CurveTrace.TensorHom

end


