-- Prove2me | Definitions.hex_e4.hex_6f.Def_WeilConjectures_CurveTrace_PerfectBalancedCoefficientChange
-- name    : WeilConjectures_CurveTrace_PerfectBalancedCoefficientChange
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:18:13.756322+00:00
-- url     : https://prove2.me/theorems/e46f68e0-c5cc-57e3-b88f-9d970fb8d1c8
-- title:
--   Functoriality of the balanced tensor product in the left module
-- statement:
--   Let $k$ be a commutative ring, $A$ a $k$-algebra and $N$, $N'$ left $A$-modules. For a right $A$-module $P$, the balanced tensor product $P\otimes_AN$ is a $k$-module, functorial in $P$ (`Balanced.tensorFunctor`).
--
--   - `Balanced.coefficientChange`: for an $A$-linear map $f\colon N\to N'$, the natural transformation $P\otimes_AN\to P\otimes_AN'$ induced by $f$.
--   - `Balanced.coefficientChangeIso`: for an isomorphism $N\cong N'$, the induced natural isomorphism.
--   - `Balanced.complexCoefficientIso`: for a cochain complex $K$ of right $A$-modules, the induced isomorphism of complexes $K\otimes_AN\cong K\otimes_AN'$.
--
--   **Formalization Note.** $k$, $A$ are in `Type`, $N$, $N'$ in universe $0$ and the right modules in universe $1$. Two local instances give a left $A$-module its $k$-module structure. The file also declares the local instances `leftCoeff`, `leftTower`, not named above.
-- source:
--   Auxiliary statement of this formalization (standard algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Module.Equiv.Opposite
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.Finiteness.Projective
import Definitions.hex_b6.hex_d6.Def_WeilConjectures_CurveTrace_PerfectBalanced
import Definitions.hex_48.hex_c5.Def_WeilConjectures_CurveTrace_PerfectBalancedComplex
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.Balanced.coeffModule
attribute [local instance] WeilConjectures.CurveTrace.Balanced.coeffTower

noncomputable section

open CategoryTheory

namespace WeilConjectures.CurveTrace.Balanced

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable (k A : Type) [CommRing k] [Ring A] [Algebra k A]

local instance _root_.WeilConjectures.CurveTrace.Balanced.leftCoeff (N : ModuleCat.{0} A) : Module k N :=
  Module.compHom N (algebraMap k A)

local instance _root_.WeilConjectures.CurveTrace.Balanced.leftTower (N : ModuleCat.{0} A) : IsScalarTower k A N :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

attribute [local instance] WeilConjectures.CurveTrace.Balanced.coeffModule WeilConjectures.CurveTrace.Balanced.coeffTower

variable {N N' : ModuleCat.{0} A}

def _root_.WeilConjectures.CurveTrace.Balanced.coefficientChange (f : N ⟶ N') :
    WeilConjectures.CurveTrace.Balanced.tensorFunctor.{1} k A N ⟶ WeilConjectures.CurveTrace.Balanced.tensorFunctor.{1} k A N' where
  app P := ModuleCat.ofHom (WeilConjectures.CurveTrace.Balanced.map (LinearMap.id : P →ₗ[k] P) (f.hom.restrictScalars k)
    (fun _ _ => rfl) (fun a n => f.hom.map_smul a n))
  naturality P P' φ := by
    apply ModuleCat.hom_ext
    apply WeilConjectures.CurveTrace.Balanced.hom_ext
    intro p n
    rfl

def _root_.WeilConjectures.CurveTrace.Balanced.coefficientChangeIso (e : N ≅ N') : WeilConjectures.CurveTrace.Balanced.tensorFunctor.{1} k A N ≅ WeilConjectures.CurveTrace.Balanced.tensorFunctor.{1} k A N' :=
  NatIso.ofComponents (fun P =>
    { hom := (WeilConjectures.CurveTrace.Balanced.coefficientChange k A e.hom).app P
      inv := (WeilConjectures.CurveTrace.Balanced.coefficientChange k A e.inv).app P
      hom_inv_id := by
        apply ModuleCat.hom_ext
        apply WeilConjectures.CurveTrace.Balanced.hom_ext
        intro p n
        change WeilConjectures.CurveTrace.Balanced.mk k A P N p (e.inv (e.hom n)) = WeilConjectures.CurveTrace.Balanced.mk k A P N p n
        rw [Iso.hom_inv_id_apply]
      inv_hom_id := by
        apply ModuleCat.hom_ext
        apply WeilConjectures.CurveTrace.Balanced.hom_ext
        intro p n
        change WeilConjectures.CurveTrace.Balanced.mk k A P N' p (e.hom (e.inv n)) = WeilConjectures.CurveTrace.Balanced.mk k A P N' p n
        rw [Iso.inv_hom_id_apply] })
    (fun φ => (WeilConjectures.CurveTrace.Balanced.coefficientChange k A e.hom).naturality φ)

def _root_.WeilConjectures.CurveTrace.Balanced.complexCoefficientIso (e : N ≅ N') (K : CochainComplex (ModuleCat.{1} Aᵐᵒᵖ) ℤ) :
    WeilConjectures.CurveTrace.Balanced.tensorComplex k A N K ≅ WeilConjectures.CurveTrace.Balanced.tensorComplex k A N' K :=
  (NatIso.mapHomologicalComplex (WeilConjectures.CurveTrace.Balanced.coefficientChangeIso k A e) (ComplexShape.up ℤ)).app K

end WeilConjectures.CurveTrace.Balanced

end


