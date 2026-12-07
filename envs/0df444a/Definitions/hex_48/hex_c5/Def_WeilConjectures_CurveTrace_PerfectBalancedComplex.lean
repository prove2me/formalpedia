-- Prove2me | Definitions.hex_48.hex_c5.Def_WeilConjectures_CurveTrace_PerfectBalancedComplex
-- name    : WeilConjectures_CurveTrace_PerfectBalancedComplex
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:07:29.854774+00:00
-- url     : https://prove2.me/theorems/48c523b0-42e7-56c4-b502-ee564ed8e698
-- title:
--   The balanced tensor product with a fixed left module, as an additive functor on right modules and on complexes
-- statement:
--   Let $k$ be a commutative ring, $A$ a $k$-algebra and $N$ a left $A$-module, compatibly with $k$. Right $A$-modules are modules over $A^{\mathrm{op}}$.
--
--   - `Balanced.tensorFunctor`: the functor $M\mapsto M\otimes_AN$ from right $A$-modules to $k$-modules, using the balanced tensor product of this project.
--   - `Balanced.tensorFunctor_additive`: this functor is additive. Registered as an instance.
--   - `Balanced.tensorComplex`, `Balanced.tensorMap`: the functor applied degreewise to a cochain complex of right $A$-modules indexed by $\mathbb Z$, and to a morphism of such complexes.
--   - `Balanced.tensorComplex_finite`, `Balanced.tensorComplex_projective`: if the terms of $C$ are finite projective right $A$-modules and $N$ is finite projective over $k$, the terms of $C\otimes_AN$ are finite and projective $k$-modules. Registered as instances.
--
--   **Formalization Note.** $k$, $A$, $N$ are in `Type`. Two local instances give a right $A$-module its $k$-module structure through $k\to A^{\mathrm{op}}$. The file also declares the local instances `coeffModule`, `coeffTower`, not named above.
-- source:
--   Auxiliary statement of this formalization (standard homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Definitions.hex_87.hex_aa.Def_WeilConjectures_CurveTrace_PerfectBalancedProjective
set_option autoImplicit false

noncomputable section

open CategoryTheory

namespace WeilConjectures.CurveTrace.Balanced

variable (k A N : Type) [CommRing k] [Ring A] [Algebra k A]
  [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]

local instance _root_.WeilConjectures.CurveTrace.Balanced.coeffModule (M : ModuleCat Aᵐᵒᵖ) : Module k M :=
  Module.compHom M (algebraMap k Aᵐᵒᵖ)

local instance _root_.WeilConjectures.CurveTrace.Balanced.coeffTower (M : ModuleCat Aᵐᵒᵖ) : IsScalarTower k Aᵐᵒᵖ M :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl


def _root_.WeilConjectures.CurveTrace.Balanced.tensorFunctor : ModuleCat Aᵐᵒᵖ ⥤ ModuleCat k where
  obj M := ModuleCat.of k (WeilConjectures.CurveTrace.Balanced.Tensor k A M N)
  map f := ModuleCat.ofHom
    (WeilConjectures.CurveTrace.Balanced.map (f.hom.restrictScalars k) (LinearMap.id : N →ₗ[k] N)
      (fun a m => f.hom.map_smul (MulOpposite.op a) m) (fun _ _ => rfl))
  map_id M := by
    apply ModuleCat.hom_ext
    apply WeilConjectures.CurveTrace.Balanced.hom_ext
    intro m n
    rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply WeilConjectures.CurveTrace.Balanced.hom_ext
    intro m n
    rfl

instance _root_.WeilConjectures.CurveTrace.Balanced.tensorFunctor_additive : (WeilConjectures.CurveTrace.Balanced.tensorFunctor k A N).Additive where
  map_add := by
    intro X Y f g
    apply ModuleCat.hom_ext
    apply WeilConjectures.CurveTrace.Balanced.hom_ext
    intro m n
    change WeilConjectures.CurveTrace.Balanced.mk k A _ N (f.hom m + g.hom m) n =
      WeilConjectures.CurveTrace.Balanced.mk k A _ N (f.hom m) n + WeilConjectures.CurveTrace.Balanced.mk k A _ N (g.hom m) n
    simp only [map_add, LinearMap.add_apply]


def _root_.WeilConjectures.CurveTrace.Balanced.tensorComplex (C : CochainComplex (ModuleCat Aᵐᵒᵖ) ℤ) :
    CochainComplex (ModuleCat k) ℤ :=
  ((WeilConjectures.CurveTrace.Balanced.tensorFunctor k A N).mapHomologicalComplex (ComplexShape.up ℤ)).obj C


def _root_.WeilConjectures.CurveTrace.Balanced.tensorMap {C D : CochainComplex (ModuleCat Aᵐᵒᵖ) ℤ} (f : C ⟶ D) :
    WeilConjectures.CurveTrace.Balanced.tensorComplex k A N C ⟶ WeilConjectures.CurveTrace.Balanced.tensorComplex k A N D :=
  ((WeilConjectures.CurveTrace.Balanced.tensorFunctor k A N).mapHomologicalComplex (ComplexShape.up ℤ)).map f

instance _root_.WeilConjectures.CurveTrace.Balanced.tensorComplex_finite (C : CochainComplex (ModuleCat Aᵐᵒᵖ) ℤ)
    [∀ i, Module.Finite Aᵐᵒᵖ (C.X i)] [∀ i, Module.Projective Aᵐᵒᵖ (C.X i)]
    [Module.Finite k N] [Module.Projective k N] (i : ℤ) :
    Module.Finite k ((WeilConjectures.CurveTrace.Balanced.tensorComplex k A N C).X i) :=
  WeilConjectures.CurveTrace.Balanced.finite_tensor (M := C.X i)

instance _root_.WeilConjectures.CurveTrace.Balanced.tensorComplex_projective (C : CochainComplex (ModuleCat Aᵐᵒᵖ) ℤ)
    [∀ i, Module.Finite Aᵐᵒᵖ (C.X i)] [∀ i, Module.Projective Aᵐᵒᵖ (C.X i)]
    [Module.Finite k N] [Module.Projective k N] (i : ℤ) :
    Module.Projective k ((WeilConjectures.CurveTrace.Balanced.tensorComplex k A N C).X i) :=
  WeilConjectures.CurveTrace.Balanced.projective_tensor (M := C.X i)

end WeilConjectures.CurveTrace.Balanced

end


