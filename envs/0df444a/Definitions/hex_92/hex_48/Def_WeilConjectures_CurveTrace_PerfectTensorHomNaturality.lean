-- Prove2me | Definitions.hex_92.hex_48.Def_WeilConjectures_CurveTrace_PerfectTensorHomNaturality
-- name    : WeilConjectures_CurveTrace_PerfectTensorHomNaturality
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:54:00.681487+00:00
-- url     : https://prove2.me/theorems/9248aa74-0995-5bcd-9e0c-12891aea0e76
-- title:
--   Over a group algebra, the evaluation map $P\otimes_\Lambda Q^\vee\to\operatorname{Hom}_\Lambda(Q,P)$ is natural in $P$ and gives an isomorphism of complexes on complexes of finite projective modules
-- statement:
--   Let $k$ be a commutative ring, $G$ a group, $\Lambda=k[G]$ and $Q$ a $\Lambda$-module. For a $\Lambda$-module $P$, write $P^{\mathrm r}$ for $P$ as a right $\Lambda$-module through the antipode, $Q^\vee$ for `TensorHom.dualObject`, and $\mathrm{ev}_P$ for the $k$-linear map `tensorEvaluation` from $P^{\mathrm r}\otimes_\Lambda Q^\vee$ to $\operatorname{Hom}_\Lambda(Q,P)$. The functor `moduleLinearHom Q` sends $P$ to the abelian group $\operatorname{Hom}_\Lambda(Q,P)$.
--
--   - `TensorHom.tensorFunctor`: the functor $P\mapsto P^{\mathrm r}\otimes_\Lambda Q^\vee$ from $\Lambda$-modules to $k$-modules; `TensorHom.tensorFunctor_additive`: it is additive (instance).
--   - `TensorHom.postcomposeTarget`: for a morphism $\varphi\colon P\to P'$, the $k$-linear map $u\mapsto\varphi\circ u$ from $\operatorname{Hom}_\Lambda(Q,P)$ to $\operatorname{Hom}_\Lambda(Q,P')$.
--   - `TensorHom.evaluation_naturality`: $\mathrm{ev}_{P'}$ composed with the image of $\varphi$ under `tensorFunctor` equals `postcomposeTarget` of $\varphi$ composed with $\mathrm{ev}_P$.
--   - `TensorHom.evaluationTransformation`: the natural transformation, between functors to abelian groups, from `tensorFunctor` to `moduleLinearHom Q` with components $\mathrm{ev}_P$.
--   - `TensorHom.termIso`: if $P$ is a finite projective $\Lambda$-module, the isomorphism of abelian groups between $P^{\mathrm r}\otimes_\Lambda Q^\vee$ and $\operatorname{Hom}_\Lambda(Q,P)$ given by `finiteProjectiveTensorHomEquiv`; `TensorHom.termIso_hom`: its direct map is the component of `evaluationTransformation` at $P$.
--   - `TensorHom.complexIso`: for a complex $K$ (indexed by $\mathbb Z$) of $\Lambda$-modules all of whose terms are finite projective, the isomorphism of complexes of abelian groups between `tensorFunctor` applied termwise to $K$ and `moduleLinearHom Q` applied termwise to $K$, with components `termIso`.
--
--   **Formalization Note.** $k$ and $G$ are in `Type`; $Q$ is in universe $0$, the modules $P$ in universe $1$. No hypothesis on $Q$ is made.
-- source:
--   Auxiliary statement of this formalization (standard algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Category.Grp.Abelian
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
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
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
import Definitions.hex_55.hex_1f.Def_WeilConjectures_CurveTrace_PerfectModuleHomFunctor
import Definitions.hex_1e.hex_61.Def_WeilConjectures_CurveTrace_PerfectTensorHomEvaluation
import Definitions.hex_fb.hex_65.Def_WeilConjectures_CurveTrace_PerfectTensorHomInverse
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.Balanced.coeffModule
attribute [local instance] WeilConjectures.CurveTrace.Balanced.coeffTower
attribute [local instance] WeilConjectures.CurveTrace.TensorHom.coeffModule
attribute [local instance] WeilConjectures.CurveTrace.TensorHom.coeffTower

noncomputable section

open CategoryTheory HomologicalComplex

namespace WeilConjectures.CurveTrace.TensorHom

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable (k : Type) [CommRing k] (G : Type) [Group G]
  (Q : ModuleCat.{0} (WeilConjectures.CurveTrace.TensorHom.algebra k G))

attribute [local instance] WeilConjectures.CurveTrace.TensorHom.coeffModule WeilConjectures.CurveTrace.TensorHom.coeffTower WeilConjectures.CurveTrace.Balanced.coeffModule WeilConjectures.CurveTrace.Balanced.coeffTower

def _root_.WeilConjectures.CurveTrace.TensorHom.tensorFunctor : ModuleCat.{1} (WeilConjectures.CurveTrace.TensorHom.algebra k G) ⥤ ModuleCat.{1} k :=
  WeilConjectures.CurveTrace.GroupRingOpposite.rightFunctor k G ⋙ WeilConjectures.CurveTrace.Balanced.tensorFunctor k (WeilConjectures.CurveTrace.TensorHom.algebra k G) (WeilConjectures.CurveTrace.TensorHom.dualObject k G Q)

instance _root_.WeilConjectures.CurveTrace.TensorHom.tensorFunctor_additive : (WeilConjectures.CurveTrace.TensorHom.tensorFunctor k G Q).Additive := by
  unfold WeilConjectures.CurveTrace.TensorHom.tensorFunctor
  infer_instance

def _root_.WeilConjectures.CurveTrace.TensorHom.postcomposeTarget {P P' : ModuleCat.{1} (WeilConjectures.CurveTrace.TensorHom.algebra k G)} (φ : P ⟶ P') :
    (Q →ₗ[WeilConjectures.CurveTrace.TensorHom.algebra k G] P) →ₗ[k] (Q →ₗ[WeilConjectures.CurveTrace.TensorHom.algebra k G] P') where
  toFun u := φ.hom.comp u
  map_add' u v := by apply LinearMap.ext; intro q; exact φ.hom.map_add _ _
  map_smul' r u := by apply LinearMap.ext; intro q; exact (φ.hom.restrictScalars k).map_smul r (u q)

theorem _root_.WeilConjectures.CurveTrace.TensorHom.evaluation_naturality {P P' : ModuleCat.{1} (WeilConjectures.CurveTrace.TensorHom.algebra k G)} (φ : P ⟶ P') :
    (WeilConjectures.CurveTrace.TensorHom.tensorEvaluation k G Q P').comp ((WeilConjectures.CurveTrace.TensorHom.tensorFunctor k G Q).map φ).hom =
      (WeilConjectures.CurveTrace.TensorHom.postcomposeTarget k G Q φ).comp (WeilConjectures.CurveTrace.TensorHom.tensorEvaluation k G Q P) := by
  apply WeilConjectures.CurveTrace.Balanced.hom_ext
  intro p f
  apply LinearMap.ext
  intro q
  change WeilConjectures.CurveTrace.TensorHom.dualMap k G Q f q • φ (show P from p) = φ (WeilConjectures.CurveTrace.TensorHom.dualMap k G Q f q • (show P from p))
  exact (φ.hom.map_smul _ _).symm

def _root_.WeilConjectures.CurveTrace.TensorHom.evaluationTransformation :
    WeilConjectures.CurveTrace.TensorHom.tensorFunctor k G Q ⋙ forget₂ (ModuleCat.{1} k) Ab.{1} ⟶ WeilConjectures.CurveTrace.moduleLinearHom Q where
  app P := AddCommGrpCat.ofHom (WeilConjectures.CurveTrace.TensorHom.tensorEvaluation k G Q P).toAddMonoidHom
  naturality P P' φ := by
    apply AddCommGrpCat.ext
    intro z
    exact DFunLike.congr_fun (WeilConjectures.CurveTrace.TensorHom.evaluation_naturality k G Q φ) z

def _root_.WeilConjectures.CurveTrace.TensorHom.termIso (P : ModuleCat.{1} (WeilConjectures.CurveTrace.TensorHom.algebra k G))
    [Module.Finite (WeilConjectures.CurveTrace.TensorHom.algebra k G) P] [Module.Projective (WeilConjectures.CurveTrace.TensorHom.algebra k G) P] :
    (forget₂ (ModuleCat.{1} k) Ab.{1}).obj ((WeilConjectures.CurveTrace.TensorHom.tensorFunctor k G Q).obj P) ≅
      (WeilConjectures.CurveTrace.moduleLinearHom Q).obj P :=
  (WeilConjectures.CurveTrace.TensorHom.finiteProjectiveTensorHomEquiv k G Q P).toAddEquiv.toAddCommGrpIso

@[simp] theorem _root_.WeilConjectures.CurveTrace.TensorHom.termIso_hom (P : ModuleCat.{1} (WeilConjectures.CurveTrace.TensorHom.algebra k G))
    [Module.Finite (WeilConjectures.CurveTrace.TensorHom.algebra k G) P] [Module.Projective (WeilConjectures.CurveTrace.TensorHom.algebra k G) P] :
    (WeilConjectures.CurveTrace.TensorHom.termIso k G Q P).hom = (WeilConjectures.CurveTrace.TensorHom.evaluationTransformation k G Q).app P := rfl

variable (K : CochainComplex (ModuleCat.{1} (WeilConjectures.CurveTrace.TensorHom.algebra k G)) ℤ)
  [∀ i, Module.Finite (WeilConjectures.CurveTrace.TensorHom.algebra k G) (K.X i)] [∀ i, Module.Projective (WeilConjectures.CurveTrace.TensorHom.algebra k G) (K.X i)]

def _root_.WeilConjectures.CurveTrace.TensorHom.complexIso :
    (((WeilConjectures.CurveTrace.TensorHom.tensorFunctor k G Q ⋙ forget₂ (ModuleCat.{1} k) Ab.{1}).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K) ≅
        (((WeilConjectures.CurveTrace.moduleLinearHom Q).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i => WeilConjectures.CurveTrace.TensorHom.termIso k G Q (K.X i)) (by
      intro i j _
      change (WeilConjectures.CurveTrace.TensorHom.termIso k G Q (K.X i)).hom ≫ (WeilConjectures.CurveTrace.moduleLinearHom Q).map (K.d i j) =
        (WeilConjectures.CurveTrace.TensorHom.tensorFunctor k G Q ⋙ forget₂ (ModuleCat.{1} k) Ab.{1}).map (K.d i j) ≫
          (WeilConjectures.CurveTrace.TensorHom.termIso k G Q (K.X j)).hom
      rw [WeilConjectures.CurveTrace.TensorHom.termIso_hom, WeilConjectures.CurveTrace.TensorHom.termIso_hom]
      exact ((WeilConjectures.CurveTrace.TensorHom.evaluationTransformation k G Q).naturality (K.d i j)).symm)

end WeilConjectures.CurveTrace.TensorHom

end


