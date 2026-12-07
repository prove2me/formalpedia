-- Prove2me | Definitions.hex_8f.hex_0f.Def_WeilConjectures_CurveTrace_PerfectProjectiveHomology
-- name    : WeilConjectures_CurveTrace_PerfectProjectiveHomology
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:07:33.700174+00:00
-- url     : https://prove2.me/theorems/8f0f0f2b-c11b-5253-a3c2-8a9647b45614
-- title:
--   A complex of modules with projective cohomology is quasi-isomorphic to its cohomology with zero differential
-- statement:
--   Let $R$ be a ring and $C$ a cochain complex of $R$-modules indexed by $\mathbb Z$.
--
--   - `projectiveHomologyComplex`: the complex with terms $H^q(C)$ and zero differential.
--
--   Assume from now on that every $H^q(C)$ is a projective $R$-module.
--
--   - `projectiveHomologyLift`: a chosen section $H^q(C)\to Z^q(C)$ of the projection from cycles to cohomology; `projectiveHomologyLift_comp` states that it is a section.
--   - `projectiveHomologyInclusion`: the morphism of complexes from `projectiveHomologyComplex C` to $C$ given in degree $q$ by the section followed by the inclusion of cycles.
--   - `projectiveHomologyInclusion_cycles`, `projectiveHomologyInclusion_homology`: the maps it induces on cycles and on cohomology.
--   - `projectiveHomologyInclusion_quasiIso`: this morphism is a quasi-isomorphism. Registered as an instance.
--
--   **Formalization Note.** The section is `Projective.factorThru`, a choice. The ring $R$ need not be commutative.
-- source:
--   Auxiliary statement of this formalization (standard homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Data.Finset.Max
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Finiteness.Projective
set_option autoImplicit false

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false

variable {R : Type*} [Ring R] (C : CochainComplex (ModuleCat R) ℤ)


def _root_.WeilConjectures.CurveTrace.projectiveHomologyComplex : CochainComplex (ModuleCat R) ℤ where
  X q := C.homology q
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

variable [∀ q, Module.Projective R (C.homology q)]


def _root_.WeilConjectures.CurveTrace.projectiveHomologyLift (q : ℤ) : C.homology q ⟶ C.cycles q :=
  Projective.factorThru (𝟙 (C.homology q)) (C.homologyπ q)

@[reassoc (attr := simp)]
theorem _root_.WeilConjectures.CurveTrace.projectiveHomologyLift_comp (q : ℤ) :
    WeilConjectures.CurveTrace.projectiveHomologyLift C q ≫ C.homologyπ q = 𝟙 _ :=
  Projective.factorThru_comp _ _


def _root_.WeilConjectures.CurveTrace.projectiveHomologyInclusion : WeilConjectures.CurveTrace.projectiveHomologyComplex C ⟶ C where
  f q := WeilConjectures.CurveTrace.projectiveHomologyLift C q ≫ C.iCycles q
  comm' q r _ := by
    change _ ≫ C.d q r = (0 : _ ⟶ _) ≫ _
    simp [Category.assoc]

@[reassoc]
theorem _root_.WeilConjectures.CurveTrace.projectiveHomologyInclusion_cycles (q : ℤ) :
    cyclesMap (WeilConjectures.CurveTrace.projectiveHomologyInclusion C) q =
      (WeilConjectures.CurveTrace.projectiveHomologyComplex C).iCycles q ≫ WeilConjectures.CurveTrace.projectiveHomologyLift C q := by
  apply (cancel_mono (C.iCycles q)).1
  simp only [Category.assoc, cyclesMap_i]
  rfl

@[reassoc]
theorem _root_.WeilConjectures.CurveTrace.projectiveHomologyInclusion_homology (q : ℤ) :
    (WeilConjectures.CurveTrace.projectiveHomologyComplex C).homologyπ q ≫
        homologyMap (WeilConjectures.CurveTrace.projectiveHomologyInclusion C) q =
      (WeilConjectures.CurveTrace.projectiveHomologyComplex C).iCycles q := by
  rw [homologyπ_naturality, WeilConjectures.CurveTrace.projectiveHomologyInclusion_cycles,
    Category.assoc, WeilConjectures.CurveTrace.projectiveHomologyLift_comp]
  exact Category.comp_id _


instance _root_.WeilConjectures.CurveTrace.projectiveHomologyInclusion_quasiIso : QuasiIso (WeilConjectures.CurveTrace.projectiveHomologyInclusion C) := by
  rw [quasiIso_iff]
  intro q
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hπ := (WeilConjectures.CurveTrace.projectiveHomologyComplex C).isIso_homologyπ (q - 1) q
    (by simp) (by rfl)
  have hi := (WeilConjectures.CurveTrace.projectiveHomologyComplex C).isIso_iCycles q (q + 1)
    (by simp) (by rfl)
  have he : homologyMap (WeilConjectures.CurveTrace.projectiveHomologyInclusion C) q =
      inv ((WeilConjectures.CurveTrace.projectiveHomologyComplex C).homologyπ q) ≫
        (WeilConjectures.CurveTrace.projectiveHomologyComplex C).iCycles q := by
    rw [← WeilConjectures.CurveTrace.projectiveHomologyInclusion_homology, IsIso.inv_hom_id_assoc]
  rw [he]
  infer_instance

end WeilConjectures.CurveTrace

end


