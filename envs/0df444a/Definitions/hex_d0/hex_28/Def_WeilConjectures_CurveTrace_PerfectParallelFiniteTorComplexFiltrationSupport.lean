-- Prove2me | Definitions.hex_d0.hex_28.Def_WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplexFiltrationSupport
-- name    : WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplexFiltrationSupport
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:03:38.387174+00:00
-- url     : https://prove2.me/theorems/d028c567-6726-5cd3-82a3-c4390c2928a2
-- title:
--   Terms of the stupid filtration of a complex
-- statement:
--   For a cochain complex $K$ and $m\in\mathbb Z$, the next step of the stupid (brutal) filtration has the same terms as $K$ in degrees $>m$ (`nextTermIso`), and a complex concentrated in degree $m$ is isomorphic to its term placed in degree $m$ (`singleSupportIso`).
-- source:
--   Auxiliary material of this formalization (homological algebra), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Definitions.hex_78.hex_ee.Def_WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplexFiltration

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Terms of the stupid filtration of a complex -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace WeilConjectures.CurveTrace.CoefficientFiltration
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
variable {C : Type u} [CategoryTheory.Category.{v} C] [Abelian C]
  (K : CochainComplex C ℤ) (m : ℤ) [K.IsStrictlyGE m]

instance next_strictlyLE (b : ℤ) [K.IsStrictlyLE b] : (next K m).IsStrictlyLE b := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro i hi
  exact IsZero.of_mono ((kernel.ι (bottomProjection K m)).f i)
    (K.isZero_of_isStrictlyLE b i hi)

def nextTermIso (i : ℤ) (hi : m < i) : (next K m).X i ≅ K.X i := by
  letI := next_inclusion_isIso K m i hi
  exact asIso ((kernel.ι (bottomProjection K m)).f i)

def singleSupportIso [K.IsStrictlyLE m] :
    K ≅ (CochainComplex.singleFunctor C m).obj (K.X m) := by
  let M := Classical.choose (CochainComplex.exists_iso_single K m)
  let e : K ≅ (CochainComplex.singleFunctor C m).obj M :=
    Classical.choice (Classical.choose_spec (CochainComplex.exists_iso_single K m))
  let t : K.X m ≅ M := HomologicalComplex.Hom.isoApp e m ≪≫
    HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) m M
  exact e ≪≫ (CochainComplex.singleFunctor C m).mapIso t.symm

end WeilConjectures.CurveTrace.CoefficientFiltration


