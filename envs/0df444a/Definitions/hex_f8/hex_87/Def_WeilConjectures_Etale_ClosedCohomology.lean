-- Prove2me | Definitions.hex_f8.hex_87.Def_WeilConjectures_Etale_ClosedCohomology
-- name    : WeilConjectures_Etale_ClosedCohomology
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T08:00:04.340854+00:00
-- url     : https://prove2.me/theorems/f887c0dd-a892-52d3-8739-97ba58f3fa1f
-- title:
--   Cohomology of the direct image along a closed immersion
-- statement:
--   Let $i\colon Z\to X$ be a closed immersion of schemes and $G$ an abelian étale sheaf on $Z$. For every $n$ there is an additive map $H^n(X,i_*G)\to H^n(Z,G)$, and it is bijective: $H^n(X,i_*G)\cong H^n(Z,G)$.
--
--   The map is obtained from the adjunction $i^*\dashv i_*$ of exact functors and from $i^*\underline{\mathbb Z}_X\cong\underline{\mathbb Z}_Z$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 46.4 (tag 04CA), p. 69, for the exactness of $i_*$; the comparison of cohomology is a formal consequence. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_33.hex_fa.Def_FiniteFields_Etale_ConstantPullback
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_b6.hex_40.Def_FiniteFields_Etale_FiniteCoefficients
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_b7.hex_d8.Def_WeilConjectures_Etale_ClosedComplement
import Definitions.hex_10.hex_11.Def_WeilConjectures_Etale_ClosedLift
import Definitions.hex_b8.hex_0d.Def_WeilConjectures_Etale_ClosedLiftEq
import Definitions.hex_3e.hex_a6.Def_WeilConjectures_Etale_ClosedPushforward
import Definitions.hex_1e.hex_cd.Def_WeilConjectures_Etale_CounitFiber
import Definitions.hex_96.hex_0c.Def_WeilConjectures_Etale_Excision
import Definitions.hex_a0.hex_9d.Def_WeilConjectures_Etale_ExtAdjunction
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_b7.hex_e8.Def_WeilConjectures_Etale_OpenClosedPoints
import Definitions.hex_fc.hex_44.Def_WeilConjectures_Etale_OpenImmersion
import Definitions.hex_17.hex_09.Def_WeilConjectures_Etale_PointUlift
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_26.hex_ed.Def_WeilConjectures_Etale_StalkPullback
import Definitions.hex_70.hex_aa.Def_WeilConjectures_Etale_StandardEtaleLift

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Cohomology of the direct image along a closed immersion -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

variable {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]

/-- The comparison map from the cohomology on `X` of the direct image of a sheaf along a closed immersion to the cohomology of the sheaf on `Z`. -/
def HClosed (G : SmallEtaleAbelianSheaf Z) (n : ℕ) :
    SmallEtaleCohomology X ((smallEtalePushforward i).obj G) n →+ SmallEtaleCohomology Z G n :=
  (AddMonoidHom.mk' (fun e : Ext _ G n ↦
      (Ext.mk₀ (constIso i (AddCommGrpCat.of (ULift ℤ))).inv).comp e (zero_add n))
    (fun a b ↦ by simp [Ext.comp_add])).comp
    (extAdj (smallEtalePullbackPushforwardAdjunction i) _ G n)

lemma HClosed_bijective (G : SmallEtaleAbelianSheaf Z) (n : ℕ) :
    Function.Bijective (HClosed i G n) := by
  rw [HClosed, AddMonoidHom.coe_comp]
  refine Function.Bijective.comp ?_ (extAdj_bijective _ _ _ n)
  refine ⟨fun a b h ↦ ?_, fun b ↦ ⟨(Ext.mk₀ (constIso i (AddCommGrpCat.of (ULift ℤ))).hom).comp b
    (zero_add n), ?_⟩⟩
  · have := congrArg (fun e ↦ (Ext.mk₀ (constIso i (AddCommGrpCat.of (ULift ℤ))).hom).comp e
      (zero_add n)) h
    simpa [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀] using this
  · simp [AddMonoidHom.mk', ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]

/-- For a closed immersion `i`, the cohomology of `i_* G` on `X` is isomorphic to the cohomology of `G` on `Z`. -/
def HClosedEquiv (G : SmallEtaleAbelianSheaf Z) (n : ℕ) :
    SmallEtaleCohomology X ((smallEtalePushforward i).obj G) n ≃+ SmallEtaleCohomology Z G n :=
  AddEquiv.ofBijective (HClosed i G n) (HClosed_bijective i G n)

end WeilConjectures.Etale


