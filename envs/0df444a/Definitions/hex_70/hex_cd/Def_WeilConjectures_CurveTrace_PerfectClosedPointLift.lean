-- Prove2me | Definitions.hex_70.hex_cd.Def_WeilConjectures_CurveTrace_PerfectClosedPointLift
-- name    : WeilConjectures_CurveTrace_PerfectClosedPointLift
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:56:05.959546+00:00
-- url     : https://prove2.me/theorems/70cddc2a-e3f0-5d7e-9265-c6ebe65af15e
-- title:
--   Geometric points of a closed subscheme, and stalks of a pushforward along a closed immersion
-- statement:
--   Let $i:Z\to X$ be a closed immersion of schemes, $\Omega$ a separably closed field and $s:\operatorname{Spec}\Omega\to X$ with $s$ in the image of $i$. Then $s$ lifts to $t:\operatorname{Spec}\Omega\to Z$ with $t\,i=s$. For an abelian sheaf $F$ on $Z_{\mathrm{et}}$, `closedPushforwardFibreIso` identifies the stalk of $i_*F$ at the geometric point $t\,i$ with the stalk of $F$ at $t$.
-- source:
--   Auxiliary material of this formalization (étale cohomology), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_5f.hex_cd.Def_FiniteFields_Etale_CohomologyComplement
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_b7.hex_d8.Def_WeilConjectures_Etale_ClosedComplement
import Definitions.hex_10.hex_11.Def_WeilConjectures_Etale_ClosedLift
import Definitions.hex_b8.hex_0d.Def_WeilConjectures_Etale_ClosedLiftEq
import Definitions.hex_3e.hex_a6.Def_WeilConjectures_Etale_ClosedPushforward
import Definitions.hex_1e.hex_cd.Def_WeilConjectures_Etale_CounitFiber
import Definitions.hex_96.hex_0c.Def_WeilConjectures_Etale_Excision
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_b7.hex_e8.Def_WeilConjectures_Etale_OpenClosedPoints
import Definitions.hex_fc.hex_44.Def_WeilConjectures_Etale_OpenImmersion
import Definitions.hex_17.hex_09.Def_WeilConjectures_Etale_PointUlift
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_26.hex_ed.Def_WeilConjectures_Etale_StalkPullback
import Definitions.hex_70.hex_aa.Def_WeilConjectures_Etale_StandardEtaleLift

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Geometric points of a closed subscheme, and stalks of a pushforward along a closed immersion -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {Z X : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i]
  {Ω : Type} [Field Ω] (s : Spec (.of Ω) ⟶ X)

theorem exists_closedPoint_lift (hs : s default ∈ Set.range i) :
    ∃ t : Spec (.of Ω) ⟶ Z, t ≫ i = s := by
  obtain ⟨z, hz⟩ := hs
  have : Surjective (pullback.snd i s) := ⟨fun y => by
    obtain ⟨p, _, hp⟩ := Scheme.Pullback.exists_preimage_pullback (f := i) (g := s) z y
      (hz.trans (congrArg s (Subsingleton.elim default y)))
    exact ⟨p, hp⟩⟩
  have : IsIso (pullback.snd i s) := isIso_of_isClosedImmersion_of_surjective _
  refine ⟨inv (pullback.snd i s) ≫ pullback.fst i s, ?_⟩
  rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]

variable [IsSepClosed Ω] (F : SmallEtaleAbelianSheaf Z)

/-- The stalk of `i_* F` at `t ≫ i` is the stalk of `F` at `t`, for a closed immersion `i`. -/
def closedPushforwardFibreIso (t : Spec (.of Ω) ⟶ Z) :
    (sf (Scheme.pointSmallEtale (t ≫ i))).obj ((smallEtalePushforward i).obj F) ≅
      (sf (Scheme.pointSmallEtale t)).obj F :=
  (sheafFiberPullbackIso i t).app ((smallEtalePushforward i).obj F) ≪≫
    (sf (Scheme.pointSmallEtale t)).mapIso
      (asIso ((smallEtalePullbackPushforwardAdjunction i).counit.app F))

end WeilConjectures.CurveTrace


