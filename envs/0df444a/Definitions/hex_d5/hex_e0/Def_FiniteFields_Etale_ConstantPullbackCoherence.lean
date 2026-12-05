-- Prove2me | Definitions.hex_d5.hex_e0.Def_FiniteFields_Etale_ConstantPullbackCoherence
-- name    : FiniteFields_Etale_ConstantPullbackCoherence
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T08:11:16.631297+00:00
-- url     : https://prove2.me/theorems/d5e0a856-ffa2-5932-aaad-362af8f7c3c5
-- title:
--   Coherence of the inverse image of constant sheaves
-- statement:
--   For a morphism of schemes $f\colon X\to Y$, write $\gamma_f\colon f^*\underline A_Y\cong\underline A_X$ for the natural isomorphism between the inverse image of a constant abelian étale sheaf and the constant sheaf, and $\sigma_f$ for the natural isomorphism between global sections of $f_*F$ on $Y$ and global sections of $F$ on $X$. This bundle proves their compatibility with identities and composition.
--
--   - $\sigma_{\mathrm{id}}$ is induced by $(\mathrm{id})_*\cong\mathrm{id}$, and $\sigma_g$ followed by $\sigma_f$ is $\sigma_{g\circ f}$ through $g_*f_*\cong(g\circ f)_*$ (two auxiliary private statements).
--   - $\gamma_f$ is the isomorphism of left adjoints attached to $\sigma_f$ and to the adjunctions between constant sheaves and global sections.
--   - $\gamma_{\mathrm{id}}$ is induced by $(\mathrm{id})^*\cong\mathrm{id}$.
--   - For $f\colon X\to Y$ and $g\colon Y\to Z$: $\gamma_{g\circ f}$, read through $(g\circ f)^*\cong f^*g^*$, equals $f^*(\gamma_g)$ followed by $\gamma_f$.
--
--   All statements are equalities of natural isomorphisms of functors. It complements the bundle `FiniteFields_Etale_ConstantPullback`, which is not modified.
-- source:
--   Elementary; no published statement was used. Composition of left adjoints: Mathlib, `CategoryTheory.Adjunction.leftAdjointCompIso`. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_b6.hex_40.Def_FiniteFields_Etale_FiniteCoefficients
import Definitions.hex_9d.hex_23.Def_FiniteFields_Etale_FiniteCoefficientsSurjectivity
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_33.hex_fa.Def_FiniteFields_Etale_ConstantPullback

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Coherence of the inverse image of constant sheaves -/

noncomputable section

open CategoryTheory

namespace FiniteFields.Etale

open AlgebraicGeometry CategoryTheory.Limits

universe u

set_option backward.isDefEq.respectTransparency.types false

set_option backward.defeqAttrib.useBackward true in
private theorem smallEtalePushforwardTerminalSectionsIso_id (X : Scheme.{u}) :
    smallEtalePushforwardTerminalSectionsIso (𝟙 X) =
      Functor.isoWhiskerRight (smallEtalePushforwardId X)
          ((sheafSections (smallEtaleSiteTopology X) Ab.{u + 1}).obj
            (Opposite.op (⊤_ SmallEtaleSite X))) ≪≫
        Functor.leftUnitor
          ((sheafSections (smallEtaleSiteTopology X) Ab.{u + 1}).obj
            (Opposite.op (⊤_ SmallEtaleSite X))) := by
  ext
  dsimp [smallEtalePushforwardTerminalSectionsIso, smallEtalePushforwardId]
  simp only [Functor.sheafPushforwardContinuousId'_hom_app_hom_app]
  congr
  cat_disch

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem smallEtalePushforwardTerminalSectionsIso_comp
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Functor.isoWhiskerLeft (smallEtalePushforward f)
          (smallEtalePushforwardTerminalSectionsIso g) ≪≫
        smallEtalePushforwardTerminalSectionsIso f =
      (Functor.associator (smallEtalePushforward f) (smallEtalePushforward g)
          ((sheafSections (smallEtaleSiteTopology Z) Ab.{u + 1}).obj
            (Opposite.op (⊤_ SmallEtaleSite Z)))).symm ≪≫
        Functor.isoWhiskerRight (smallEtalePushforwardComp f g)
          ((sheafSections (smallEtaleSiteTopology Z) Ab.{u + 1}).obj
            (Opposite.op (⊤_ SmallEtaleSite Z))) ≪≫
        smallEtalePushforwardTerminalSectionsIso (f ≫ g) := by
  apply Iso.ext
  apply NatTrans.ext
  funext F
  unfold smallEtalePushforward
  dsimp [smallEtalePushforwardTerminalSectionsIso, smallEtalePushforwardComp]
  simp only [Functor.sheafPushforwardContinuousComp'_hom_app_hom_app,
    Category.id_comp, ← Functor.map_comp, ← op_comp]
  congr 1
  apply Quiver.Hom.unop_inj
  simpa only [Quiver.Hom.unop_op] using
    ((terminalIsTerminal.isTerminalObj (smallEtaleBaseChange g)
      (⊤_ SmallEtaleSite Z)).isTerminalObj (smallEtaleBaseChange f) _).hom_ext _ _

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem smallEtalePullbackConstantIso_eq_leftAdjointCompIso
    {X Y : Scheme.{u}} (f : X ⟶ Y) :
    smallEtalePullbackConstantIso f =
      Adjunction.leftAdjointCompIso
        (constantSheafAdj (smallEtaleSiteTopology Y) Ab.{u + 1} terminalIsTerminal)
        (smallEtalePullbackPushforwardAdjunction f)
        (constantSheafAdj (smallEtaleSiteTopology X) Ab.{u + 1} terminalIsTerminal)
        (smallEtalePushforwardTerminalSectionsIso f) := by
  let adjC : constantSheaf (smallEtaleSiteTopology Y) Ab.{u + 1} ⋙
      smallEtalePullback f ⊣ _ :=
    (constantSheafAdj (smallEtaleSiteTopology Y) Ab.{u + 1} terminalIsTerminal).comp
      (smallEtalePullbackPushforwardAdjunction f)
  let adjT := adjC.ofNatIsoRight (smallEtalePushforwardTerminalSectionsIso f)
  let adjX := constantSheafAdj (smallEtaleSiteTopology X) Ab.{u + 1} terminalIsTerminal
  have hC :
      (Adjunction.leftAdjointCompIso
        (constantSheafAdj (smallEtaleSiteTopology Y) Ab.{u + 1} terminalIsTerminal)
        (smallEtalePullbackPushforwardAdjunction f)
        (constantSheafAdj (smallEtaleSiteTopology X) Ab.{u + 1} terminalIsTerminal)
        (smallEtalePushforwardTerminalSectionsIso f)).hom =
        (conjugateEquiv adjX adjC).symm
          (smallEtalePushforwardTerminalSectionsIso f).inv := by
    rfl
  apply Iso.ext
  apply NatTrans.ext
  funext A
  rw [hC]
  change (adjT.leftAdjointUniq adjX).hom.app A = _
  apply (adjT.homEquiv A _).injective
  rw [Adjunction.homEquiv_leftAdjointUniq_hom_app]
  rw [Adjunction.homEquiv_ofNatIsoRight_apply]
  rw [Adjunction.homEquiv_unit]
  rw [← unit_conjugateEquiv_symm adjX adjC
    (smallEtalePushforwardTerminalSectionsIso f).inv A]
  simp [adjX]

theorem smallEtalePullbackConstantIso_id (X : Scheme.{u}) :
    smallEtalePullbackConstantIso (𝟙 X) =
      Functor.isoWhiskerLeft (constantSheaf (smallEtaleSiteTopology X) Ab.{u + 1})
          (smallEtalePullbackId X) ≪≫
        Functor.rightUnitor (constantSheaf (smallEtaleSiteTopology X) Ab.{u + 1}) := by
  rw [smallEtalePullbackConstantIso_eq_leftAdjointCompIso]
  exact Adjunction.leftAdjointCompIso_comp_id _ _ _ _
    (smallEtalePushforwardTerminalSectionsIso_id X)

theorem smallEtalePullbackConstantIso_comp {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    Functor.isoWhiskerLeft (constantSheaf (smallEtaleSiteTopology Z) Ab.{u + 1})
          (smallEtalePullbackComp f g).symm ≪≫
        smallEtalePullbackConstantIso (f ≫ g) =
      (Functor.associator (constantSheaf (smallEtaleSiteTopology Z) Ab.{u + 1})
          (smallEtalePullback g) (smallEtalePullback f)).symm ≪≫
        Functor.isoWhiskerRight (smallEtalePullbackConstantIso g) (smallEtalePullback f) ≪≫
        smallEtalePullbackConstantIso f := by
  simp only [smallEtalePullbackConstantIso_eq_leftAdjointCompIso]
  exact Adjunction.leftAdjointCompIso_assoc _ _ _ _ _ _ _ _ _ _
    (smallEtalePushforwardTerminalSectionsIso_comp f g)

end FiniteFields.Etale


