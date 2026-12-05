-- Prove2me | Definitions.hex_f9.hex_ae.Def_WeilConjectures_Etale_RelativeAcyclicity
-- name    : WeilConjectures_Etale_RelativeAcyclicity
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T08:29:30.257963+00:00
-- url     : https://prove2.me/theorems/f9ae4e8a-2a38-5147-9fda-8934b34c64a5
-- title:
--   Relative acyclicity of a sheaf for a direct image
-- statement:
--   Let $f\colon Y\to X$ be a morphism of schemes, $\mathfrak B$ a set of objects of the small étale site of $X$, and $G$ an abelian étale sheaf on $Y$.
--
--   $G$ is called **relatively acyclic** for $(f,\mathfrak B)$ if $H^q(Y,G)=0$ for all $q\ge1$ and $\operatorname{Ext}^q(\mathbb Z[f^{-1}V],G)=0$ for all $q\ge1$ and all $V\in\mathfrak B$, where $\mathbb Z[f^{-1}V]$ is the free abelian sheaf on the base change of $V$ to $Y$. This is a definition, not a statement.
--
--   The bundle also contains: $f_*$ is a right adjoint and additive; base change along $f$ preserves terminal objects; for the canonical embedding $G\to I(G)$ into an injective sheaf, $I(G)$ and $f_*I(G)$ are injective.
--
--   The vanishing of $H^q(X,f_*G)$ for relatively acyclic $G$ is a separate statement, not part of this bundle.
-- source:
--   No published statement was used; the definition isolates the hypotheses of the degenerate Leray spectral sequence, Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 51.6 (tag 03Q8), p. 76, for the description of higher direct images. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Definitions.hex_d5.hex_e0.Def_FiniteFields_Etale_ConstantPullbackCoherence
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_b6.hex_40.Def_FiniteFields_Etale_FiniteCoefficients
import Definitions.hex_9d.hex_23.Def_FiniteFields_Etale_FiniteCoefficientsSurjectivity
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_9c.hex_bd.Def_WeilConjectures_Etale_AffineEtaleCharts
import Definitions.hex_a0.hex_9d.Def_WeilConjectures_Etale_ExtAdjunction
import Definitions.hex_74.hex_0d.Def_WeilConjectures_Etale_FreeSheaf
import Definitions.hex_6f.hex_bc.Def_WeilConjectures_Etale_Gm
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Relative acyclicity of a sheaf for a direct image -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Abelian FiniteFields.Etale

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

universe u

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

/-- The direct image of abelian étale sheaves is a right adjoint. -/
instance pushforward_isRightAdjoint : (smallEtalePushforward f).IsRightAdjoint :=
  (smallEtalePullbackPushforwardAdjunction f).isRightAdjoint

/-- The direct image of abelian étale sheaves is additive. -/
instance pushforward_additive' : (smallEtalePushforward f).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- Base change along a morphism sends a terminal object of the small étale site to a terminal object. -/
def baseChangeTerminal {T : X.Etale} (hT : IsTerminal T) :
    IsTerminal ((smallEtaleBaseChange f).obj T) :=
  IsTerminal.isTerminalObj _ _ hT

/-- The sheaf `G` on `Y` has vanishing cohomology in positive degrees, and vanishing `Ext` in positive degrees from the free sheaf on the base change of each object of `𝔅`. -/
def RelAcyclic (𝔅 : Set X.Etale) (G : SmallEtaleAbelianSheaf Y) : Prop :=
  (∀ q, Subsingleton (G.H (q + 1))) ∧
  ∀ V ∈ 𝔅, ∀ q, Subsingleton
    (Ext (freeSheaf (smallEtaleSiteTopology Y) ((smallEtaleBaseChange f).obj V)) G (q + 1))

section Step

variable (G : SmallEtaleAbelianSheaf Y)

/-- The short complex `G ⟶ I(G) ⟶ I(G)/G` given by the chosen embedding of `G` into an injective sheaf. -/
abbrev injSeq : ShortComplex (SmallEtaleAbelianSheaf Y) :=
  ShortComplex.mk (Injective.ι G) (cokernel.π (Injective.ι G)) (cokernel.condition _)

instance injective_injSeq_X₂ : Injective (injSeq G).X₂ := inferInstanceAs (Injective (Injective.under G))

variable {G}

end Step

variable {f}

instance injective_pushforward_injSeq_X₂ (G : SmallEtaleAbelianSheaf Y) :
    Injective ((smallEtalePushforward f).obj (injSeq G).X₂) :=
  Injective.injective_of_adjoint (smallEtalePullbackPushforwardAdjunction f) _

instance injective_map_injSeq_X₂ (G : SmallEtaleAbelianSheaf Y) :
    Injective ((injSeq G).map (smallEtalePushforward f)).X₂ :=
  Injective.injective_of_adjoint (smallEtalePullbackPushforwardAdjunction f) _

attribute [local instance] Ext.subsingleton_of_injective

end WeilConjectures.Etale


