-- Prove2me | Definitions.hex_d3.hex_1d.Def_WeilConjectures_PoincareDuality_CurveTracePairing
-- name    : WeilConjectures_PoincareDuality_CurveTracePairing
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T05:55:39.803629+00:00
-- url     : https://prove2.me/theorems/d31d021d-c186-4489-9105-3c6752efa3d0
-- title:
--   The group $\mathbb Q_\ell/\mathbb Z_\ell$
-- statement:
--   For a prime $\ell$, this file defines the additive group
--   $$\mathbb Q_\ell/\mathbb Z_\ell ,$$
--   the quotient of the additive group of $\ell$-adic numbers by the subgroup of $\ell$-adic integers. It is a divisible $\ell$-primary torsion group, isomorphic to $\varinjlim_\nu\mathbb Z/\ell^{\nu+1}$, and it is the target of the duality pairings with coefficients $\mathbb Z/\ell^{\nu+1}$.
--
--   **Trace duality for an open subscheme.** Let $i\colon Z\to\bar X$ be a closed immersion of schemes, $U=\bar X\setminus i(Z)$ and $j\colon U\to\bar X$ the open immersion of the complement. Write $H^r_c(U,F):=H^r(\bar X,j_!F)$ for an abelian étale sheaf $F$ on $U$, and let $\underline{\mathbb Q_\ell/\mathbb Z_\ell}$ be the constant sheaf.
--
--   - The **cup product** is the biadditive map $H^r_c(U,F)\times\operatorname{Ext}^s(F,\underline{\mathbb Q_\ell/\mathbb Z_\ell})\to H^{r+s}_c(U,\underline{\mathbb Q_\ell/\mathbb Z_\ell})$ obtained by applying $j_!$ (an exact functor) to an extension class and composing in $\operatorname{Ext}$.
--   - Given $d$ and an additive map $\operatorname{Tr}\colon H^{2d}_c(U,\underline{\mathbb Q_\ell/\mathbb Z_\ell})\to\mathbb Q_\ell/\mathbb Z_\ell$, the sheaf $F$ **satisfies trace duality** if for all $r+s=2d$ the map $\operatorname{Ext}^s(F,\underline{\mathbb Q_\ell/\mathbb Z_\ell})\to\operatorname{Hom}(H^r_c(U,F),\mathbb Q_\ell/\mathbb Z_\ell)$, $e\mapsto\operatorname{Tr}(-\cup e)$, is bijective.
--   - The pair $(\bar X,Z)$ **has trace duality in dimension $d$** if one trace map works for every finite locally constant sheaf killed by a power of $\ell$.
--
--   These are statements of hypotheses and data; no duality theorem is asserted here. The definitions make sense for any closed immersion of schemes in universe 0: no properness, smoothness or dimension hypothesis on $\bar X$ is built in, $d$ is a free parameter, and the dual is the group of all additive maps to $\mathbb Q_\ell/\mathbb Z_\ell$.
-- source:
--   Standard: the quotient of the additive group of Mathlib's `ℚ_[ℓ]` by the subgroup `ℤ_[ℓ]`. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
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
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.PreservesLimits
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_33.hex_fa.Def_FiniteFields_Etale_ConstantPullback
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_b6.hex_40.Def_FiniteFields_Etale_FiniteCoefficients
import Definitions.hex_e4.hex_eb.Def_FiniteFields_Etale_FiniteConstantExtension
import Definitions.hex_42.hex_9d.Def_FiniteFields_Etale_FiniteConstantMorphism
import Definitions.hex_e2.hex_e2.Def_FiniteFields_Etale_FiniteEtaleRefinement
import Definitions.hex_0e.hex_e5.Def_FiniteFields_Etale_FiniteLocalSystems
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_b7.hex_d8.Def_WeilConjectures_Etale_ClosedComplement
import Definitions.hex_10.hex_11.Def_WeilConjectures_Etale_ClosedLift
import Definitions.hex_b8.hex_0d.Def_WeilConjectures_Etale_ClosedLiftEq
import Definitions.hex_3e.hex_a6.Def_WeilConjectures_Etale_ClosedPushforward
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_1e.hex_cd.Def_WeilConjectures_Etale_CounitFiber
import Definitions.hex_96.hex_0c.Def_WeilConjectures_Etale_Excision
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

/-! # The group $\mathbb Q_\ell/\mathbb Z_\ell$ -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The additive group `ℚ_[ℓ] / ℤ_[ℓ]`. -/
def QlZl : Type := ℚ_[ℓ] ⧸ (PadicInt.subring ℓ).toAddSubgroup

/-- The additive commutative group structure of `QlZl ℓ`, as a quotient of `ℚ_[ℓ]`. -/
instance QlZl.instAddCommGroup : AddCommGroup (QlZl ℓ) :=
  inferInstanceAs (AddCommGroup (ℚ_[ℓ] ⧸ (PadicInt.subring ℓ).toAddSubgroup))

/-- The group `ℚ_ℓ/ℤ_ℓ` as an object of the category of abelian groups in universe 1. -/
abbrev qAb : Ab.{1} := AddCommGrpCat.of (ULift.{1} (QlZl ℓ))

/-- The constant étale sheaf with value `ℚ_ℓ/ℤ_ℓ` on a scheme. -/
abbrev qSh (X : Scheme.{0}) : SmallEtaleAbelianSheaf X := const X (qAb ℓ)

section Compact

variable {Xb Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i]

instance shriekJCompl_preservesFiniteLimits : PreservesFiniteLimits (shriek (jCompl i)) :=
  shriek_preservesFiniteLimits (jCompl i) i (openCompl_cover i)

/-- Cup product `H^r(X̄, j_! F) × Ext^s(F, ℚ_ℓ/ℤ_ℓ) → H^{r+s}(X̄, j_! ℚ_ℓ/ℤ_ℓ)` for the open complement `j` of a closed immersion. -/
def cupHc (F : SmallEtaleAbelianSheaf (openCompl i).toScheme) (r s d : ℕ) (h : r + s = d) :
    SmallEtaleCohomology Xb ((shriek (jCompl i)).obj F) r →+
      Ext F (qSh ℓ (openCompl i).toScheme) s →+
        SmallEtaleCohomology Xb ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) d :=
  (Ext.bilinearComp _ _ _ r s d h).compl₂
    ((shriek (jCompl i)).mapExtAddHom F (qSh ℓ (openCompl i).toScheme) s)

/-- The sheaf `F` satisfies trace duality for the trace map `Tr`: for all `r + s = 2 * d`, the cup product followed by `Tr` identifies `Ext^s(F, ℚ_ℓ/ℤ_ℓ)` with the dual of `H^r(X̄, j_! F)`. -/
def TraceDuality (d : ℕ)
    (Tr : SmallEtaleCohomology Xb ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) (2 * d)
      →+ QlZl ℓ)
    (F : SmallEtaleAbelianSheaf (openCompl i).toScheme) : Prop :=
  ∀ r s (h : r + s = 2 * d), Function.Bijective
    (fun y : Ext F (qSh ℓ (openCompl i).toScheme) s ↦ Tr.comp ((cupHc ℓ i F r s (2 * d) h).flip y))

/-- There is a trace map on `H^{2d}(X̄, j_! ℚ_ℓ/ℤ_ℓ)` for which every finite locally constant sheaf killed by a power of `ℓ` satisfies trace duality. -/
def HasTraceDuality (d : ℕ) : Prop :=
  ∃ Tr : SmallEtaleCohomology Xb ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) (2 * d)
      →+ QlZl ℓ,
    ∀ F : SmallEtaleAbelianSheaf (openCompl i).toScheme, IsFiniteLocallyConstant F →
      (∃ N : ℕ, (ℓ ^ N) • 𝟙 F = 0) → TraceDuality ℓ i d Tr F

end Compact

end WeilConjectures.PoincareDuality


