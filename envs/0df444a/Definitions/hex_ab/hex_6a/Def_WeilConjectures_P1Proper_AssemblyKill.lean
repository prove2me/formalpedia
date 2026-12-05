-- Prove2me | Definitions.hex_ab.hex_6a.Def_WeilConjectures_P1Proper_AssemblyKill
-- name    : WeilConjectures_P1Proper_AssemblyKill
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T14:50:15.950162+00:00
-- url     : https://prove2.me/theorems/ab6a6bdc-b5ad-51df-8758-1087417e276e
-- title:
--   Killing classes on the closed fibre of $\mathbb P^1$
-- statement:
--   For a local ring $A$ with maximal ideal $\mathfrak m$ and residue field $\kappa$, $p:\mathbb P^1_A\to\operatorname{Spec}A$ is the projection and $i:\mathbb P^1_\kappa\to\mathbb P^1_A$ the closed fibre. For $i:Z\to X$ and $n\in\mathbb N$, `KillsH1n i n G` says: every class $\xi\in H^1(Z,i^*G)$ is killed by $i^*m$ for some monomorphism $m:G\to G'$ with $nG'=0$. The file introduces `KillsH1n`, `iκ A` (the closed fibre $i$), and the instance that $p\circ\pi$ is proper for $\pi:Y\to\mathbb P^1_A$ finite. It proves that $Y\times_{\mathbb P^1_A}\mathbb P^1_\kappa$ is the closed fibre of $Y$ over $A$, and that geometric points with algebraically closed field lift along finite surjective morphisms.
--
--   **Formalization Note.** This file uses the separately published statement `AlgebraicGeometry.Scheme.Hom.exists_comp_eq_of_isIntegralHom_of_surjective` (imported as a statement).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 85.2 (tag 0A5H) and its proof, p. 161. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ff.hex_2c.Def_WeilConjectures_Etale_FinitePushforwardEmbedding
import Definitions.hex_f8.hex_76.Def_WeilConjectures_Etale_ProperBaseChangeP1
import Definitions.hex_e8.hex_55.Def_WeilConjectures_Etale_TorsionKillingFinitePushforward
import Definitions.hex_81.hex_84.Def_WeilConjectures_P1Proper_Torsor0A5G
import Theorems.hex_16.hex_2e.Thm_AlgebraicGeometry_Scheme_Hom_exists_comp_eq_of_isIntegralHom_of_surjective

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Killing classes on the closed fibre of $\mathbb P^1$ -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.P1Proper.Assembly

open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.P1Proper.FFaith WeilConjectures.P1Proper.Torsor0A5G

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

local instance hasFiniteBiproducts_sheafA (X : Scheme.{0}) :
    HasFiniteBiproducts (SmallEtaleAbelianSheaf X) :=
  Abelian.hasFiniteBiproducts

/-- Every class of `H¹(Z, i^* G)` is killed by a monomorphism into an `n`-torsion sheaf. -/
def KillsH1n {X Z : Scheme.{0}} (i : Z ⟶ X) (n : ℕ) (G : SmallEtaleAbelianSheaf X) : Prop :=
  ∀ ξ : Ext (freeSheaf (smallEtaleSiteTopology Z) (topEtale Z)) ((smallEtalePullback i).obj G) 1,
    ∃ (G' : SmallEtaleAbelianSheaf X) (m : G ⟶ G'), Mono m ∧ n • 𝟙 G' = 0 ∧
      ξ.comp (Ext.mk₀ ((smallEtalePullback i).map m)) (add_zero 1) = 0

variable {X Z : Scheme.{0}} (i : Z ⟶ X) (n : ℕ)

theorem exists_lift_geomPoint {E Y : Scheme.{0}} (p : E ⟶ Y) [IsFinite p]
    (hp : Function.Surjective p.base) (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    (s : Spec (.of Ω) ⟶ Y) : ∃ t : Spec (.of Ω) ⟶ E, t ≫ p = s := by
  have : Surjective p := ⟨hp⟩
  exact Scheme.Hom.exists_comp_eq_of_isIntegralHom_of_surjective p Ω s

variable {A : Type} [CommRing A] [IsNoetherianRing A] [HenselianLocalRing A]

/-- The closed fibre `ℙ¹_κ → ℙ¹_A`. -/
abbrev iκ (A : Type) [CommRing A] [IsLocalRing A] :
    P1 (A ⧸ IsLocalRing.maximalIdeal A) ⟶ P1 A :=
  ProperBaseChangeP1.iP1 (IsLocalRing.maximalIdeal A)

theorem isPullback_fibre {Y : Scheme.{0}} (π : Y ⟶ P1 A) :
    IsPullback (pullback.fst π (iκ A)) (pullback.snd π (iκ A) ≫ P1.π _) (π ≫ P1.π A)
      (ικ A) :=
  ((IsPullback.of_hasPullback π (iκ A)).flip.paste_horiz
    (P1.isPullback_bcMap A (A ⧸ IsLocalRing.maximalIdeal A)).flip).flip

/-- A finite morphism to `ℙ¹_A` composed with the projection is proper. Registered as an instance. -/
instance isProper_comp_π {Y : Scheme.{0}} (π : Y ⟶ P1 A) [IsFinite π] :
    IsProper (π ≫ P1.π A) := inferInstance

end WeilConjectures.P1Proper.Assembly


