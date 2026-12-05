-- Prove2me | Definitions.hex_3a.hex_39.Def_WeilConjectures_P1Proper_ApproxE6StrictHeavy1
-- name    : WeilConjectures_P1Proper_ApproxE6StrictHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T08:59:36.452891+00:00
-- url     : https://prove2.me/theorems/3a39fadb-35af-5b56-9045-742c31685edc
-- title:
--   Finite étale covers of a closed fibre descend to a finitely generated residue algebra
-- statement:
--   For a local ring $A$ with residue field $\kappa$ and a morphism $f:X\to\operatorname{Spec}A$, $X_0=X\times_A\kappa$ denotes the closed fibre. Let $X\to X'$ be a cartesian square over a local map $\varphi:A'\to A$, $A'$ noetherian, $X'$ proper over $A'$. For every finite étale $U_0\to X_0$ there are a finitely generated $\kappa(A')$-algebra $C$ with $\tau:C\to\kappa(A)$, and a finite étale cover of $X'_0\times_{\kappa(A')}C$ whose pullback along $X_0\to X'_0\times_{\kappa(A')}C$ is $U_0$.
--
--   **Formalization Note.** This file uses the separately published statement `WeilConjectures.P1Proper.LimitDescent.exists_finiteEtale_descent` (imported as a statement).
-- source:
--   Stacks Project, chapter Limits of Schemes (chapter PDF compiled 2026-07-14), Lemmas 8.3, 8.10 and 10.1 (tags 01ZO, 07RP, 01ZM), p. 19–25. Stacks Project, chapter Fundamental Groups of Schemes (chapter PDF compiled 2026-07-14), Lemma 9.1 (tag 0A48), proof, henselian Noetherian G-ring case, p. 19–20. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a7.hex_97.Def_WeilConjectures_ArtinApprox_AlgPSCompletion
import Definitions.hex_0d.hex_20.Def_WeilConjectures_ArtinApprox_ChainRule
import Definitions.hex_d0.hex_9f.Def_WeilConjectures_ArtinApprox_Induction
import Definitions.hex_0f.hex_fc.Def_WeilConjectures_ArtinApprox_Lemma512
import Definitions.hex_03.hex_1c.Def_WeilConjectures_ArtinApprox_Lemma512Generic
import Definitions.hex_84.hex_50.Def_WeilConjectures_ArtinApprox_Lemma512Restrict
import Definitions.hex_f0.hex_d6.Def_WeilConjectures_ArtinApprox_PolyCoeffs
import Definitions.hex_05.hex_5e.Def_WeilConjectures_ArtinApprox_ReductionMain
import Definitions.hex_63.hex_76.Def_WeilConjectures_ArtinApprox_ReductionPoint
import Definitions.hex_d4.hex_4e.Def_WeilConjectures_ArtinApprox_Tougeron
import Definitions.hex_ed.hex_a2.Def_WeilConjectures_Etale_StrictHenselization
import Definitions.hex_6b.hex_9d.Def_WeilConjectures_P1Proper_ApproxE6
import Definitions.hex_e9.hex_f7.Def_WeilConjectures_P1Proper_ApproxE6Complete
import Definitions.hex_f9.hex_aa.Def_WeilConjectures_P1Proper_ClosedFibreFiniteCovers
import Definitions.hex_94.hex_c3.Def_WeilConjectures_P1Proper_Etaleness
import Definitions.hex_d4.hex_20.Def_WeilConjectures_P1Proper_LimitDescent
import Definitions.hex_0c.hex_2d.Def_WeilConjectures_P1Proper_ThickenSystem
import Theorems.hex_6d.hex_5a.Thm_WeilConjectures_P1Proper_LimitDescent_exists_finiteEtale_descent
import Definitions.hex_1e.hex_d8.Def_WeilConjectures_P1Proper_ApproxE6Strict

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Finite étale covers of a closed fibre descend to a finitely generated residue algebra -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing

namespace WeilConjectures.P1Proper.ApproxE6

open WeilConjectures.P1Proper WeilConjectures.P1Proper.FFaith WeilConjectures.P1Proper.LimitDescent WeilConjectures.ArtinApprox

set_option backward.isDefEq.respectTransparency.types false

universe u

section Abstract

variable {A A' : Type u} [CommRing A] [IsLocalRing A] [CommRing A'] [IsLocalRing A']

theorem exists_fibre_descent [IsNoetherianRing A'] (φ : A' →+* A) [IsLocalHom φ]
    {X X' : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of A)} {f' : X' ⟶ Spec (CommRingCat.of A')}
    [IsProper f'] {a : X ⟶ X'} (sqa : IsPullback a f f' (Spec.map (CommRingCat.ofHom φ)))
    {U₀ : Scheme.{u}} (q₀ : U₀ ⟶ fibre f) [IsFinite q₀] [AlgebraicGeometry.Etale q₀] :
    letI := (ResidueField.map φ).toAlgebra
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra (ResidueField A') C)
      (_ : Algebra.FiniteType (ResidueField A') C) (τ : C →ₐ[ResidueField A'] ResidueField A)
      (Y : Scheme.{u}) (pY : Y ⟶ fibre f') (sY : Y ⟶ Spec (CommRingCat.of C)),
      IsPullback pY sY (pullback.snd f' (ικ A'))
        (Spec.map (CommRingCat.ofHom (algebraMap (ResidueField A') C))) ∧
      ∃ (ρ : fibre f ⟶ Y) (U_C : Scheme.{u}) (gC : U_C ⟶ Y) (π : U₀ ⟶ U_C),
        ρ ≫ pY = fibreHom φ f f' a sqa.w ∧
        ρ ≫ sY = pullback.snd f (ικ A) ≫ Spec.map (CommRingCat.ofHom τ.toRingHom) ∧
        IsFinite gC ∧ AlgebraicGeometry.Etale gC ∧ IsPullback π q₀ gC ρ := by
  let _ : Algebra (ResidueField A') (ResidueField A) := (ResidueField.map φ).toAlgebra
  exact WeilConjectures.P1Proper.LimitDescent.exists_finiteEtale_descent (A := ResidueField A') (B := ResidueField A)
    (pullback.snd f' (ικ A')) (isPullback_fibreHom φ sqa) q₀

end Abstract

end WeilConjectures.P1Proper.ApproxE6


