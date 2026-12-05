-- Prove2me | Definitions.hex_d5.hex_c0.Def_WeilConjectures_Etale_FinitePushforwardEmbeddingHeavy2
-- name    : WeilConjectures_Etale_FinitePushforwardEmbeddingHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T18:38:04.210304+00:00
-- url     : https://prove2.me/theorems/d5c0a240-98e1-541e-839c-b9239732de96
-- title:
--   Constructible torsion sheaves on a noetherian scheme embed into finite pushforwards
-- statement:
--   For a noetherian scheme $X$ and a constructible torsion sheaf $G$, there are finitely many finite morphisms $f_l:Y_l\to X$, finite abelian groups $M_l$ and a monomorphism $G\to\bigoplus_lf_{l*}\underline{M_l}$; in particular this holds on the projective line over a noetherian ring. This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 82.1 (tag 09ZE): on an affine scheme, a class of positive degree on a closed subscheme is killed by an injection of torsion sheaves, p. 148. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_74.hex_7d.Thm_WeilConjectures_Etale_EmbedGlobal_embedsInFinitePushforwardsG_of_isConstructibleTorsion

attribute [local instance] WeilConjectures.Etale.EmbedGlobal.hasFiniteBiproducts_smallEtaleAbelianSheaf

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Constructible torsion sheaves on a noetherian scheme embed into finite pushforwards -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale.TorsionColim

namespace WeilConjectures.Etale.EmbedGlobal



universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}}

theorem exists_mono_finitePushforwards_of_isConstructibleTorsion [IsNoetherian X] (G : SmallEtaleAbelianSheaf X)
    (hG : IsConstructibleTorsion G) :
    ∃ (n : ℕ) (Y : Fin n → Scheme.{u}) (f : ∀ l, Y l ⟶ X) (_ : ∀ l, IsFinite (f l))
      (M : Fin n → Ab.{u + 1}) (_ : ∀ l, Finite (ToType (M l)))
      (φ : G ⟶ ⨁ fun l ↦ (smallEtalePushforward (f l)).obj (const (Y l) (M l))), Mono φ := by
  obtain ⟨n, d, φ, hφ, hfin⟩ := embedsInFinitePushforwardsG_of_isConstructibleTorsion G hG
  exact ⟨n, fun l ↦ (d l).Y, fun l ↦ (d l).f, fun l ↦ (d l).isFinite, fun l ↦ (d l).M, hfin, φ, hφ⟩

theorem embedsInFinitePushforwardsG_projLine (A : Type u) [CommRing A] [IsNoetherianRing A]
    (G : SmallEtaleAbelianSheaf (ProjLine.P1 A)) (hG : IsConstructibleTorsion G) :
    EmbedsInFinitePushforwardsG G :=
  embedsInFinitePushforwardsG_of_isConstructibleTorsion G hG

end WeilConjectures.Etale.EmbedGlobal


