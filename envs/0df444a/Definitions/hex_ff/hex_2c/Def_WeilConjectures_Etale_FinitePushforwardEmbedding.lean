-- Prove2me | Definitions.hex_ff.hex_2c.Def_WeilConjectures_Etale_FinitePushforwardEmbedding
-- name    : WeilConjectures_Etale_FinitePushforwardEmbedding
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T14:20:06.386484+00:00
-- url     : https://prove2.me/theorems/ff2c6c3e-061a-5a8f-b3f1-d45e0a3c5655
-- title:
--   Embedding into finite pushforwards over a general scheme
-- statement:
--   For a scheme $X$ (universe $u$), `EmbedsInFinitePushforwardsG F` says: there are finitely many data $d_l$ (finite morphisms $Y_l\to X$ with finite abelian groups $M_l$) and a monomorphism $F\to\bigoplus_l d_l$.sheaf. The projective line over a noetherian ring is a noetherian scheme (instance `isNoetherian_P1`).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 82.1 (tag 09ZE): on an affine scheme, a class of positive degree on a closed subscheme is killed by an injection of torsion sheaves, p. 148. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1f.hex_d3.Def_WeilConjectures_Etale_SmallGenerators
import Definitions.hex_20.hex_fa.Def_WeilConjectures_Etale_TorsionColimitGlobalSections
import Definitions.hex_7f.hex_82.Def_WeilConjectures_ProjectiveLine

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Embedding into finite pushforwards over a general scheme -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale.TorsionColim

namespace WeilConjectures.Etale.EmbedGlobal



universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

local instance hasFiniteBiproducts_smallEtaleAbelianSheaf (X : Scheme.{u}) :
    HasFiniteBiproducts (SmallEtaleAbelianSheaf X) :=
  Abelian.hasFiniteBiproducts

variable {X : Scheme.{u}}

/-- The sheaf embeds into a finite direct sum of pushforwards of finite constant sheaves along finite morphisms. -/
def EmbedsInFinitePushforwardsG (F : SmallEtaleAbelianSheaf X) : Prop :=
  ∃ (n : ℕ) (d : Fin n → GDatum X) (φ : F ⟶ ⨁ fun l ↦ (d l).sheaf),
    Mono φ ∧ ∀ l, Finite (ToType (d l).M)

/-- The projective line over a noetherian ring is noetherian. Registered as an instance. -/
instance isNoetherian_P1 (A : Type u) [CommRing A] [IsNoetherianRing A] :
    IsNoetherian (ProjLine.P1 A) := by
  have := LocallyOfFiniteType.isLocallyNoetherian (ProjLine.P1.π A)
  have := QuasiCompact.compactSpace_of_compactSpace (ProjLine.P1.π A)
  exact {}

end WeilConjectures.Etale.EmbedGlobal


