-- Prove2me | Definitions.hex_66.hex_3c.Def_WeilConjectures_Etale_FinitePushforwardEmbeddingHeavy1
-- name    : WeilConjectures_Etale_FinitePushforwardEmbeddingHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T17:59:42.62838+00:00
-- url     : https://prove2.me/theorems/663c5a11-091b-5cc1-b2d8-9a39f20e7dcd
-- title:
--   Embedding into finite pushforwards from a pointwise injective family, over a general scheme
-- statement:
--   If finitely many morphisms $\chi_l:G\to d_l$.sheaf to finite-pushforward data with finite groups are such that every point has some $\chi_l$ injective on the stalks over it, then `EmbedsInFinitePushforwardsG G` holds (`embedsInFinitePushforwardsG_of_family`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 82.1 (tag 09ZE): on an affine scheme, a class of positive degree on a closed subscheme is killed by an injection of torsion sheaves, p. 148. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_01.hex_5e.Thm_WeilConjectures_Etale_Embed_mono_of_forall_injOver
import Definitions.hex_ff.hex_2c.Def_WeilConjectures_Etale_FinitePushforwardEmbedding

attribute [local instance] WeilConjectures.Etale.EmbedGlobal.hasFiniteBiproducts_smallEtaleAbelianSheaf

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Embedding into finite pushforwards from a pointwise injective family, over a general scheme -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale.TorsionColim

namespace WeilConjectures.Etale.EmbedGlobal

open WeilConjectures.Etale.Embed (InjOver injOver_of_comp mono_of_forall_injOver)

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}}

theorem embedsInFinitePushforwardsG_of_family {G : SmallEtaleAbelianSheaf X} {n : ℕ}
    (d : Fin n → GDatum X) (χ : ∀ l, G ⟶ (d l).sheaf) (hfin : ∀ l, Finite (ToType (d l).M))
    (h : ∀ x, ∃ l, InjOver (χ l) x) : EmbedsInFinitePushforwardsG G := by
  refine ⟨n, d, biproduct.lift χ, WeilConjectures.Etale.Embed.mono_of_forall_injOver _ fun x ↦ ?_, hfin⟩
  obtain ⟨l, hl⟩ := h x
  refine injOver_of_comp (ψ := biproduct.π (fun l ↦ (d l).sheaf) l) ?_
  rw [biproduct.lift_π]
  exact hl

end WeilConjectures.Etale.EmbedGlobal


