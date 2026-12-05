-- Prove2me | Definitions.hex_cc.hex_4d.Def_WeilConjectures_Etale_TorsionClassKillingHeavy2
-- name    : WeilConjectures_Etale_TorsionClassKillingHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T18:56:13.006389+00:00
-- url     : https://prove2.me/theorems/cc4d5c3e-fc17-5401-bb1e-8e3a4235c243
-- title:
--   Constructible torsion sheaves have the killing property
-- statement:
--   Let $A$ be a noetherian ring, $I$ an ideal and $n\in\mathbb N$. Assume `CoverKills B (IB) n M` for every finite $A$-algebra $B$ which is a domain and every finite abelian group $M$. Then every constructible torsion sheaf $G$ on $(\operatorname{Spec}A)_{ét}$ satisfies `KillsH I n G` (`killsH_of_constructible`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 82.1 (tag 09ZE): on an affine scheme, a class of positive degree on a closed subscheme is killed by an injection of torsion sheaves, p. 148. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_22.hex_c4.Thm_WeilConjectures_Etale_B7_killsH_biproduct
import Theorems.hex_ae.hex_af.Thm_WeilConjectures_Etale_B7_killsH_pushforward_of_domain
import Definitions.hex_d5.hex_c0.Def_WeilConjectures_Etale_FinitePushforwardEmbeddingHeavy2

attribute [local instance] WeilConjectures.Etale.B7.hasFiniteBiproducts_smallEtaleAbelianSheaf

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Constructible torsion sheaves have the killing property -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale TensorProduct

namespace WeilConjectures.Etale.B7

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

open TorsionKilling

variable {A : Type u} [CommRing A] (I : Ideal A)

theorem killsH_of_constructible [IsNoetherianRing A] (n : ℕ)
    (hdom : ∀ (B : Type u) [CommRing B] [IsDomain B] [Algebra A B] [Module.Finite A B]
      (M : Ab.{u + 1}) [Finite (ToType M)], CoverKills B (I.map (algebraMap A B)) n M)
    (G : SmallEtaleAbelianSheaf (Spec (CommRingCat.of A)))
    (hG : IsConstructibleTorsion G) : KillsH I n G := by
  obtain ⟨r, Y, f, hf, M, hM, φ, hφ⟩ := EmbedGlobal.exists_mono_finitePushforwards_of_isConstructibleTorsion G hG
  refine killsH_of_mono I φ (WeilConjectures.Etale.B7.killsH_biproduct I _ fun l ↦ ?_)
  have := hf l
  have := hM l
  exact WeilConjectures.Etale.B7.killsH_pushforward_of_domain I n hdom (f l) (M l)

end WeilConjectures.Etale.B7


