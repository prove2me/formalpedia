-- Prove2me | Definitions.hex_c2.hex_91.Def_WeilConjectures_Etale_StalkwiseInjectivityHeavy
-- name    : WeilConjectures_Etale_StalkwiseInjectivityHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T08:59:07.747382+00:00
-- url     : https://prove2.me/theorems/c2918f5e-2513-5fe3-aa1d-9ad9864ece71
-- title:
--   Embedding into finite pushforwards from a pointwise injective family
-- statement:
--   Let $A$ be a ring, $G$ an abelian sheaf on $(\operatorname{Spec}A)_{ét}$, and $\chi_l:G\to\pi_{l*}\underline{M_l}$ finitely many morphisms to finite-pushforward data. If every point $x$ has some $l$ with $\chi_l$ injective on the stalks over $x$, then $G$ embeds into a finite direct sum of finite pushforwards (`embedsInFinitePushforwards_of_family`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 82.1 (tag 09ZE): on an affine scheme, a class of positive degree on a closed subscheme is killed by an injection of torsion sheaves, p. 148. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_01.hex_5e.Thm_WeilConjectures_Etale_Embed_mono_of_forall_injOver

attribute [local instance] WeilConjectures.Etale.Embed.hasFiniteBiproducts_sheaf

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Embedding into finite pushforwards from a pointwise injective family -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.Embed

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

section Unit

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] {L : C ⥤ D} {R : D ⥤ C}
  (adj : L ⊣ R) {Fx : C ⥤ E} {Fy : D ⥤ E} (α : L ⋙ Fy ≅ Fx)

end Unit

variable {X : Scheme.{u}}

theorem embedsInFinitePushforwards_of_family {A : Type u} [CommRing A]
    {G : SmallEtaleAbelianSheaf (Spec (CommRingCat.of A))} {n : ℕ}
    (d : Fin n → HenselPair.FinitePushforwardDatum A) (χ : ∀ l, G ⟶ (d l).sheaf)
    (h : ∀ x, ∃ l, InjOver (χ l) x) : HenselPair.EmbedsInFinitePushforwards G := by
  refine ⟨n, d, biproduct.lift χ, WeilConjectures.Etale.Embed.mono_of_forall_injOver _ fun x ↦ ?_⟩
  obtain ⟨l, hl⟩ := h x
  refine injOver_of_comp (ψ := biproduct.π (fun l ↦ (d l).sheaf) l) ?_
  rw [biproduct.lift_π]
  exact hl

end WeilConjectures.Etale.Embed


