-- Prove2me | Definitions.hex_59.hex_4b.Def_WeilConjectures_P1Proper_CompleteEssSurjHeavy
-- name    : WeilConjectures_P1Proper_CompleteEssSurjHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T15:14:19.082237+00:00
-- url     : https://prove2.me/theorems/594b966b-16c3-50f5-ad77-4f83dd678b0c
-- title:
--   Extending finite étale covers over a complete noetherian ring
-- statement:
--   Let $R$ be noetherian and $I$-adically complete, and $X$ proper over $R$. Every finite étale $U_0\to X\times_RR/I$ is the restriction of a finite étale $U\to X$.
-- source:
--   Stacks Project, chapter Fundamental Groups of Schemes (chapter PDF compiled 2026-07-14), Lemma 9.1 (tag 0A48), proof, complete Noetherian case, p. 19. Stacks Project, chapter Étale Morphisms of Schemes (chapter PDF compiled 2026-07-14), Theorem 15.2 (tag 039R) and Lemma 14.2 (tag 04DH), p. 16–17. Stacks Project, chapter Cohomology of Schemes (chapter PDF compiled 2026-07-14), Lemma 28.2 (tag 09ZT), p. 75. Stacks Project, chapter More on Morphisms (chapter PDF compiled 2026-07-14), Lemma 3.3 (tag 09ZW), p. 6. Stacks Project, chapter More on Morphisms (chapter PDF compiled 2026-07-14), Lemma 12.3 (tag 0A43), p. 40. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_0c.hex_2d.Def_WeilConjectures_P1Proper_ThickenSystem
import Definitions.hex_b8.hex_4b.Def_WeilConjectures_P1Proper_EtalenessHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Extending finite étale covers over a complete noetherian ring -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.P1Proper

set_option backward.isDefEq.respectTransparency.types false

theorem exists_finiteEtale_of_complete (R : Type) [CommRing R] (I : Ideal R)
    [IsNoetherianRing R] [IsAdicComplete I R]
    {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R)) [IsProper f]
    (U₀ : Scheme.{0}) (g₀ : U₀ ⟶ pullback f (truncSpec R I 0)) [IsFinite g₀] [Etale g₀] :
    ∃ (U : Scheme.{0}) (G : U ⟶ X) (_ : IsFinite G) (_ : Etale G)
      (e : pullback G (pullback.fst f (truncSpec R I 0)) ≅ U₀),
      e.hom ≫ g₀ = pullback.snd G (pullback.fst f (truncSpec R I 0)) := by
  obtain ⟨Y, g, hgf, hge, yn, hY, e₀, he₀⟩ :=
    exists_thickening_system R I X f (truncSpec R I) (fun _ ↦ rfl) (truncTrans R I)
      (truncTrans_comp R I) (truncXn f) (truncXn_fst f) (truncXn_snd f) U₀ g₀
  have := hgf
  have := hge
  obtain ⟨U, G, hG, hGe, e, he₁, -⟩ := exists_finiteEtale_of_thickening_system f Y g yn hY
  refine ⟨U, G, hG, hGe, e 0 ≪≫ e₀, ?_⟩
  rw [Iso.trans_hom, Category.assoc, he₀, he₁]

end WeilConjectures.P1Proper


