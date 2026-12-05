-- Prove2me | Definitions.hex_f3.hex_56.Def_WeilConjectures_Etale_ProperBaseChangeP1GenericHeavy3
-- name    : WeilConjectures_Etale_ProperBaseChangeP1GenericHeavy3
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T14:19:56.240378+00:00
-- url     : https://prove2.me/theorems/f356dab2-8c03-5b39-b227-f353ca4ae12e
-- title:
--   Torsion sheaves as filtered colimits of embeddable sheaves
-- statement:
--   On a locally noetherian $X$ where every constructible torsion sheaf embeds into finite pushforwards, every torsion sheaf is a filtered colimit of such sheaves (`isColimitOfEmbeddableX_of_finitePushforwardEmbedding`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 73.2 (tag 03SA): on a quasi-compact quasi-separated scheme a torsion abelian sheaf is a filtered colimit of constructible abelian sheaves, p. 122. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_16.hex_fa.Def_WeilConjectures_Etale_TorsionColimitGlobalSectionsHeavy2
import Definitions.hex_c8.hex_ab.Def_WeilConjectures_Etale_ProperBaseChangeP1Generic

attribute [local instance] WeilConjectures.Etale.ProperBaseChangeP1.hasFiniteBiproducts_sheafX

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Torsion sheaves as filtered colimits of embeddable sheaves -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.ProperBaseChangeP1

open WeilConjectures.Etale.HenselPair WeilConjectures.Etale.TorsionColim

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {X Z : Scheme.{u}} (i : Z ⟶ X)

attribute [instance] FinDatum.isFinite

theorem isColimitOfEmbeddableX_of_finitePushforwardEmbedding [IsLocallyNoetherian X] (hEmb : FinitePushforwardEmbeddingX X)
    (F : SmallEtaleAbelianSheaf X) (hF : IsTorsionSheaf F) : IsColimitOfEmbeddableX F := by
  obtain ⟨K, _, _, D, c, hc, he, hD⟩ := exists_isColimit_constructible F hF
  exact ⟨K, inferInstance, inferInstance, D, c, hc, he, fun k ↦ hEmb _ (hD k)⟩

end WeilConjectures.Etale.ProperBaseChangeP1


