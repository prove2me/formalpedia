-- Prove2me | Definitions.hex_16.hex_fa.Def_WeilConjectures_Etale_TorsionColimitGlobalSectionsHeavy2
-- name    : WeilConjectures_Etale_TorsionColimitGlobalSectionsHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T10:12:40.71206+00:00
-- url     : https://prove2.me/theorems/16fa5691-1231-5026-aa6f-8e626bf29b00
-- title:
--   Torsion sheaves are filtered colimits of constructible sheaves
-- statement:
--   On a locally noetherian $X$, every torsion abelian sheaf is a filtered colimit of constructible torsion sheaves (`exists_isColimit_constructible`). For $A$ noetherian, if every constructible torsion sheaf on $\operatorname{Spec}A$ embeds into finite pushforwards, every torsion sheaf is a filtered colimit of such sheaves (`isColimitOfEmbeddable_of_finitePushforwardEmbedding`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 73.2 (tag 03SA): on a quasi-compact quasi-separated scheme a torsion abelian sheaf is a filtered colimit of constructible abelian sheaves, p. 122. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6b.hex_e1.Def_WeilConjectures_Etale_TorsionColimitGlobalSectionsHeavy1
import Definitions.hex_0a.hex_bf.Def_WeilConjectures_Etale_TorsionPresentationDiagramHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Torsion sheaves are filtered colimits of constructible sheaves -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.TorsionColim

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}}

theorem exists_isColimit_constructible [IsLocallyNoetherian X] (F : SmallEtaleAbelianSheaf X)
    (hF : HenselPair.IsTorsionSheaf F) :
    ∃ (K : Type (u + 1)) (_ : SmallCategory K) (_ : IsFiltered K)
      (D : K ⥤ SmallEtaleAbelianSheaf X) (c : Cocone D),
      Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ F) ∧ ∀ k, IsConstructibleTorsion (D.obj k) :=
  ⟨Idx F, inferInstance, inferInstance, diagram F, cocone F, nonempty_isColimit_cocone hF,
    ⟨Iso.refl _⟩, isConstructibleTorsion_diagram⟩

end WeilConjectures.Etale.TorsionColim

namespace WeilConjectures.Etale.HenselPair

open WeilConjectures.Etale.TorsionColim

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {A : Type u} [CommRing A] (I : Ideal A)

local notation "𝕏" => Spec (CommRingCat.of A)

theorem isColimitOfEmbeddable_of_finitePushforwardEmbedding [IsNoetherianRing A] (hEmb : FinitePushforwardEmbeddingHyp A)
    (F : SmallEtaleAbelianSheaf 𝕏) (hF : IsTorsionSheaf F) : IsColimitOfEmbeddable F := by
  obtain ⟨K, _, _, D, c, hc, he, hD⟩ := exists_isColimit_constructible F hF
  exact ⟨K, inferInstance, inferInstance, D, c, hc, he, fun k ↦ hEmb _ (hD k)⟩

end WeilConjectures.Etale.HenselPair


