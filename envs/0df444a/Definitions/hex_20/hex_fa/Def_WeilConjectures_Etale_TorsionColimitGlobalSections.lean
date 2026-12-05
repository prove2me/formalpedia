-- Prove2me | Definitions.hex_20.hex_fa.Def_WeilConjectures_Etale_TorsionColimitGlobalSections
-- name    : WeilConjectures_Etale_TorsionColimitGlobalSections
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T08:59:28.167959+00:00
-- url     : https://prove2.me/theorems/20fa0388-c3ec-5a5e-b5cc-60600cb10e13
-- title:
--   Surjectivity on global sections over a henselian pair passes to filtered colimits
-- statement:
--   Let $A$ be a ring and $I$ an ideal; consider the unit map $F(\operatorname{Spec}A)\to(i^{*}F)(\operatorname{Spec}A/I)$ on global sections, $i:\operatorname{Spec}A/I\to\operatorname{Spec}A$.
--   - If a sheaf $c$ is a filtered colimit of sheaves $D_k$ for which this map is surjective, it is surjective for $c$ (`surjective_unitTop_of_isColimitL`).
--   - `IsColimitOfEmbeddable F`: $F$ is isomorphic to a filtered colimit of sheaves each embedding into a finite sum of finite pushforwards.
--   - `FinitePushforwardEmbeddingHyp A`: every constructible torsion sheaf on $\operatorname{Spec}A$ embeds into a finite sum of sheaves $f_*\underline M$ with $f$ finite.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 82.7 (tag 09ZI, Gabber): for a henselian pair $(A,I)$ and a torsion sheaf $F$, $H^q(\operatorname{Spec}A,F)=H^q(\operatorname{Spec}A/I,F|_Z)$, p. 151. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_21.hex_f1.Def_FiniteFields_Etale_ConstructibleSerreComplement
import Definitions.hex_15.hex_44.Def_FiniteFields_Etale_StratificationComplement
import Definitions.hex_92.hex_de.Def_WeilConjectures_Etale_ColimitLocalCriterion
import Definitions.hex_6f.hex_9c.Def_WeilConjectures_Etale_EtaleGenericFinitenessSchemes
import Definitions.hex_be.hex_6d.Def_WeilConjectures_Etale_FiniteEtaleAlgebraSplitting
import Definitions.hex_1f.hex_16.Def_WeilConjectures_Etale_FiniteEtaleSplitting
import Definitions.hex_23.hex_1b.Def_WeilConjectures_Etale_FiniteStrataStratification
import Definitions.hex_ae.hex_34.Def_WeilConjectures_Etale_GeneratorSheaves
import Definitions.hex_2a.hex_ae.Def_WeilConjectures_Etale_HenselianGlobalSections
import Definitions.hex_2e.hex_e3.Def_WeilConjectures_Etale_SheafifiedColimitSections
import Definitions.hex_6b.hex_b1.Def_WeilConjectures_Etale_SplitCovers
import Definitions.hex_3f.hex_94.Def_WeilConjectures_Etale_TorsionPresentationDiagram

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Surjectivity on global sections over a henselian pair passes to filtered colimits -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.HenselPair

open WeilConjectures.Etale.TorsionColim

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {A : Type u} [CommRing A] (I : Ideal A)

local notation "𝕏" => Spec (CommRingCat.of A)

theorem surjective_unitTop_of_isColimitL {K : Type (u + 1)} [SmallCategory K] [IsFiltered K]
    (D : K ⥤ SmallEtaleAbelianSheaf 𝕏) (c : Cocone D) (hc : IsColimit c)
    (hD : ∀ k, Function.Surjective (unitTop I (D.obj k))) :
    Function.Surjective (unitTop I c.pt) := by
  have := FilteredColimL.preservesColimit_pullback_sections_etale (specMk I) D (topZ I)
  have hc' := isColimitOfPreserves (secZ I) hc
  intro t
  obtain ⟨k, y, rfl⟩ := Concrete.isColimit_exists_rep _ hc' t
  obtain ⟨x, rfl⟩ := hD k y
  exact ⟨(c.ι.app k).hom.app _ x, unitTop_naturality I _ _⟩

/-- The sheaf is a filtered colimit of sheaves embedding into finite pushforwards. -/
def IsColimitOfEmbeddable (F : SmallEtaleAbelianSheaf 𝕏) : Prop :=
  ∃ (K : Type (u + 1)) (_ : SmallCategory K) (_ : IsFiltered K)
    (D : K ⥤ SmallEtaleAbelianSheaf 𝕏) (c : Cocone D),
      Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ F) ∧ ∀ k, EmbedsInFinitePushforwards (D.obj k)

variable (A) in

/-- Every constructible torsion sheaf on `Spec A` embeds into finite pushforwards. -/
def FinitePushforwardEmbeddingHyp : Prop :=
  ∀ G : SmallEtaleAbelianSheaf 𝕏, IsConstructibleTorsion G → EmbedsInFinitePushforwards G

end WeilConjectures.Etale.HenselPair


