-- Prove2me | Definitions.hex_5a.hex_ee.Def_WeilConjectures_Etale_TsenEtale
-- name    : WeilConjectures_Etale_TsenEtale
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T04:59:13.327509+00:00
-- url     : https://prove2.me/theorems/5aee3944-0e67-5934-adb3-608495bbc09c
-- title:
--   The étale object $\operatorname{Spec}K$ over itself is final
-- statement:
--   For a field $K$, $\operatorname{Spec}K$ as an étale object over $\operatorname{Spec}K$ is a final object (`etaleObjSelfIsTerminal`).
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_59.hex_ed.Def_WeilConjectures_Etale_FreeTerminal
import Definitions.hex_90.hex_fe.Def_WeilConjectures_Etale_GaloisCartan
import Definitions.hex_ed.hex_44.Def_WeilConjectures_Tsen_Tsen

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The étale object $\operatorname{Spec}K$ over itself is final -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Abelian

namespace WeilConjectures.Etale.GaloisCech

lemma specMap_algebraMap_self (K : Type) [Field K] :
    Spec.map (CommRingCat.ofHom (algebraMap K K)) = 𝟙 (SpecK K) := by
  rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]

lemma etaleObj_self_hom (K : Type) [Field K] :
    (Iso.refl (etaleObj K K).left).hom ≫ (etaleObj K K).hom = (termObj (SpecK K)).hom := by
  rw [Iso.refl_hom, Category.id_comp]
  exact specMap_algebraMap_self K

/-- `Spec K` over itself is a final étale object. -/
def etaleObjSelfIsTerminal (K : Type) [Field K] : IsTerminal (etaleObj K K) :=
  (termIsTerminal (SpecK K)).ofIso
    (MorphismProperty.Over.isoMk (Iso.refl (SpecK K)) (etaleObj_self_hom K))

end WeilConjectures.Etale.GaloisCech


