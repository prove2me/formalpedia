-- Prove2me | Definitions.hex_c1.hex_b4.Def_WeilConjectures_Etale_SubalgebraFibreProductMapHeavy
-- name    : WeilConjectures_Etale_SubalgebraFibreProductMapHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:12:59.171482+00:00
-- url     : https://prove2.me/theorems/c1b4eee0-3a9e-54be-bef0-a0899a30d982
-- title:
--   Locally constant functions on $\operatorname{Spec}(C\otimes_AK)$ descend to a finite subalgebra
-- statement:
--   Let $A\to C$ be smooth and $K$ an $A$-algebra (universe $u$). For every locally constant function $F$ on $\operatorname{Spec}C\times_{\operatorname{Spec}A}\operatorname{Spec}K$ with values in an abelian group, there is a finite set $S\subseteq K$ of elements integral over $A$ such that $F$ is pulled back from $\operatorname{Spec}C\times\operatorname{Spec}B$ for every subalgebra $B\supseteq S$ (`exists_finset_lcComap`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_ca.hex_0a.Thm_WeilConjectures_Etale_Embed_exists_finset_locallyConstant
import Definitions.hex_21.hex_de.Def_WeilConjectures_Etale_SubalgebraFibreProductMap

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Locally constant functions on $\operatorname{Spec}(C\otimes_AK)$ descend to a finite subalgebra -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

namespace WeilConjectures.Etale.Embed

open HenselPair (specAlg lcComap)

universe u v

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {A C K : Type u} [CommRing A] [CommRing C] [CommRing K] [Algebra A C] [Algebra A K]

variable [Algebra.Smooth A C]

theorem exists_finset_lcComap {M : Type v} [AddCommGroup M]
    (F : LocallyConstant ↥(pullback (specAlg A C) (specAlg A K) : Scheme.{u}) M) :
    ∃ S : Finset K, (∀ s ∈ S, IsIntegral A s) ∧ ∀ B : Subalgebra A K, (↑S : Set K) ⊆ B →
      ∃ F' : LocallyConstant ↥(pullback (specAlg A C) (specAlg A B) : Scheme.{u}) M,
        lcComap M (mapPB (specAlg A C) (specAlg A K) (specAlg A B) (specAlg B K)
          (specAlg_comp_specAlg B)) F' = F := by
  obtain ⟨S, hS, H⟩ := exists_finset_locallyConstant (A := A) (C := C) (K := K)
    (lcComap M (pullbackSpecIso A C K).inv F)
  refine ⟨S, hS, fun B hB ↦ ?_⟩
  obtain ⟨F₀, hF₀⟩ := H B hB
  refine ⟨lcComap M (pullbackSpecIso A C B).hom F₀, ?_⟩
  rw [mapPB_spec, ← HenselPair.lcComap_comp, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, HenselPair.lcComap_comp]
  change lcComap M (pullbackSpecIso A C K).hom
    (F₀.comap ⟨PrimeSpectrum.comap (mapSub A C K B).toRingHom, _⟩) = F
  rw [hF₀, ← HenselPair.lcComap_comp, Iso.hom_inv_id, HenselPair.lcComap_id]

end WeilConjectures.Etale.Embed


