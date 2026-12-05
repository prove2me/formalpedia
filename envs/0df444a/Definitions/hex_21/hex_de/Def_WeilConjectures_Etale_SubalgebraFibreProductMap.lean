-- Prove2me | Definitions.hex_21.hex_de.Def_WeilConjectures_Etale_SubalgebraFibreProductMap
-- name    : WeilConjectures_Etale_SubalgebraFibreProductMap
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:09:47.215996+00:00
-- url     : https://prove2.me/theorems/21de4ada-fa04-5f39-9d99-6e2ea3f7c5a0
-- title:
--   The map of fibre products induced by a factorization
-- statement:
--   `mapPB u' g g' h hh`: for $g=g'\circ h$, the map $X\times_ZY\to X\times_ZY'$ induced by $h$. For $A$-algebras $C$, $K$ and a subalgebra $B\subseteq K$, the map $\operatorname{Spec}C\times\operatorname{Spec}K\to\operatorname{Spec}C\times\operatorname{Spec}B$ is the spectrum of $C\otimes_AB\to C\otimes_AK$ (`mapPB_spec`).
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e0.hex_5d.Def_WeilConjectures_Etale_HenselianLocallyConstantSections
import Definitions.hex_1b.hex_8d.Def_WeilConjectures_Etale_IdempotentsSmoothBaseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The map of fibre products induced by a factorization -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

namespace WeilConjectures.Etale.Embed

open HenselPair (specAlg lcComap)

universe u v

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

/-- The map of fibre products `X ×_Z Y → X ×_Z Y'` induced by `h : Y → Y'`. -/
abbrev mapPB {X Y Y' Z : Scheme.{u}} (u' : X ⟶ Z) (g : Y ⟶ Z) (g' : Y' ⟶ Z) (h : Y ⟶ Y')
    (hh : h ≫ g' = g) : pullback u' g ⟶ pullback u' g' :=
  pullback.map u' g u' g' (𝟙 _) h (𝟙 _) (by simp) (by simp [hh])

variable {A C K : Type u} [CommRing A] [CommRing C] [CommRing K] [Algebra A C] [Algebra A K]

lemma specAlg_comp_specAlg (B : Subalgebra A K) :
    specAlg B K ≫ specAlg A B = specAlg A K := by
  rw [← Spec.map_comp]
  congr 1

theorem mapPB_spec (B : Subalgebra A K) :
    mapPB (specAlg A C) (specAlg A K) (specAlg A B) (specAlg B K) (specAlg_comp_specAlg B) =
      (pullbackSpecIso A C K).hom ≫
        Spec.map (CommRingCat.ofHom (mapSub A C K B).toRingHom) ≫ (pullbackSpecIso A C B).inv := by
  apply pullback.hom_ext
  · rw [pullback.lift_fst, Category.comp_id, Category.assoc, Category.assoc,
      pullbackSpecIso_inv_fst, ← Spec.map_comp]
    rw [← pullbackSpecIso_hom_fst A C K]
    congr 2
  · rw [pullback.lift_snd, Category.assoc, Category.assoc, pullbackSpecIso_inv_snd,
      ← Spec.map_comp, ← pullbackSpecIso_hom_snd A C K, Category.assoc, ← Spec.map_comp]
    congr 2

variable [Algebra.Smooth A C]

end WeilConjectures.Etale.Embed


