-- Prove2me | Definitions.hex_4b.hex_5a.Def_WeilConjectures_Etale_CartanHeavy1
-- name    : WeilConjectures_Etale_CartanHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T19:14:16.361305+00:00
-- url     : https://prove2.me/theorems/4b5a871b-0413-535b-b127-88ec806293fa
-- title:
--   Gluing closed Čech 0-cochains
-- statement:
--   For an abelian sheaf $G$ on a site and a covering family $\mathcal U$ of $U$, every Čech $0$-cochain $x$ with $dx=0$ comes from a section of $G(U)$ (`exists_glue`): $\check H^0(\mathcal U,G)=G(U)$.
--
--   **Formalization Note.** Companion file of `WeilConjectures_Etale_Cartan`: it holds the results of that file whose proofs use separately published theorems (imported as statements), so that the main file stays free of them.
-- source:
--   Standard (Čech H⁰ of a sheaf); formulation of this project. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_76.hex_97.Def_WeilConjectures_Etale_Cech
import Definitions.hex_74.hex_0d.Def_WeilConjectures_Etale_FreeSheaf
import Theorems.hex_56.hex_86.Thm_WeilConjectures_Etale_Cech_arrows_compatible_of_dC_eq_zero
import Definitions.hex_88.hex_4e.Def_WeilConjectures_Etale_Cartan

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Gluing closed Čech 0-cochains -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian

namespace WeilConjectures.Etale.Cech

universe u

variable {C : Type (u + 1)} [Category.{u} C] [HasFiniteWidePullbacks C]

variable (J : GrothendieckTopology C)

variable {J}

theorem exists_glue (G : Sheaf J AddCommGrpCat.{u + 1}) {U : C} (𝒰 : Family.{u + 1} U)
    (h𝒰 : Sieve.ofArrows 𝒰.V 𝒰.π ∈ J U) (x : Cochain 𝒰 G.obj 0) (hx : dC 𝒰 G.obj 0 x = 0) :
    ∃ g : ToType (G.obj.obj (op U)), ∀ τ, G.obj.map (base 𝒰 τ).op g = x τ := by
  have hS := isSheaf_forget' G _ (ofArrows_base_mem J 𝒰 h𝒰)
  rw [Sieve.ofArrows, ← Presieve.isSheafFor_iff_generate, Presieve.isSheafFor_arrows_iff] at hS
  obtain ⟨g, hg, -⟩ := hS x (arrows_compatible_of_dC_eq_zero G.obj 𝒰 x hx)
  exact ⟨g, hg⟩

end WeilConjectures.Etale.Cech


