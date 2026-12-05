-- Prove2me | Definitions.hex_e3.hex_2f.Def_WeilConjectures_Etale_HenselianLocallyConstantSectionsHeavy2
-- name    : WeilConjectures_Etale_HenselianLocallyConstantSectionsHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:26:27.242681+00:00
-- url     : https://prove2.me/theorems/e32ffadf-0ce6-5487-a50a-680bfe034615
-- title:
--   Global sections of finite pushforwards of locally constant functions over a henselian pair
-- statement:
--   For a henselian pair $(A,I)$, $\pi:X'\to\operatorname{Spec}A$ finite and an abelian group $M$, the unit map on global sections for $\operatorname{Spec}A/I\to\operatorname{Spec}A$ is bijective for $\pi_*\mathcal{LC}_M$ (`bijective_unitTop_pushforward_LC`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 82.7 (tag 09ZI, Gabber): for a henselian pair $(A,I)$ and a torsion sheaf $F$, $H^q(\operatorname{Spec}A,F)=H^q(\operatorname{Spec}A/I,F|_Z)$, p. 151. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_e5.hex_70.Thm_WeilConjectures_Etale_HenselPair_bijective_unitTop_pushforward_LC_of_isPullback
import Theorems.hex_da.hex_bd.Thm_WeilConjectures_Etale_HenselPair_exists_isPullback_bijective_lcComap

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Global sections of finite pushforwards of locally constant functions over a henselian pair -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.HenselPair

universe u v

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

section Push

variable {A : Type u} [CommRing A] (I : Ideal A) (M : Ab.{u + 1})

theorem bijective_unitTop_pushforward_LC [HenselianRing A I] {X' : Scheme.{u}}
    (π : X' ⟶ Spec (CommRingCat.of A)) [IsFinite π] :
    Function.Bijective (unitTop I ((smallEtalePushforward π).obj (LocConstU.LC M))) := by
  obtain ⟨Z', g', f', h, hg'⟩ := exists_isPullback_bijective_lcComap I π M
  exact bijective_unitTop_pushforward_LC_of_isPullback I M π h hg'

end Push

end WeilConjectures.Etale.HenselPair


