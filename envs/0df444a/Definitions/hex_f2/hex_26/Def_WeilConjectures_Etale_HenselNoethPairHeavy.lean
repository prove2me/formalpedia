-- Prove2me | Definitions.hex_f2.hex_26.Def_WeilConjectures_Etale_HenselNoethPairHeavy
-- name    : WeilConjectures_Etale_HenselNoethPairHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:21:42.529002+00:00
-- url     : https://prove2.me/theorems/f226f538-91c3-52d3-8092-afae570026ab
-- title:
--   Flat neighbourhoods of a pair agree with the base modulo every power of $I$
-- statement:
--   With $A\to B$ flat and $\sigma:B\to A/I$ as in the light bundle ($\sigma\circ\varphi$ the projection, $\ker\sigma=IB$), for every $m$: every $y\in B$ is congruent modulo $(IB)^m$ to an element of the image of $A$, and $a\in A$ with image in $(IB)^m$ lies in $I^m$ (`levelwise`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_f3.hex_52.Thm_WeilConjectures_Etale_HenselNoeth_mem_pow_of_algebraMap_mem
import Theorems.hex_99.hex_d3.Thm_WeilConjectures_Etale_HenselNoeth_quot_pow_surj
import Definitions.hex_1c.hex_20.Def_WeilConjectures_Etale_HenselNoethPair

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Flat neighbourhoods of a pair agree with the base modulo every power of $I$ -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits

namespace WeilConjectures.Etale.HenselNoeth

open WeilConjectures.Etale WeilConjectures.Etale.Henselization

universe u

section Levelwise

variable {A B : Type u} [CommRing A] [CommRing B] (I : Ideal A)

lemma levelwise [Algebra A B] [Module.Flat A B] (σ : B →+* A ⧸ I)
    (hσ : σ.comp (algebraMap A B) = Ideal.Quotient.mk I)
    (hker : RingHom.ker σ = I.map (algebraMap A B)) (m : ℕ) :
    (∀ y : B, ∃ a : A, y - algebraMap A B a ∈ I.map (algebraMap A B) ^ m) ∧
      (∀ a : A, algebraMap A B a ∈ I.map (algebraMap A B) ^ m → a ∈ I ^ m) := by
  obtain ⟨h1, h2⟩ := surj_inj_of_ker I _ σ hσ hker
  exact ⟨quot_pow_surj I h1 m, mem_pow_of_algebraMap_mem I h1 h2 m⟩

end Levelwise

end WeilConjectures.Etale.HenselNoeth


