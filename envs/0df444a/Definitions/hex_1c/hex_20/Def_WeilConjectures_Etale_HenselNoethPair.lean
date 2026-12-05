-- Prove2me | Definitions.hex_1c.hex_20.Def_WeilConjectures_Etale_HenselNoethPair
-- name    : WeilConjectures_Etale_HenselNoethPair
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:12:49.529168+00:00
-- url     : https://prove2.me/theorems/1c20834b-c11f-5950-973e-b75563bc840b
-- title:
--   Sections over $A/I$ with kernel $IB$ give bijections modulo $I$
-- statement:
--   Let $\varphi:A\to B$ be a ring map, $I\subseteq A$ an ideal and $\sigma:B\to A/I$ a ring map with $\sigma\circ\varphi$ the projection and $\ker\sigma=IB$. Then every $y\in B$ is congruent modulo $IB$ to some $\varphi(a)$, and $\varphi(a)\in IB$ implies $a\in I$ (`surj_inj_of_ker`).
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4d.hex_f4.Def_WeilConjectures_Etale_AdicCompletionFlat
import Definitions.hex_28.hex_ad.Def_WeilConjectures_Etale_HenselizationPairLimit
import Definitions.hex_54.hex_4e.Def_WeilConjectures_Etale_HenselizationPairStacks

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Sections over $A/I$ with kernel $IB$ give bijections modulo $I$ -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits

namespace WeilConjectures.Etale.HenselNoeth

open WeilConjectures.Etale WeilConjectures.Etale.Henselization

universe u

section Levelwise

variable {A B : Type u} [CommRing A] [CommRing B] (I : Ideal A)

lemma surj_inj_of_ker (φ : A →+* B) (σ : B →+* A ⧸ I) (hσ : σ.comp φ = Ideal.Quotient.mk I)
    (hker : RingHom.ker σ = I.map φ) :
    (∀ y : B, ∃ a : A, y - φ a ∈ I.map φ) ∧ (∀ a : A, φ a ∈ I.map φ → a ∈ I) := by
  refine ⟨fun y ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (σ y)
    refine ⟨a, ?_⟩
    rw [← hker, RingHom.mem_ker, map_sub, ← RingHom.comp_apply, hσ, ha, sub_self]
  · rw [← hker, RingHom.mem_ker, ← RingHom.comp_apply, hσ] at ha
    exact Ideal.Quotient.eq_zero_iff_mem.mp ha

end Levelwise

end WeilConjectures.Etale.HenselNoeth


