-- Prove2me | Definitions.hex_19.hex_07.Def_WeilConjectures_Etale_StalkInjectivitySpreadHeavy1
-- name    : WeilConjectures_Etale_StalkInjectivitySpreadHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:29:02.605278+00:00
-- url     : https://prove2.me/theorems/1907de7c-755b-5629-ae4f-63dc9e7f6c88
-- title:
--   Stalks of a constructible torsion sheaf over a point are one finite group
-- statement:
--   For a constructible torsion sheaf $G$ on $X_{ét}$ and $x\in X$, there is a finite abelian group $E$ isomorphic to the stalk of $G$ at every geometric point over $x$ with separably closed field (`exists_stalk_addEquiv`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_e4.hex_b1.Thm_WeilConjectures_Etale_Embed_exists_locData
import Definitions.hex_d3.hex_41.Def_WeilConjectures_Etale_StalkInjectivitySpread

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Stalks of a constructible torsion sheaf over a point are one finite group -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.Embed

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {W : Scheme.{u}}

theorem exists_stalk_addEquiv {X : Scheme.{u}} {G : SmallEtaleAbelianSheaf X}
    (hG : IsConstructibleTorsion G) (x : X) :
    ∃ E : Ab.{u + 1}, Finite (ToType E) ∧ ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω]
      (s : Spec (.of Ω) ⟶ X), s default = x → Nonempty (ToType ((stk s).obj G) ≃+ ToType E) := by
  obtain ⟨O, -, hxO, hdata⟩ := exists_locData hG x
  obtain ⟨W, q, -, w₂, E, e, hE, -, -, -, hlift⟩ := hdata x hxO (specializes_refl x)
  refine ⟨E, hE, fun Ω _ _ s hs ↦ ?_⟩
  obtain ⟨l, rfl, -⟩ := hlift Ω s hs
  let i₁ := (sheafFiberPullbackIso q l).app G
  let i₂ := (stk l).mapIso e
  exact ⟨(i₁ ≪≫ i₂).addCommGroupIsoToAddEquiv.trans (evLCEquiv E l)⟩

end WeilConjectures.Etale.Embed


