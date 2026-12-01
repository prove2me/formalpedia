-- Prove2me | solution 1 for APFB02.listed_distinction_varies_at_fixed_family
-- status  : ACCEPTED   (prove)
-- author  : @FiniteUniverse
-- created : 2026-12-01T03:54:09.753733+00:00
-- url     : https://prove2.me/submissions/d48a1544-416b-422a-adef-621f1b1b6362

import Definitions.hex_f9.hex_a6.Def_APF_B02_DeclaredInput_r2_whole_proposed

set_option autoImplicit false
open APFB02
universe uG uX uQ uP uR

theorem solution
    {Context : Type uG} {X : Context → Type uX} {Q : Context → Type uQ}
    {P : Context → Type uP} {Record : Context → Type uR}
    (Cont : (g : Context) → X g → Q g → Prop)
    (Delta : (g : Context) → (X g → Bool) → Prop)
    (maintained : (g : Context) → P g → Record g → Prop)
    (sufficient : (g : Context) → P g → (Record g → Prop) →
      {d : X g → Bool // Delta g d} → Prop)
    (usesToRealize : (g : Context) → P g →
      {d : X g → Bool // Delta g d} → (Record g → Prop) → Prop)
    (hB02 : B02SourceMeaning_r2_whole Cont Delta maintained sufficient usesToRealize)
    (g : Context) (members : List {d : X g → Bool // Delta g d})
    (r : {d : X g → Bool // Delta g d}) (hr : r ∉ members)
    (sides : {d : X g → Bool // Delta g d} → Bool) :
    ∃ x y : X g, r.val x = false ∧ r.val y = true ∧
      ∀ d ∈ members, d.val x = sides d ∧ d.val y = sides d := by
  classical
  have prescribed (b : Bool) : ∃ x : X g, r.val x = b ∧
      ∀ d ∈ members, d.val x = sides d := by
    let assignment := fun d => if d = r then b else sides d
    obtain ⟨x, hx⟩ := hB02.2 g (r :: members) assignment
    refine ⟨x, ?_, ?_⟩
    · simpa [assignment] using hx r (.head members)
    · intro d hd
      have hne : d ≠ r := fun eq => hr (eq ▸ hd)
      simpa [assignment, hne] using hx d (.tail r hd)
  obtain ⟨x, hx, hxs⟩ := prescribed false
  obtain ⟨y, hy, hys⟩ := prescribed true
  exact ⟨x, y, hx, hy, fun d hd => ⟨hxs d hd, hys d hd⟩⟩
