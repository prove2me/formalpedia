-- Prove2me | solution 1 for KidneyCore.lemma_10
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T03:59:45.94586+00:00
-- url     : https://prove2.me/submissions/c22d1d6c-ec43-4be0-b578-c9495b9e8c21

import Definitions.hex_88.hex_6c.Def_KidneyCore_IsIndependentOddCycleNumber
import Definitions.hex_ec.hex_9a.Def_KidneyCore_HasTypeRepresentation

open KidneyCore

theorem solution {V : Type*} (G : CompatibilityGraph V) (t ν : ℕ)
    (htype : HasTypeRepresentation G t)
    (hν : IsIndependentOddCycleNumber G ν) :
    ν ≤ t := by
  obtain ⟨T, hT, hcard, label, hlab⟩ := htype
  obtain ⟨⟨F, hF⟩, -⟩ := hν
  subst hF
  have h0 : ∀ a : Fin F.count, 0 < (F.cycle a).length := fun a => by
    have := (F.cycle a).length_ge_three; omega
  let f : Fin F.count → T := fun a => label ((F.cycle a).vertex ⟨0, h0 a⟩)
  have hf : Function.Injective f := by
    intro a b hab
    by_contra hne
    -- vertex 0 of cycle a and vertex 0 of cycle b share a label
    set x := (F.cycle a).vertex ⟨0, h0 a⟩
    set x' := (F.cycle b).vertex ⟨0, h0 b⟩
    set y := (F.cycle a).vertex (cyclicSucc (h0 a) ⟨0, h0 a⟩)
    have hmut : MutuallyCompatible G x y := (F.cycle a).compatible ⟨0, h0 a⟩
    have hmut' : MutuallyCompatible G x' y := by
      refine ⟨(hlab x y x' y hab rfl).1 hmut.1, (hlab y x y x' rfl hab).1 hmut.2⟩
    exact F.no_cross_edge b a ⟨0, h0 b⟩ _ (Ne.symm hne) hmut'
  have := Nat.card_le_card_of_injective f hf
  simpa [hcard] using this

