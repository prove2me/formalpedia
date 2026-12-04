-- Prove2me | solution 1 for strictUpcrossingPositiveOvershootSelectsUniqueTimeV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T13:06:51.258378+00:00
-- url     : https://prove2.me/submissions/f89a0a60-3c59-4c3b-b905-024b608021f5

import Definitions.hex_f5.hex_06.Def_Kyprianou_Ch07_QuintuplePrePassageObservables
open Set
open scoped NNReal
set_option autoImplicit false

theorem solution
    {Ω : Type} (X : NNReal → Ω → Real) (w : Ω)
    (x : Real) (h0 : X 0 w ≤ x) (t : NNReal) :
    let death : Ω → WithTop NNReal := fun _ => ⊤
    (Kyprianou.Ch05.PassageFinite X death x w ∧
      Kyprianou.Ch05.passageFiniteTime X death x w = t ∧ x < X t w) ↔
    (0 < t ∧ x < X t w ∧ ∀ s < t, X s w ≤ x) := by
  dsimp only
  let C : Set (WithTop NNReal) := (fun s : NNReal => (s : WithTop NNReal)) ''
    {s : NNReal | 0 < s ∧ (s : WithTop NNReal) < ⊤ ∧ x < X s w}
  have hb : BddBelow C := ⟨0,fun _ _ => bot_le⟩
  change (sInf C ≠ ⊤ ∧ (sInf C).untopD 0 = t ∧ x < X t w) ↔ _
  constructor
  · rintro ⟨hfin,he,hvt⟩
    have hpos : 0 < t := pos_of_ne_zero (fun e => (not_lt_of_ge (e ▸ h0)) hvt)
    have hsInf : sInf C = (t : WithTop NNReal) := by
      obtain ⟨q,hq⟩ := WithTop.ne_top_iff_exists.mp hfin
      have htq : q = t := by
        simpa only [← hq, WithTop.untopD_coe] using he
      exact hq.symm.trans (congrArg (fun r : NNReal => (r : WithTop NNReal)) htq)
    refine ⟨hpos,hvt,fun s hs => le_of_not_gt ?_⟩
    intro hvs
    have hspos : 0 < s := pos_of_ne_zero (fun e => (not_lt_of_ge (e ▸ h0)) hvs)
    have hmem : (s : WithTop NNReal) ∈ C :=
      ⟨s,⟨hspos,WithTop.coe_lt_top _,hvs⟩,rfl⟩
    have hc := csInf_le hb hmem
    rw [hsInf] at hc
    exact (not_le_of_gt hs) (WithTop.coe_le_coe.mp hc)
  · rintro ⟨ht,hxt,hpre⟩
    have hmem : (t : WithTop NNReal) ∈ C :=
      ⟨t,⟨ht,WithTop.coe_lt_top _,hxt⟩,rfl⟩
    have hl : (t : WithTop NNReal) ≤ sInf C := by
      apply le_csInf ⟨_,hmem⟩
      rintro _ ⟨s,⟨_,_,hs⟩,rfl⟩
      exact WithTop.coe_le_coe.mpr (le_of_not_gt (fun hst => (not_lt_of_ge (hpre s hst)) hs))
    have he : sInf C = (t : WithTop NNReal) := le_antisymm (csInf_le hb hmem) hl
    rw [he]
    exact ⟨WithTop.coe_ne_top,WithTop.untopD_coe _ _,hxt⟩
