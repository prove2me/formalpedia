-- Prove2me | solution 1 for stoppedExcursionAdjacentWindowFactorisationV8
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T08:06:09.474914+00:00
-- url     : https://prove2.me/submissions/6c74ca27-1955-4365-8112-39fc0190ba3e

import Definitions.hex_f8.hex_fd.Def_StrictTailRegeneration
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (life : Ω → WithTop NNReal) (term : Ω → Option ExcursionMarkV2)
    (config : Ω → Measure (NNReal × ExcursionMarkV2))
    (hReg : StrictTailRegeneration P life term config)
    (s u : NNReal) (A C : Set (Measure (NNReal × ExcursionMarkV2)))
    (hA : MeasurableSet A) (hC : MeasurableSet C) :
    let prior (r : NNReal) (w : Ω) :=
      (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ r}
    let shifted (w : Ω) :=
      ((config w).restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).map (fun a => (a.1-s,a.2))
    let window (w : Ω) := (shifted w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ u}
    P {w | ((s+u : NNReal) : WithTop NNReal) < life w ∧ prior s w ∈ A ∧ window w ∈ C} =
      P {w | (s : WithTop NNReal) < life w ∧ prior s w ∈ A} *
      P {w | (u : WithTop NNReal) < life w ∧ prior u w ∈ C} := by
  dsimp only
  let E := NNReal × ExcursionMarkV2
  let R : Set E := {a | a.1 ≤ u}
  let B : Set (WithTop NNReal × Option ExcursionMarkV2 × Measure E) :=
    {z | (u : WithTop NNReal) < z.1 ∧ z.2.2.restrict R ∈ C}
  have hR : MeasurableSet R := measurableSet_le measurable_fst measurable_const
  have hF : Measurable (fun m : Measure E => m.restrict R) := by
    apply Measure.measurable_of_measurable_coe
    intro D hD
    simpa only [Measure.restrict_apply hD] using (Measure.measurable_coe (hD.inter hR))
  have hB : MeasurableSet B := (measurableSet_lt measurable_const measurable_fst).inter
    ((hF.comp (measurable_snd.comp measurable_snd)) hC)
  have h := hReg s A B hA hB
  have he (x : WithTop NNReal) :
      ((u : WithTop NNReal) < (if x = ⊤ then ⊤ else ((x.untopD 0-s : NNReal) : WithTop NNReal))) ↔
       ((s+u : NNReal) : WithTop NNReal) < x := by
    by_cases ht : x = ⊤
    · simp only [ht,if_true,WithTop.coe_lt_top]
    · obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp ht
      rw [← hv,if_neg WithTop.coe_ne_top,WithTop.untopD_coe,WithTop.coe_lt_coe,WithTop.coe_lt_coe,
        lt_tsub_iff_right, add_comm]
  let W (w : Ω) : Measure E :=
    (((config w).restrict {a : E | s < a.1}).map (fun a => (a.1-s,a.2))).restrict R
  convert h using 1
  · congr 1
    ext w
    change (_ ∧ _ ∧ _) ↔ ((s : WithTop NNReal) < life w ∧
      (config w).restrict {a : E | a.1 ≤ s} ∈ A ∧
      ((u : WithTop NNReal) < (if life w = ⊤ then ⊤ else (((life w).untopD 0-s : NNReal) : WithTop NNReal)) ∧
        W w ∈ C))
    rw [he]
    have hs : (s : WithTop NNReal) ≤ ((s+u : NNReal) : WithTop NNReal) :=
      WithTop.coe_le_coe.mpr le_self_add
    constructor
    · rintro ⟨hl,ha,hc⟩
      exact ⟨hs.trans_lt hl,ha,hl,hc⟩
    · rintro ⟨_,ha,hl,hc⟩
      exact ⟨hl,ha,hc⟩
  · rfl

