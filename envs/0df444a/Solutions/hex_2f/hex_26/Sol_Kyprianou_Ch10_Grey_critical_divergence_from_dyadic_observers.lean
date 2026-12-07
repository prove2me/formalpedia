-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.critical_divergence_from_dyadic_observers
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T04:46:59.89807+00:00
-- url     : https://prove2.me/submissions/0cac987e-0502-42b9-857d-617eb81aee14

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Theorems.hex_b4.hex_eb.Thm_Kyprianou_Ch10_Grey_critical_divergence_on_countable_times
import Theorems.hex_c2.hex_45.Thm_AvramDividend_Classical_dyadic_ceiling_time_ge_nnreal
import Theorems.hex_5c.hex_6d.Thm_AvramDividend_Classical_dyadic_ceiling_nnreal_tendsto

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (IsPopulationConditioning)

theorem solution {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (T : Mechanism.Parameters) (hM : HasPathMarkov Y) (hT : HasIdentifiedMechanism Y T)
    (x : Time) (hx : 0 < x) (C : Conditioning.CandidateLaw Ω)
    (hC : IsPopulationConditioning Y 0 x C)
    (hS : (⨅ n : ℕ, Y.law x {w | Y.process ((n : Time)+1) w ≠ 0}) = 0)
    (hRC : ∀ᵐ w ∂C.tilted, ∀ t : Time,
      Tendsto (fun s : Time => Y.process s w) (nhdsWithin t (Ici t)) (nhds (Y.process t w))) :
    ∀ᵐ w ∂C.tilted, Tendsto (fun t : Time => Y.process t w) atTop (nhds ⊤) := by
  let D := fun j : ℕ × ℕ => (j.1 : Time) / (2 : Time)^j.2
  let S := range D
  have hObs := Kyprianou.Ch10.Grey.critical_divergence_on_countable_times
    Y T hM hT x hx C hC hS S (countable_range D)
  filter_upwards [hObs,hRC] with w hw hcont
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨b,hb⟩ := ENNReal.exists_nat_gt ha.ne
    obtain ⟨n,hn⟩ := hw b
    filter_upwards [eventually_ge_atTop ((n : Time)+1)] with t ht
    refine hb.trans_le ?_
    let d := fun j : ℕ => (Nat.ceil ((t : ℝ)*(2 : ℝ)^j) : Time) / (2 : Time)^j
    have hge (j : ℕ) : t ≤ d j := AvramDividend.Classical.dyadic_ceiling_time_ge_nnreal t j
    have hd : Tendsto d atTop (nhdsWithin t (Ici t)) :=
      tendsto_nhdsWithin_iff.mpr ⟨AvramDividend.Classical.dyadic_ceiling_nnreal_tendsto t,
        Eventually.of_forall hge⟩
    apply ge_of_tendsto ((hcont t).comp hd)
    exact Eventually.of_forall fun j => by
      have hh := hn (d j) ⟨(Nat.ceil ((t : ℝ)*(2 : ℝ)^j),j),rfl⟩ (ht.trans (hge j))
      simpa [Function.comp_apply] using hh.le
  · simp
