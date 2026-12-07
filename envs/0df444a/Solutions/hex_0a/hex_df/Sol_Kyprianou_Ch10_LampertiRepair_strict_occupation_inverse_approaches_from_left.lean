-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.strict_occupation_inverse_approaches_from_left
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T16:54:32.085486+00:00
-- url     : https://prove2.me/submissions/a64d27ca-e2aa-4190-b833-9a94efebd29c

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas

open Set Filter Kyprianou.Ch10
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (A : Time → Mass) (a s : Time)
    (ha : 0 < a) (hMono : Monotone A)
    (hBelow : ∀ t < a, A t < (s : Mass))
    (hLeft : Tendsto A (𝓝[<] a) (𝓝 (s : Mass))) :
    (∀ v < s, Clock.inverse A (v : Mass) < (a : Mass)) ∧
      Tendsto (fun v : Time => (Clock.inverse A (v : Mass)).toNNReal)
        (𝓝[<] s) (𝓝[<] a) := by
  let θ (v : Time) := Clock.inverse A (v : Mass)
  have hU (v : Time) (hv : v < s) : θ v < (a : Mass) := by
    letI : (𝓝[<] a).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ha⟩
    have H := hLeft.eventually (lt_mem_nhds (ENNReal.coe_lt_coe.mpr hv))
    have hN : ∀ᶠ r : Time in 𝓝[<] a, r ∈ Iio a := self_mem_nhdsWithin
    obtain ⟨r,hr,hAr⟩ := (hN.and H).exists
    have hr' : r < a := hr
    have hrθ : θ v ≤ (r : Mass) := sInf_le (show (r : Mass) ≠ ⊤ ∧ (v : Mass) < A (r : Mass).toNNReal from
      ⟨ENNReal.coe_ne_top,by simpa only [ENNReal.toNNReal_coe] using hAr⟩)
    exact hrθ.trans_lt (ENNReal.coe_lt_coe.mpr hr')
  refine ⟨hU,tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩⟩
  · have H : Tendsto θ (𝓝[<] s) (𝓝 (a : Mass)) := by
      apply tendsto_order.mpr
      refine ⟨?_,?_⟩
      · intro b hb
        obtain ⟨c,hbc,hca⟩ := exists_between hb
        have hc : c ≠ ⊤ := (hca.trans ENNReal.coe_lt_top).ne
        have hca' : c.toNNReal < a := ENNReal.coe_lt_coe.mp (by rwa [ENNReal.coe_toNNReal hc])
        have hab := hBelow c.toNNReal hca'
        have H' : ∀ᶠ v : Time in 𝓝[<] s, A c.toNNReal < (v : Mass) :=
          nhdsWithin_le_nhds (ENNReal.continuous_coe.continuousAt.eventually (lt_mem_nhds hab))
        filter_upwards [H'] with v hv
        apply hbc.trans_le
        apply le_sInf
        intro t ht
        by_contra! h
        have hct : t.toNNReal ≤ c.toNNReal := ENNReal.toNNReal_mono hc h.le
        exact (ht.2.trans_le (hMono hct)).not_ge hv.le
      · intro b hb
        filter_upwards [self_mem_nhdsWithin] with v hv
        exact (hU v hv).trans hb
    simpa only [ENNReal.toNNReal_coe,Function.comp_def] using
      (ENNReal.tendsto_toNNReal ENNReal.coe_ne_top).comp H
  · filter_upwards [self_mem_nhdsWithin] with v hv
    have H := hU v hv
    exact ENNReal.coe_lt_coe.mp (by rwa [ENNReal.coe_toNNReal (H.trans ENNReal.coe_lt_top).ne])

