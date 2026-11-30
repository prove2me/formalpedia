-- Prove2me | Definitions.hex_be.hex_3c.Def_SourceProof_27cd69ca80d6c18aaca80d6a_BM8fd8dc52
-- name    : SourceProof_27cd69ca80d6c18aaca80d6a_BM8fd8dc52
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:22:35.632296+00:00
-- url     : https://prove2.me/theorems/be3c2147-1d98-491b-80ff-bb615b95e3bc
-- title:
--   Source proof: holder With extend
-- statement:
--   This module preserves the source proof of holder With extend in the Topology development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Topology.lean#L22-L39

import Definitions.hex_ec.hex_9d.Def_SourceProof_f4de4ecf87e8974da537fe0c
import Mathlib.Topology.MetricSpace.HolderNorm


@[expose] public section

open Bornology Filter

open scoped NNReal ENNReal Topology

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] [CompleteSpace Y]
    {C r : ℝ≥0} {s : Set X} {f : s → Y}

namespace Dense
theorem _root_.Prove2MeSourceProof.h_27cd69ca80d6c18aaca80d6a (hs : Dense s) (hf : HolderWith C r f) (hr : 0 < r) :
    HolderWith C r (hs.extend f) := by
  intro x y
  have hf' := hf.uniformContinuous hr
  have := _root_.Prove2MeSourceProof.h_f4de4ecf87e8974da537fe0c hs
  have hx := hs.extend_spec hf' x
  have hy := hs.extend_spec hf' y
  refine le_of_tendsto_of_tendsto'
    (b := ((𝓝 x).comap ((↑) : s → X)) ×ˢ ((𝓝 y).comap ((↑) : s → X))) ?_ ?_
    fun z : s × s ↦ hf z.1 z.2
  · change Tendsto (edist.uncurry ∘ (fun z : s × s ↦ (f z.1, f z.2))) _ _
    refine (Continuous.tendsto (by fun_prop) (hs.extend f x, hs.extend f y)).comp ?_
    exact Tendsto.prodMk_nhds (hx.comp tendsto_fst) (hy.comp tendsto_snd)
  · simp_rw [Subtype.edist_eq]
    change Tendsto ((fun z ↦ C * edist z.1 z.2 ^ r.toReal) ∘ (fun z : s × s ↦ (z.1.1, z.2.1))) _ _
    refine (Continuous.tendsto ?_ (x, y)).comp ?_
    · fun_prop (disch := exact ENNReal.coe_ne_top)
    exact Tendsto.prodMk_nhds (tendsto_comap.comp tendsto_fst) (tendsto_comap.comp tendsto_snd)
end Dense


