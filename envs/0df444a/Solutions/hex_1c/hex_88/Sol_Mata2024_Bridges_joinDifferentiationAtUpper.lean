-- Prove2me | solution 1 for Mata2024.Bridges.joinDifferentiationAtUpper
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:50:03.173597+00:00
-- url     : https://prove2.me/submissions/f956fc24-680f-4496-8657-e52187f69412

import Mathlib
open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution (f d : ℝ→ℝ) (b : ℝ) (hb : 0 < b) (hf : Continuous f)
    (hLeft : ∀ x ∈ Ioo 0 b, HasDerivAt f (d x) x)
    (hRight : ∀ x ∈ Ioi b, HasDerivAt f (d x) x)
    (hc : ContinuousAt d b) :
    HasDerivAt f (d b) b := by
  have hl : Ioo (0:ℝ) b ∈ 𝓝[<] b :=
    inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hb)) self_mem_nhdsWithin
  have hr : Ioi b ∈ 𝓝[>] b := self_mem_nhdsWithin
  have hop : Tendsto (fun x => deriv f x) (𝓝[<] b) (𝓝 (d b)) :=
    (hc.tendsto.mono_left nhdsWithin_le_nhds).congr'
      ((show ∀ᶠ x in 𝓝[<] b, x ∈ Ioo (0:ℝ) b from hl).mono (fun x hx => (hLeft x hx).deriv.symm))
  have hoq : Tendsto (fun x => deriv f x) (𝓝[>] b) (𝓝 (d b)) :=
    (hc.tendsto.mono_left nhdsWithin_le_nhds).congr'
      ((show ∀ᶠ x in 𝓝[>] b, x ∈ Ioi b from hr).mono (fun x hx => (hRight x hx).deriv.symm))
  have L := hasDerivWithinAt_Iic_of_tendsto_deriv
    (fun x hx => (hLeft x hx).differentiableAt.differentiableWithinAt)
    hf.continuousAt.continuousWithinAt hl hop
  have R := hasDerivWithinAt_Ici_of_tendsto_deriv
    (fun x hx => (hRight x hx).differentiableAt.differentiableWithinAt)
    hf.continuousAt.continuousWithinAt hr hoq
  have A := L.union R
  rw [Iic_union_Ici] at A
  exact A.hasDerivAt Filter.univ_mem
