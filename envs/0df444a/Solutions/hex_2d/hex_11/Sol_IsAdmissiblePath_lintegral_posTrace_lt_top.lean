-- Prove2me | solution 1 for IsAdmissiblePath.lintegral_posTrace_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:19:55.339997+00:00
-- url     : https://prove2.me/submissions/ed34da2a-4474-4bd9-aca3-0d1bd54d3b8b

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_dc.hex_02.Thm_posTrace_le_add_traceNorm
public import Theorems.hex_27.hex_2a.Thm_traceNorm_sub_comm

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
open IsAdmissiblePath
variable {b : ℝ} {U : ℝ → E →L[ℂ] E}
namespace IsAdmissiblePath
theorem _root_.solution (hU : IsAdmissiblePath b U) :
    ∫⁻ t in Icc 0 b, posTrace (generator U b t) < ⊤ := by
  have hcont : ContinuousOn (fun t => posTrace (generator U b t)) (Icc 0 b) := by
    intro t ht
    have hfin := (hU.posTraceClass t ht).2
    have hτ := hU.traceNorm_continuous t ht
    have hτ' : Tendsto (fun s => traceNorm (generator U b t - generator U b s))
        (𝓝[Icc 0 b] t) (𝓝 0) := by
      simpa only [traceNorm_sub_comm (generator U b t)] using hτ
    have hup : Tendsto (fun s => posTrace (generator U b t) + traceNorm
        (generator U b s - generator U b t)) (𝓝[Icc 0 b] t)
        (𝓝 (posTrace (generator U b t))) := by
      simpa using tendsto_const_nhds.add hτ
    have hlow : Tendsto (fun s => posTrace (generator U b t) - traceNorm
        (generator U b t - generator U b s)) (𝓝[Icc 0 b] t)
        (𝓝 (posTrace (generator U b t))) := by
      have := ENNReal.Tendsto.sub (tendsto_const_nhds (x := posTrace (generator U b t))) hτ'
        (Or.inl hfin.ne)
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hup (fun s => ?_)
      (fun s => posTrace_le_add_traceNorm _ _)
    exact tsub_le_iff_right.2 (posTrace_le_add_traceNorm _ _)
  obtain ⟨t₁, ht₁, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hU.pos.le) hcont
  calc ∫⁻ t in Icc 0 b, posTrace (generator U b t)
      ≤ ∫⁻ _ in Icc 0 b, posTrace (generator U b t₁) :=
        setLIntegral_mono' measurableSet_Icc fun t ht => hmax ht
    _ = posTrace (generator U b t₁) * volume (Icc 0 b) := setLIntegral_const _ _
    _ < ⊤ := by
        rw [Real.volume_Icc]
        exact ENNReal.mul_lt_top (hU.posTraceClass t₁ ht₁).2 ENNReal.ofReal_lt_top
end IsAdmissiblePath
