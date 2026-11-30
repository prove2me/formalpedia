-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_C2ConvergencePullback_tendstoLocallyUniformlyOn_of_nhds_ec2b01193383
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:36:02.959456+00:00
-- url     : https://prove2.me/submissions/3b1cb54c-a725-45a4-808a-cba8bb26cd93

import Mathlib
import Definitions.hex_1f.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StatementsPullback
import Definitions.hex_d5.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_TendstoLocallyUniformlyOnOfNhds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open Filter Topology Set ContinuousLinearMap
open scoped ContDiff
open ReciprocityTheory.AnForm.M (FinHolAtlas HoloMap)
noncomputable section
open GroundTheory.Heights₂.Heights.AnalyticLimit.C2ConvergencePullback
namespace GroundTheory.Heights₂.Heights.AnalyticLimit.C2ConvergencePullback
theorem _root_.solution {α β ι : Type*} [TopologicalSpace α] [UniformSpace β]
    {F : ι → α → β} {f : α → β} {p : Filter ι} {s : Set α}
    (h : ∀ x ∈ s, ∃ N ∈ 𝓝 x, TendstoUniformlyOn F f p N) : TendstoLocallyUniformlyOn F f p s := by
  intro u hu x hx
  obtain ⟨N, hN, hT⟩ := h x hx
  exact ⟨N, mem_nhdsWithin_of_mem_nhds hN, hT u hu⟩
end GroundTheory.Heights₂.Heights.AnalyticLimit.C2ConvergencePullback
