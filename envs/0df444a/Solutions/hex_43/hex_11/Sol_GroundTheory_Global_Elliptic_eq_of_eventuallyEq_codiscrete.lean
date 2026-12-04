-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.eq_of_eventuallyEq_codiscrete
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:48:06.909748+00:00
-- url     : https://prove2.me/submissions/61e297cc-3b6d-43d7-9684-ca6966a8c821

import Mathlib
import Definitions.hex_fc.hex_ad.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticUniformization
import Definitions.hex_db.hex_c1.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticUniformizationClassification

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open Complex Filter Topology Set WeierstrassCurve GroundTheory.Arith.Abelian
open scoped PeriodPair
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable {L L' : PeriodPair} {g : ℂ →+ (weierstrassCurve L').toAffine.Point}
namespace GroundTheory.Global.Elliptic
theorem _root_.solution {f₁ f₂ : ℂ → ℂ} {z : ℂ} (h : f₁ =ᶠ[codiscrete ℂ] f₂)
    (h₁ : ContinuousAt f₁ z) (h₂ : ContinuousAt f₂ z) : f₁ z = f₂ z := by
  have h' : ∀ᶠ w in 𝓝[≠] z, f₁ w = f₂ w := by
    have := (mem_codiscreteWithin_iff_forall_mem_nhdsNE.1 h) z (mem_univ z)
    rw [compl_univ, union_empty] at this
    exact this
  exact tendsto_nhds_unique ((h₁.tendsto.mono_left nhdsWithin_le_nhds).congr' h')
    (h₂.tendsto.mono_left nhdsWithin_le_nhds)
end GroundTheory.Global.Elliptic
