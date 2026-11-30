-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_restTot_singleDecomp_a655fa9a648e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T21:04:11.924351+00:00
-- url     : https://prove2.me/submissions/a69d6c46-e94f-42c5-b846-b761b02eebcd

import Mathlib
import Definitions.hex_b5.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsEnd
import Definitions.hex_24.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_SingleDecompIsHomDecomp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset Filter Topology
namespace GroundTheory.Heights₂.Heights.TheoremB
theorem _root_.solution (d : IndexData) (S : EndSystem d) (B0 : ℕ) (τ : Fin d.f)
    (Q : XPoly d) : restTot S B0 (singleDecomp d τ Q) = 0 := by
  unfold restTot rest₂
  have h : ∀ (p : ℕ) (σ : Fin d.f), ∑ k ∈ Icc 2 d.N,
      ∑' n : ℕ, restSeries d p (S.frob p) (singleDecomp d τ Q) σ k n = 0 := by
    intro p σ
    refine Finset.sum_eq_zero (fun k hk => ?_)
    have hk1 : k ≠ 1 := by
      simp at hk; omega
    have : ∀ n, restSeries d p (S.frob p) (singleDecomp d τ Q) σ k n = 0 := by
      intro n
      simp [restSeries, singleDecomp, hk1]
    simp [this]
  simp [h]
end GroundTheory.Heights₂.Heights.TheoremB
