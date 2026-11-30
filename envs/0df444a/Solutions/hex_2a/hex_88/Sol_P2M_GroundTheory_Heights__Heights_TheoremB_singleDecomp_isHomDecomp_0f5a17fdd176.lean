-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_singleDecomp_isHomDecomp_0f5a17fdd176
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T20:42:30.952689+00:00
-- url     : https://prove2.me/submissions/b673659f-ebe0-4e9d-9920-21b2b678452c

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
theorem _root_.solution (d : IndexData) (τ : Fin d.f) (Q : XPoly d)
    (hQ : Q.IsHomogeneous d.D) :
    IsHomDecomp d (RestTerms.blockPowerSum d.f d.N 1 τ * Q) (singleDecomp d τ Q) := by
  refine ⟨?_, ?_, ?_⟩
  · have hp : (RestTerms.blockPowerSum d.f d.N 1 τ).IsHomogeneous 1 := by
      unfold RestTerms.blockPowerSum
      exact IsHomogeneous.sum _ _ _ (fun i _ => by simpa using isHomogeneous_X ℚ (τ, i))
    simpa [add_comm] using hp.mul hQ
  · intro k hk σ
    unfold singleDecomp
    split_ifs with h1 h2
    · subst h1; simpa using hQ
    · exact isHomogeneous_zero _ _ _
    · exact isHomogeneous_zero _ _ _
  · unfold RestTerms.IsPowerSumDecomposition singleDecomp
    have h1 : 1 ∈ Icc 1 d.N := by
      have := d.two_le_N
      simp; omega
    rw [Finset.sum_eq_single_of_mem 1 h1]
    · simp
    · intro k _ hk
      simp [hk]
end GroundTheory.Heights₂.Heights.TheoremB
