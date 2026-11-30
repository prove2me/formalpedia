-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_MUcChartSemipos_proof_796db647332d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:47:45.820366+00:00
-- url     : https://prove2.me/submissions/64702009-9c16-46a8-882d-8fe3da88473f

import Mathlib
import Definitions.hex_0a.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_StMUcLeviChart
import Definitions.hex_40.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_StAPrimeMarginCharts
import Definitions.hex_62.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PMUcChartSemipos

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GroundTheory.Heights₂.Heights.LowerBoundFree
open ReciprocityTheory.AnForm (levi)
namespace GroundTheory.Heights₂.Heights.NineStatements
namespace MUcChartSemipos
theorem _root_.solution (hS : MUcSmooth.Statement) (hL : MUcLeviChart.Statement)
    (hA : APrimeMarginCharts.Statement) : MUcChartSemipos.Statement := by
  intro II Ψ _ K _ ι _ Ω _ _ E _ _ D H M w S
  obtain ⟨c, hc, hAc⟩ := hA II Ψ K ι Ω E D M S.B.toPotentialCharts
  refine ⟨c, hc, fun B p q t δ hs hl hqp => ⟨hS II Ψ K ι Ω E D H M w S B p q t hs, fun z hz u hu => ?_⟩⟩
  obtain ⟨k, hk⟩ := S.B.cover (M.proj z)
  have hk' : M.proj z ∈ S.B.mid k := S.B.inner_subset_mid k hk
  obtain ⟨v, hv, heq⟩ := hL II Ψ K ι Ω E D H M w S B p q t hs z hz u hu k hk'
  have h1 := hl k _ hk' v
  have h2 := hAc z hz u k hk' v hv
  show 0 ≤ levi _ z u
  rw [heq]
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hv2 : 0 ≤ ‖v‖ ^ 2 := sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left h1 hq, mul_le_mul_of_nonneg_left h2 hp,
    mul_le_mul_of_nonneg_right hqp hv2]
end MUcChartSemipos
end GroundTheory.Heights₂.Heights.NineStatements
