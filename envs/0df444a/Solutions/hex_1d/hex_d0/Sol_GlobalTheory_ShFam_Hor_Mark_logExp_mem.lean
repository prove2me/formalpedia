-- Prove2me | solution 1 for GlobalTheory.ShFam.Hor.Mark.logExp_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T20:26:49.404856+00:00
-- url     : https://prove2.me/submissions/452987c8-6a5d-400f-967b-3cec7c32bad1

import Mathlib
import Definitions.hex_59.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PerValNeZero
import Definitions.hex_ba.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPeriodsInFrameOffBoundaryStatement
import Definitions.hex_19.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwoMarkingsDifferByLevelIsometryStatement
import Definitions.hex_d5.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStalkFactor
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicHomDetermined
import Definitions.hex_9d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConstantPeriodMarkingUniversalCover
import Theorems.hex_4b.hex_e0.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_mem_ball_zero_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor
open scoped Matrix CategoryTheory.Obj Topology
open GlobalTheory.HolHom Filter
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.Mark
variable {n k : ℕ}
namespace GlobalTheory.ShFam.Hor.Mark
theorem _root_.solution {s : Fin n → ℂ} (hs : s ∈ logDom n k) : logExp k s ∈ Metric.ball (0 : Fin n → ℂ) 1 := by
  rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos]
  intro j
  have := hs j
  unfold logExp
  split_ifs at this ⊢
  · rwa [Complex.norm_exp, Real.exp_lt_one_iff]
  · exact this
end GlobalTheory.ShFam.Hor.Mark
