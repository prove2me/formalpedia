-- Prove2me | solution 1 for PositivityTheory.KB.HeightDistance.lm_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:29:27.841698+00:00
-- url     : https://prove2.me/submissions/ac522886-5ac9-4b52-80af-9be915e4e1c5

import Definitions.hex_85.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ActLPos
import Definitions.hex_2a.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeightContinuity_MatrixTupleDistortionBoundOne
import Definitions.hex_ab.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Detlow
import Definitions.hex_f0.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeightContinuity_MatrixTupleDistortionPos
import Theorems.hex_56.hex_1a.Thm_PositivityTheory_KB_HeightDistance_lm_le
import Theorems.hex_8b.hex_09.Thm_PositivityTheory_KB_HeightDistance_le_lm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix UpperTheory.V.KT Filter Topology
open scoped ComplexOrder
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.HeightDistance
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
namespace PositivityTheory.KB.HeightDistance
theorem _root_.solution (hN : 1 ≤ N) {B B' : InfinitePlace L → Matrix (Fin N) (Fin N) ℂ} {c : ℝ}
    (hc : 0 < c) (h : ∀ y : Lat L N, tv B y ≤ c * tv B' y) : lm B ≤ c * lm B' := by
  rw [← div_le_iff₀' hc]
  apply le_lm hN
  intro y hy
  rw [div_le_iff₀' hc]
  exact (lm_le B ⟨y, hy⟩).trans (h y)
end PositivityTheory.KB.HeightDistance
