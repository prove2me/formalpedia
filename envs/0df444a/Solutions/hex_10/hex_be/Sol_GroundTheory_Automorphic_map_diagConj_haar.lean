-- Prove2me | solution 1 for GroundTheory.Automorphic.map_diagConj_haar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:53:30.08391+00:00
-- url     : https://prove2.me/submissions/dfb11ab5-c14e-4f63-baa5-a19ee52eb77a

import Mathlib
import Definitions.hex_d5.hex_74.Def_GroundTheory_AutomorphicForms_RealIwasawaSubgroups
import Definitions.hex_af.hex_21.Def_GroundTheory_AutomorphicForms_RealIwasawaUnipotentHaar
import Theorems.hex_eb.hex_ba.Thm_GroundTheory_Automorphic_unipotentLebesgue_map_diagConj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open Matrix Set MeasureTheory Measure
open scoped ComplexOrder NNReal ENNReal
set_option linter.unusedSectionVars false
variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [LinearOrder n]
variable [MeasurableSpace (GL n 𝕜)] [BorelSpace (GL n 𝕜)]
namespace GroundTheory.Automorphic
theorem _root_.solution (μ : Measure (upperUnipotentSubgroup n 𝕜)) [μ.IsHaarMeasure]
    (a : diagPosSubgroup n 𝕜) :
    Measure.map (diagConj a) μ = ((iwasawaDelta (a : GL n 𝕜) : ℝ≥0∞))⁻¹ • μ := by
  obtain ⟨c, -, rfl⟩ := exists_eq_smul_unipotentLebesgue μ
  rw [Measure.map_smul, unipotentLebesgue_map_diagConj, smul_comm]
end GroundTheory.Automorphic
