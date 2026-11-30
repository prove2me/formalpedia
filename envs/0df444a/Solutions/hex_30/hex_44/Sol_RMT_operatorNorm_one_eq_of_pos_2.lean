-- Prove2me | solution 2 for RMT.operatorNorm_one_eq_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:58:07.763822+00:00
-- url     : https://prove2.me/submissions/80c12297-5688-4f5f-9f0b-e6faa7ee8f23

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_2f.hex_99.Thm_RMT_operatorNorm_one_le
import Theorems.hex_a6.hex_1c.Thm_RMT_one_le_operatorNorm_one_of_pos

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {n : ℕ} (hn : 0 < n) :
    HansonWright.operatorNorm (1 : Matrix (Fin n) (Fin n) ℝ) = 1 :=
  le_antisymm operatorNorm_one_le (one_le_operatorNorm_one_of_pos hn)
end RMT
