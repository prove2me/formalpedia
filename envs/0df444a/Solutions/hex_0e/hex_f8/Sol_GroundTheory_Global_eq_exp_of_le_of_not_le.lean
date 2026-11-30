-- Prove2me | solution 1 for GroundTheory.Global.eq_exp_of_le_of_not_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:47:59.727576+00:00
-- url     : https://prove2.me/submissions/7f3b52dd-b069-4787-8c8b-75e45a5d9a9f

import Mathlib
import Definitions.hex_aa.hex_e5.Def_GroundTheory_GlobalFields_TateThesis_AdeleIdealMeasure
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_eb.hex_e4.Def_GroundTheory_GlobalFields_TateThesis_TraceDualLattice
import Definitions.hex_85.hex_e9.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatDual

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory Measure WithZero
open scoped NumberField.AdeleRing ENNReal NNReal Pointwise nonZeroDivisors
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Global
theorem _root_.solution {a : ℤᵐ⁰} {n : ℤ} (h1 : a ≤ exp n) (h2 : ¬ a ≤ exp (n - 1)) :
    a = exp n := by
  have ha : a ≠ 0 := by
    rintro rfl
    exact h2 zero_le
  rw [← exp_log ha] at h1 h2 ⊢
  rw [exp_le_exp] at h1 h2
  rw [exp_inj]
  omega
end GroundTheory.Global
