-- Prove2me | solution 2 for GroundTheory.Global.finiteAdelicChar_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:56:47.436456+00:00
-- url     : https://prove2.me/submissions/644f6289-ff1a-45de-8997-2e0ac4b4b0d5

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
theorem solution (x : 𝔸ᶠ[K]) :
    finiteAdelicChar K x = adelicChar K (finiteAdeleInr x) := by 
  rfl
