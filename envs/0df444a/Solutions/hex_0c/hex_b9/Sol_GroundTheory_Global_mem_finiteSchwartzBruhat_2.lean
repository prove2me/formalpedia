-- Prove2me | solution 2 for GroundTheory.Global.mem_finiteSchwartzBruhat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:12:03.925109+00:00
-- url     : https://prove2.me/submissions/84fd4b89-149d-42c2-8529-cbbf1abe6164

import Mathlib
import Definitions.hex_85.hex_e9.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatDual
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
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
  Topology Filter
open scoped NumberField.AdeleRing ENNReal NNReal Pointwise nonZeroDivisors
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
theorem solution {f : 𝔸ᶠ[K] → ℂ} :
    f ∈ finiteSchwartzBruhat K ↔ IsLocallyConstant f ∧ HasCompactSupport f := by 
  exact Iff.rfl
