-- Prove2me | solution 1 for GroundTheory.Global.completedDedekindZeta_one_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T08:29:46.245017+00:00
-- url     : https://prove2.me/submissions/d8d5d709-420e-4960-82b7-20716f7806b3

import Mathlib
import Definitions.hex_23.hex_7a.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheorem
import Definitions.hex_a8.hex_26.Def_GroundTheory_GlobalFields_TateThesis_DedekindContinuation
import Theorems.hex_7b.hex_42.Thm_GroundTheory_Global_completedDedekindZeta_eq_rootNumber_mul
import Theorems.hex_2b.hex_50.Thm_GroundTheory_Global_HeckeCharacter_rootNumber_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField InfinitePlace IsDedekindDomain MeasureTheory Complex Topology Filter Set
open scoped NumberField.AdeleRing Real
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open HeckeCharacter
variable (K)
namespace GroundTheory.Global
theorem _root_.solution {s : ℂ} (hs₀ : s ≠ 0) (hs₁ : s ≠ 1) :
    completedDedekindZeta K (1 - s) = completedDedekindZeta K s := by
  rw [completedDedekindZeta_eq_rootNumber_mul K hs₀ hs₁, rootNumber_one, one_mul]
end GroundTheory.Global
