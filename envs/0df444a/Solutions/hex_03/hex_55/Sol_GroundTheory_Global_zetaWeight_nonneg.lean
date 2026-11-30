-- Prove2me | solution 1 for GroundTheory.Global.zetaWeight_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:03:09.253031+00:00
-- url     : https://prove2.me/submissions/a943539f-53fb-41ac-8e9f-de11baa1e083

import Mathlib
import Definitions.hex_5c.hex_f4.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasureCosets
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
import Theorems.hex_c0.hex_1b.Thm_GroundTheory_Global_absNorm_asIdeal_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter MeasureTheory
open scoped NumberField.AdeleRing ENNReal NNReal nonZeroDivisors
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup WithZero
namespace GroundTheory.Global
theorem _root_.solution (σ : ℝ) (n : HeightOneSpectrum (𝓞 K) →₀ ℤ) : 0 ≤ zetaWeight σ n :=
  Finset.prod_nonneg fun v _ ↦ (Real.rpow_pos_of_pos (absNorm_asIdeal_pos v) _).le
end GroundTheory.Global
