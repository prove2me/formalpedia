-- Prove2me | solution 1 for GroundTheory.Global.toFinite_moduleSection
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:49:03.102128+00:00
-- url     : https://prove2.me/submissions/69943ce2-0b2a-4706-826e-429b1560ef0f

import Mathlib
import Definitions.hex_54.hex_8d.Def_GroundTheory_GlobalFields_TateThesis_TateTheta
import Definitions.hex_66.hex_71.Def_GroundTheory_GlobalFields_TateThesis_TateThetaDecay
import Theorems.hex_14.hex_e4.Thm_GroundTheory_Global_coe_moduleSection

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  MeasureTheory Filter Topology
open scoped NumberField.AdeleRing SchwartzMap Classical nonZeroDivisors Pointwise
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
namespace GroundTheory.Global
theorem _root_.solution (w : InfinitePlace K) (t : {r : ℝ // 0 < r}) :
    toFinite K (moduleSection w t) = 1 := by
  refine Units.ext ?_
  rw [Units.val_one]
  change ((moduleSection w t : IdeleGroup K) : 𝔸[K]).2 = 1
  rw [coe_moduleSection]
end GroundTheory.Global
