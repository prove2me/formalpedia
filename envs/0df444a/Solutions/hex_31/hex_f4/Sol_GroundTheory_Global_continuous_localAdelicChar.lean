-- Prove2me | solution 1 for GroundTheory.Global.continuous_localAdelicChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:41:29.897398+00:00
-- url     : https://prove2.me/submissions/667196a7-aa8e-4b6f-a0c7-6a3762f290d2

import Mathlib
import Definitions.hex_7a.hex_53.Def_GroundTheory_GlobalFields_TateThesis_AdelicChar
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
import Theorems.hex_13.hex_9b.Thm_GroundTheory_Global_continuous_finitePlaceIncl
import Theorems.hex_a6.hex_df.Thm_GroundTheory_Global_continuous_adelicChar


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
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion IsDedekindDomain
  IsDedekindDomain.HeightOneSpectrum Topology Filter
open scoped NumberField.AdeleRing RestrictedProduct FourierTransform
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Global
theorem _root_.solution (v : HeightOneSpectrum (𝓞 K)) :
    Continuous (localAdelicChar K v) :=
  (continuous_adelicChar (K := K)).comp (continuous_finitePlaceIncl v)
end GroundTheory.Global
