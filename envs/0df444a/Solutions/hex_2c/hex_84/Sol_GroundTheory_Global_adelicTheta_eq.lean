-- Prove2me | solution 1 for GroundTheory.Global.adelicTheta_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T16:08:15.199286+00:00
-- url     : https://prove2.me/submissions/f22876ef-3428-4a55-8d4a-7ef504d4a308

import Mathlib
import Definitions.hex_3c.hex_7b.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaSplit
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_54.hex_8d.Def_GroundTheory_GlobalFields_TateThesis_TateTheta
import Theorems.hex_68.hex_b4.Thm_GroundTheory_Global_tsum_smul_algebraMap_eq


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
open scoped NumberField.AdeleRing Pointwise
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
namespace GroundTheory.Global
theorem _root_.solution {F : 𝔸[K] → ℂ} (hF : F ∈ schwartzBruhat K) (a : IdeleGroup K) :
    adelicTheta F a =
      ((ideleModule K a : ℝ)⁻¹ : ℂ) * adelicTheta (adelicFourier K F) a⁻¹ :=
  tsum_smul_algebraMap_eq a hF
end GroundTheory.Global
