-- Prove2me | solution 1 for GroundTheory.Global.ideleEmbedding_ideleNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:07:49.211734+00:00
-- url     : https://prove2.me/submissions/0ca9a0e0-5242-48fa-b381-f5283e2d30d4

import Mathlib
import Definitions.hex_02.hex_1e.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
import Theorems.hex_ff.hex_52.Thm_GroundTheory_Global_AdeleBaseChange_adeleMap_norm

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
open IsDedekindDomain NumberField Topology AdeleBaseChange
open scoped NumberField.AdeleRing
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable [IsGalois K L]
namespace GroundTheory.Global
theorem _root_.solution (x : IdeleGroup L) :
    ideleEmbedding K L (ideleNorm K L x) = ∏ σ : L ≃ₐ[K] L, σ • x :=
  Units.ext (by rw [coe_ideleEmbedding, coe_ideleNorm, adeleMap_norm, Units.coe_prod]; rfl)
end GroundTheory.Global
