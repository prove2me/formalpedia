-- Prove2me | solution 1 for GroundTheory.Global.IdeleGroup.infiniteProjAbove_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:03:27.025638+00:00
-- url     : https://prove2.me/submissions/e050d187-7271-404e-a7e4-017d6e4d8a26

import Mathlib
import Definitions.hex_b5.hex_46.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Places
import Definitions.hex_dd.hex_9e.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Infinite
import Definitions.hex_9c.hex_c1.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_InfinitePlaces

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
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum AdeleBaseChange SemiLocal
open scoped NumberField.AdeleRing
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
open GroundTheory.Global.IdeleGroup
variable (v : InfinitePlace K)
namespace GroundTheory.Global.IdeleGroup
theorem _root_.solution (σ : L ≃ₐ[K] L) (x : IdeleGroup L) :
    infiniteProjAbove v (σ • x) = σ • infiniteProjAbove v x :=
  infiniteProjAbove_smul_congr v σ (infiniteProjAbove_infiniteEmbedAbove v _).symm
end GroundTheory.Global.IdeleGroup
