-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.VS.UImg.one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:42:02.883699+00:00
-- url     : https://prove2.me/submissions/83696796-58ad-45c7-90e7-9b52d4028a31

import Definitions.hex_8a.hex_41.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsDef
import Definitions.hex_9a.hex_bd.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsCg
import Theorems.hex_2b.hex_82.Thm_Formalism_BaseCaseIdentities_HasWtG_one
import Theorems.hex_9a.hex_46.Thm_Formalism_BaseCaseIdentities_HasWt_one
import Theorems.hex_01.hex_b8.Thm_Formalism_L2_FormalSeriesBounds_IsIU_one
import Theorems.hex_45.hex_6b.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_one
import Theorems.hex_be.hex_21.Thm_Formalism_L2_FormalSeriesBounds_VP_subst_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open Formalism.L2.FormalSeriesBounds.VS
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
  {σ τ : Type} [Finite σ]
variable {A : σ → MvPowerSeries τ C} (hA : ∀ s, MvPowerSeries.constantCoeff (A s) = 0)
include hA
namespace Formalism.L2.FormalSeriesBounds.VS
namespace UImg
theorem _root_.solution : UImg V A 1 := ⟨1, IsIU.one, VP.subst_one hA⟩
end UImg
end Formalism.L2.FormalSeriesBounds.VS
