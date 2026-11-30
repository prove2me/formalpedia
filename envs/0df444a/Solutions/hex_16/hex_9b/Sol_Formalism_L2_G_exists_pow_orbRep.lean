-- Prove2me | solution 1 for Formalism.L2.G.exists_pow_orbRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:42:05.200807+00:00
-- url     : https://prove2.me/submissions/405e9065-c649-4162-ab0e-08d4a2b2a544

import Definitions.hex_c0.hex_df.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_SecPsiMulPow
import Definitions.hex_e4.hex_06.Def_Formalism_SharpRestriction_InertJacobiLevels_VVEqEmptyOfNotIsResidueClassZero
import Definitions.hex_83.hex_13.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_ExistsPowOrbRep
import Theorems.hex_c8.hex_9a.Thm_Formalism_L2_G_orbOf_posG
import Theorems.hex_03.hex_b8.Thm_Formalism_L2_G_posG_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions.G
variable {G : Type} [Group G] [Finite G] [OrbSec G] (z : G)
namespace Formalism.L2.G
theorem _root_.solution (g : G) : ∃ i : ℕ, i < orderOf z ∧ orbRep z (orbOf z g) * z ^ i = g := by
  obtain ⟨⟨v, s⟩, hx⟩ := (posG z).surjective g
  refine ⟨s, s.isLt, ?_⟩
  rw [← hx, orbOf_posG]
  exact (posG_apply z v s).symm
end Formalism.L2.G
