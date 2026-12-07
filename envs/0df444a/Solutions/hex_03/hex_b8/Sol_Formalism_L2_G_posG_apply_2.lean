-- Prove2me | solution 2 for Formalism.L2.G.posG_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:45:58.448786+00:00
-- url     : https://prove2.me/submissions/6b64cf3d-3a2a-400e-a1d4-8ce49d60894d

import Mathlib
import Definitions.hex_7d.hex_df.Def_Formalism_FrobeniusOrbits_Statement
import Definitions.hex_42.hex_a7.Def_Formalism_SharpRestriction_GrowthBounds_UnramifiedQuadraticSetting
import Definitions.hex_e4.hex_06.Def_Formalism_SharpRestriction_InertJacobiLevels_VVEqEmptyOfNotIsResidueClassZero
import Definitions.hex_c0.hex_df.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_SecPsiMulPow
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
open Formalism.MainNotions.G
variable {G : Type} [Group G] [Finite G] [OrbSec G] (z : G)
theorem solution (v : Fin (nOrb z)) (s : Fin (orderOf z)) : posG z ⟨v, s⟩ = orbRep z v * z ^ (s : ℕ) := by 
  rfl
