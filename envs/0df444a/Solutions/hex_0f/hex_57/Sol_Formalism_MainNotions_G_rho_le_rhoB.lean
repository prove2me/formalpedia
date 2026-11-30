-- Prove2me | solution 1 for Formalism.MainNotions.G.rho_le_rhoB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:58:27.310516+00:00
-- url     : https://prove2.me/submissions/d8c5bc33-8cad-4661-95a1-babffc82e2b4

import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_00.hex_2f.Def_Formalism_LocalRingCardinality_DataGatTies
import Definitions.hex_42.hex_a7.Def_Formalism_SharpRestriction_GrowthBounds_UnramifiedQuadraticSetting
import Definitions.hex_00.hex_0c.Def_Formalism_SharpRestriction_GrowthBounds_DataG
import Definitions.hex_b5.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_DataGChain
import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero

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
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.G
namespace Formalism.MainNotions.G
theorem _root_.solution (D : D7) (K : Consts) (s : Scale) (hr : 0 ≤ K.rho) (hLa : 0 ≤ La K s) (h : CbLarge K s) :
    rho D K s ≤ rhoB D K s := by
  unfold rho rhoB
  have hk : (0 : ℝ) ≤ D.R.k := Nat.cast_nonneg _
  have h1 : K.rho * (N1 s : ℝ) * La K s ≤ K.rho * (K.CN * Real.log s.x) * La K s := by
    apply mul_le_mul_of_nonneg_right _ hLa
    exact mul_le_mul_of_nonneg_left h hr
  have h2 := div_le_div_of_nonneg_right h1 hk
  rw [show K.rho * K.CN * Real.log s.x * La K s = K.rho * (K.CN * Real.log s.x) * La K s by ring]
  linarith [h2]
end Formalism.MainNotions.G
