-- Prove2me | solution 1 for P2M_Formalism_L2_G_bsH_orb__5136a6abd0a6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:16:06.06819+00:00
-- url     : https://prove2.me/submissions/bf570f5c-8e68-4865-a460-8da70f7ec607

import Definitions.hex_c0.hex_df.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_SecPsiMulPow
import Definitions.hex_e4.hex_06.Def_Formalism_SharpRestriction_InertJacobiLevels_VVEqEmptyOfNotIsResidueClassZero
import Definitions.hex_83.hex_13.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_ExistsPowOrbRep
import Theorems.hex_16.hex_9b.Thm_Formalism_L2_G_exists_pow_orbRep
import Theorems.hex_4c.hex_5e.Thm_P2M_Formalism_L2_G_tau1P_injective__a522ec49ce5d
import Theorems.hex_eb.hex_37.Thm_Formalism_L2_G_tau_add_nsmul
import Theorems.hex_86.hex_da.Thm_Formalism_L2_G_orderOf_zH
import Theorems.hex_f6.hex_75.Thm_Formalism_L2_G_orbRep_vOfH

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
namespace Formalism.L2.G
theorem _root_.solution (φ : Formalism.HC.Frame) (h t : φ.A) : ∃ i : ℕ, i < addOrderOf h ∧ bsH φ h t + i • h = t := by
  obtain ⟨i, hi, he⟩ := exists_pow_orbRep (zH φ h) (tau1P φ t)
  refine ⟨i, by rwa [orderOf_zH] at hi, ?_⟩
  apply tau1P_injective' φ
  rw [tau_add_nsmul, ← orbRep_vOfH]
  exact he
end Formalism.L2.G
