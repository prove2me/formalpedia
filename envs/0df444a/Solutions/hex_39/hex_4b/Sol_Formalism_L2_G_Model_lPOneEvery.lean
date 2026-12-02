-- Prove2me | solution 1 for Formalism.L2.G.Model.lPOneEvery
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T12:21:16.247176+00:00
-- url     : https://prove2.me/submissions/8e511d6a-2750-49b8-ab27-3702b62f86a1

import Definitions.hex_e5.hex_11.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_MkP
import Definitions.hex_6d.hex_39.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_LoBlockActComp
import Theorems.hex_68.hex_0c.Thm_Formalism_L2_G_Model_lo_at
import Theorems.hex_8d.hex_06.Thm_Formalism_L2_G_Model_lo_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems MvPolynomial Formalism.G0
variable {p : ℕ}
namespace Formalism.L2.G.Model
theorem _root_.solution : LPOneEvery := by
  intro p n' W Qq O Kf _ _ _ _ _ _ _ _ _ _ ι σ j w hS m r lam0 t D κ cStar hd h
  obtain ⟨hc, L, hL, hat⟩ := h
  refine ⟨hc, fun L1 hL1 => ?_⟩
  obtain ⟨A, rfl⟩ := lo_trans L L1 hL hL1
  exact lo_at (mkG hS m r lam0 hd) (0 : Fin 1) t D κ cStar A L hL hat
end Formalism.L2.G.Model
