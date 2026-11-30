-- Prove2me | solution 1 for Formalism.InvariantFactorPaths.INST.Top.sandwichModel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:05:15.267062+00:00
-- url     : https://prove2.me/submissions/52a36489-95d0-429f-93aa-7b089de30668

import Definitions.hex_35.hex_56.Def_Formalism_ThetaLogCoordinates_SandwichModelDomains_SandwichModelProofs_GlFirstLineDividedPowers
import Definitions.hex_c9.hex_95.Def_Formalism_ThetaLogCoordinates_SandwichModelDomains_SandwichModelProofs_SwappedHighestWeightNeZero
import Definitions.hex_32.hex_58.Def_Formalism_ThetaLogCoordinates_SandwichModelDomains_SandwichModelProofs_Spread
import Definitions.hex_07.hex_6f.Def_Formalism_ThetaLogCoordinates_SandwichModelDomains_SandwichModelProofs_Descent
import Definitions.hex_60.hex_05.Def_Formalism_ThetaLogCoordinates_SandwichModelDomains_SandwichModelProofs_Ascent
import Definitions.hex_aa.hex_1d.Def_Formalism_ThetaLogCoordinates_SandwichModelDomains_SandwichModelProofs_Assemble
import Definitions.hex_f1.hex_66.Def_Formalism_ThetaLogCoordinates_SandwichModelDomains_FinalW
import Theorems.hex_e1.hex_2e.Thm_Formalism_InvariantFactorPaths_INST_Top_sandwichDomain

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.INST Formalism.InvariantFactorPaths.INST.Top
namespace Formalism.InvariantFactorPaths.INST.Top
theorem _root_.solution : SandwichModel := by
  intro p hp O Kf _ _ _ _ hO m lam hlam
  have hanti : Antitone (fun t : Fin (m + 1) => (lam t - lam (Fin.last m)).toNat) := by
    intro s t hst
    exact Int.toNat_le_toNat (sub_le_sub_right (hlam hst) _)
  have hL : LBound (m + 1) (fun t : Fin (m + 1) => (lam t - lam (Fin.last m)).toNat)
      ((lam 0 - lam (Fin.last m)).toNat) := by
    left
    intro t
    exact Int.toNat_le_toNat (sub_le_sub_right (hlam (Fin.zero_le t)) _)
  obtain ⟨h1, h2⟩ := sandwichDomain p (m + 1) (m + 1) le_rfl _ hanti _ hL O hO
  refine ⟨?_, Submodule.map_mono h2⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
  refine Submodule.mem_map.2 ⟨_, h1 y hy, ?_⟩
  rw [map_smul]
  all_goals rfl
end Formalism.InvariantFactorPaths.INST.Top
