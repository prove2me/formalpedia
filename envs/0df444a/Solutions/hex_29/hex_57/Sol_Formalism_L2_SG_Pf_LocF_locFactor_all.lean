-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocF.locFactor_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:16:13.608552+00:00
-- url     : https://prove2.me/submissions/b46c56d9-0f09-47a1-b4a4-9fd03f172d7e

import Mathlib
import Definitions.hex_d5.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocalL2AllOfDictionary
import Definitions.hex_28.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_EquivPf
import Definitions.hex_1d.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocFactorAll
import Theorems.hex_52.hex_1b.Thm_Formalism_L2_SG_Pf_EquivPf_local_equivalence_all
import Theorems.hex_8a.hex_0b.Thm_Formalism_L2_SG_Pf_LocF_locFactor_of
import Theorems.hex_12.hex_64.Thm_Formalism_L2_SG_Pf_LocF_local_continuity_all
import Theorems.hex_ab.hex_8a.Thm_Formalism_L2_SG_Pf_LocF_local_l2_all_of_dictionary
import Theorems.hex_9c.hex_10.Thm_Formalism_L2_SG_Pf_LocF_local_reproduction_all


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocF
open Formalism.MainNotions.S Formalism.L2.SG.Pf.Choice Formalism.L2.SG.Pf.WuDec Formalism.QuantumDeterminants Matrix
variable [Fact Formalism.L2.SG.SplitPrimeNormLemmas.CoefWeightedLoc]
namespace Formalism.L2.SG.Pf.LocF
theorem _root_.solution (hD : SDictAll) {D : D7} {X : HidaSetting D} {θ : ℝ} (hG : Formalism.L2.SG.ConcreteSettingExists.GapHyp D)
    (C : Choice X θ) : LocFactor C :=
  locFactor_of local_continuity_all Formalism.L2.SG.Pf.EquivPf.local_equivalence_all local_reproduction_all (local_l2_all_of_dictionary hD) hG C
end Formalism.L2.SG.Pf.LocF
