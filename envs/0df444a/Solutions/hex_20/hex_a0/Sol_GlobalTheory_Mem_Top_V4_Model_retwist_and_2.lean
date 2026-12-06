-- Prove2me | solution 2 for GlobalTheory.Mem.Top.V4.Model.retwist_and
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:53:22.705716+00:00
-- url     : https://prove2.me/submissions/ec4d13cc-28d3-4d73-a6ee-0cee7196becb

import Mathlib
import Definitions.hex_86.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RationalRootsDef
import Definitions.hex_63.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsMuIsRamified
import Definitions.hex_f3.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_NotMtStableOfFree
import Definitions.hex_4d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoordMapBasisFun
import Definitions.hex_3f.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsProvisionalDivX
import Definitions.hex_6e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsParametersOver
import Definitions.hex_2c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNsmulMemOfSpan
import Definitions.hex_7c.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FourMulRootLt
import Definitions.hex_e4.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsStagesClauses
import Theorems.hex_17.hex_28.Thm_GlobalTheory_Mem_Top_V4_Model_ev_and
import Theorems.hex_34.hex_29.Thm_GlobalTheory_Mem_Top_V4_Model_ev_imp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.V4 GlobalTheory.Mem.Top.V4.Model
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.FrobeniusOrbits Formalism.L2.Host Formalism.L2.GlobalTheoryTheory GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem NumberField IsDedekindDomain
variable (hH : DC.HostExQ) (hLP : LevelPrime) (hSP : SmallPrimeOne) (h2b : StandardLattice.SiegelMassRatioCM)
namespace GlobalTheory.Mem.Top.V4.Model
theorem _root_.solution {Q Q' : Slot} {p : Ctx → Prop} (hp : Ev p) (hR : Retwist Q Q') :
    Retwist Q fun K X f T c => Q' K X f T c ∧ Q K X f T c ∧ p K :=
  ev_imp (ev_and hp hR) fun _ H X f T c q e A S₂ hS =>
    let ⟨B', f', T', a1, a2, a3, a4, a5, a6⟩ := H.2 X f T c q e A S₂ hS
    ⟨B', f', T', a1, a2, a3, a4, a5, fun C W V S N G c' q' => (a6 C W V S N G c' q').imp_right fun h => ⟨h, q', H.1⟩⟩
end GlobalTheory.Mem.Top.V4.Model
