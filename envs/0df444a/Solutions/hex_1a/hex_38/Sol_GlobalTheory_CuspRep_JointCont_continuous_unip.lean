-- Prove2me | solution 1 for GlobalTheory.CuspRep.JointCont.continuous_unip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:22:51.574867+00:00
-- url     : https://prove2.me/submissions/b81d22a6-add9-42d0-99a6-4d2284718f80

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_c0.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartUnipotentFderivContinuousOn
import Theorems.hex_eb.hex_a9.Thm_GlobalTheory_CuspRep_JointCont_continuous_nilM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep Topology
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.JointCont
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a r : ℕ}
namespace GlobalTheory.CuspRep.JointCont
theorem _root_.solution {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] :
    Continuous (fun x : BlockIx a r → R => unip x) :=
  Units.continuous_iff.2 ⟨continuous_const.add continuous_nilM, continuous_const.sub continuous_nilM⟩
end GlobalTheory.CuspRep.JointCont
