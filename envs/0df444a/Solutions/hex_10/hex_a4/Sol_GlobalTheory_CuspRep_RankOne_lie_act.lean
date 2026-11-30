-- Prove2me | solution 1 for GlobalTheory.CuspRep.RankOne.lie_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:29:52.962228+00:00
-- url     : https://prove2.me/submissions/3b336aff-4f65-4ae1-acfc-2daaf945ccb5

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexUnitIdlSup
import Definitions.hex_1d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsOpenIsCompact
import Definitions.hex_01.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinGLMemOfPow
import Theorems.hex_52.hex_83.Thm_GlobalTheory_CuspRep_RankOne_lie_rt
import Theorems.hex_d1.hex_7a.Thm_GlobalTheory_CuspRep_RankOne_lie_lie
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix MeasureTheory Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.RankOne
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
namespace GlobalTheory.CuspRep.RankOne
theorem _root_.solution (X : Lie E 1) (o : Op E 1) : Commute (lie E 1 X) (act o) := by
  cases o with
  | fin k => exact (lie_rt _ _).symm
  | cpt k => exact (lie_rt _ _).symm
  | lie Y => exact lie_lie _ _
end GlobalTheory.CuspRep.RankOne
