-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FKum.tu_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T12:05:33.523504+00:00
-- url     : https://prove2.me/submissions/f19b2327-3cc3-40b2-9a4f-852e218fe591

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_01.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRoot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FKum
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.FKum
theorem _root_.solution (A : PAlg l) (a : A.A) : tu A a = toΓ A.Ug (algebraMap A.U A.Ug (A.sharp a)) := rfl
end GlobalTheory.CompanionTheory.FKum
