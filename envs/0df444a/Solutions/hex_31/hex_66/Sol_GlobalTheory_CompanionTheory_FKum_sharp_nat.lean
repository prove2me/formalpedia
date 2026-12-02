-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FKum.sharp_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T12:05:14.338342+00:00
-- url     : https://prove2.me/submissions/a53e8eca-b813-45be-97b9-f4182020cecb

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_01.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRoot
import Theorems.hex_1d.hex_f7.Thm_CrystallineSemistableComparison_PAlg_mapU_th
import Theorems.hex_fc.hex_bf.Thm_GroundTheory_PAdicHodge_AInf_map_teichmuller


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
theorem _root_.solution {A B : PAlg l} (f : A ⟶ B) (a : A.A) :
    PAlg.mapU f (A.sharp a) = B.sharp (PAlg.Hom.f f a) := by
  change PAlg.mapU f (A.th (WittVector.teichmuller l a)) = B.th (WittVector.teichmuller l (PAlg.Hom.f f a))
  rw [PAlg.mapU_th]
  exact congrArg B.th (WittVector.map_teichmuller _ _ _)
end GlobalTheory.CompanionTheory.FKum
