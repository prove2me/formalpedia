-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FKum.tu_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T12:07:06.191463+00:00
-- url     : https://prove2.me/submissions/8eeaac87-e904-4a3c-b9c4-637ee7a81a75

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_01.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRoot
import Theorems.hex_23.hex_47.Thm_GlobalTheory_CompanionTheory_FKum_tu_apply
import Theorems.hex_31.hex_66.Thm_GlobalTheory_CompanionTheory_FKum_sharp_nat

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
    (Spec.map (CommRingCat.ofHom (PAlg.mapUg f))).appTop.hom (tu A a) = tu B (PAlg.Hom.f f a) := by
  rw [tu_apply, toΓ_nat, PAlg.mapUg_algebraMap, sharp_nat]; rfl
end GlobalTheory.CompanionTheory.FKum
