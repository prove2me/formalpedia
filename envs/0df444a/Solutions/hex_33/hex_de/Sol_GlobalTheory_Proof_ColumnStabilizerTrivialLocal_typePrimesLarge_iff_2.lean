-- Prove2me | solution 2 for GlobalTheory.Proof.ColumnStabilizerTrivialLocal.typePrimesLarge_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:29:28.165642+00:00
-- url     : https://prove2.me/submissions/a6ade04a-a285-42a0-8f34-d9a63e2fe218

import Mathlib
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_ff.hex_5b.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_TypePrimesOfLevel
import Definitions.hex_99.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_ConjugacyRepresentativeSystems
import Definitions.hex_55.hex_00.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ColumnStabilizerTrivialLocal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.ColumnStabilizerTrivialLocal
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col
open GlobalTheory.IndefiniteRowSideFullHecke
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.Proof.ColumnStabilizerTrivialLocal
theorem _root_.solution (D : D7) :
    UnipotentLevelStabilisers.TypePrimesLarge D ↔ ∀ i, 2 * D.R.f * D.R.k < D.host.g i - 1 :=
  forall_congr' fun i => by omega
end GlobalTheory.Proof.ColumnStabilizerTrivialLocal
