-- Prove2me | solution 1 for GlobalTheory.Proof.ColumnStabilizerTrivialLocal.gBig_of_large
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T11:22:56.773948+00:00
-- url     : https://prove2.me/submissions/d015ec1b-830e-4eac-8664-313c4b1ee8bd

import Mathlib
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_ff.hex_5b.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_TypePrimesOfLevel
import Definitions.hex_99.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_ConjugacyRepresentativeSystems
import Definitions.hex_55.hex_00.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ColumnStabilizerTrivialLocal
import Theorems.hex_33.hex_de.Thm_GlobalTheory_Proof_ColumnStabilizerTrivialLocal_typePrimesLarge_iff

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
theorem _root_.solution (h : UnipotentLevelStabilisers.TypePrimesLarge D) : Formalism.MainNotions.StandardLattice.GBig D :=
  ⟨0, (typePrimesLarge_iff D).mp h 0⟩
end GlobalTheory.Proof.ColumnStabilizerTrivialLocal
