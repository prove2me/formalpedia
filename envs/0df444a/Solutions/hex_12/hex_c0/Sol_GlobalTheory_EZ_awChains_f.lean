-- Prove2me | solution 1 for GlobalTheory.EZ.awChains_f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T22:41:48.121793+00:00
-- url     : https://prove2.me/submissions/6d387707-843f-4490-a671-b28cbad3dd37

import Mathlib
import Definitions.hex_13.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTotalBiChains
import Definitions.hex_2b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelwiseEquivalenceIsEquivalence
import Definitions.hex_3f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBisimplicialShuffleOperatorsStatement
import Definitions.hex_d3.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlexanderWhitneyCompShuffleHomotopicIdStatement
import Definitions.hex_b4.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlexanderWhitneyHomotopyFormula
import Definitions.hex_2f.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BisimplicialAlexanderWhitneyHomotopyEquivStatement
import Definitions.hex_2f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EilenbergZilberHomotopyEquivalence
import Definitions.hex_76.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullAwChainsBijective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Opposite AlgebraicTopology
open GlobalTheory GlobalTheory.EZ
universe u v
variable (R : Type) [CommRing R]
namespace GlobalTheory.EZ
theorem _root_.solution (X : SimplicialObject GlobalTheory.EtC.Spc) (n : ℕ) : (awChains R X).f (-(n : ℤ)) = awZ R X n :=
  (ez R X).choose_spec n
end GlobalTheory.EZ
