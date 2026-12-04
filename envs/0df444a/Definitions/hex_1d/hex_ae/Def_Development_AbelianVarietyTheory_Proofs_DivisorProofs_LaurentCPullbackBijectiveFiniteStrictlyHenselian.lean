-- Prove2me | Definitions.hex_1d.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentCPullbackBijectiveFiniteStrictlyHenselian
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentCPullbackBijectiveFiniteStrictlyHenselian
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T10:57:57.780487+00:00
-- url     : https://prove2.me/theorems/1dae5839-52dd-5003-8b0a-1ebfeb189ae7
-- title:
--   Laurent CPullback Bijective Finite Strictly Henselian
-- statement:
--   Definitions and structural lemmas for Laurent CPullback Bijective Finite Strictly Henselian, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LaurentCPullbackBijectiveFiniteStrictlyHenselian.lean

import Mathlib
import Definitions.hex_39.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentVarUnit
import Definitions.hex_a1.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentMapIsIntegral
import Definitions.hex_e9.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HZeroPullbackTwistBijective
import Definitions.hex_c5.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyProdRingProjectionsBijective
import Definitions.hex_a9.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCohomologyZeroStrictlyHenselianEquiv
import Definitions.hex_bd.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAlgebraStrictlyHenselianInductionStatement
import Definitions.hex_07.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleHomotopyInvariantTwistsOfRingEquiv
import Definitions.hex_55.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCohomologyLaurentVanishingFiniteAlgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite Simplicial GlobalTheory.EtC GlobalTheory.EtC.GmStep
noncomputable section
namespace GlobalTheory.EtC.SpecMapPullbackFunctoriality
abbrev PC (q : ℕ) (T : Type) [CommRing T] : Prop :=
  ∀ i : ℤ, Function.Bijective (pull _ (spMap (LaurentPolynomial.C : T →+* LaurentPolynomial T)) (tw q i) 0)
end GlobalTheory.EtC.SpecMapPullbackFunctoriality


