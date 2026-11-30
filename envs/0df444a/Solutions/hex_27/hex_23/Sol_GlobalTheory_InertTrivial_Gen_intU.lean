-- Prove2me | solution 1 for GlobalTheory.InertTrivial.Gen.intU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:01:12.812137+00:00
-- url     : https://prove2.me/submissions/1f7c7c15-dc7a-4776-b1bd-afe646e622ef

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_6d.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjInvolutiveAndExistsHalfIdempotent
import Definitions.hex_d3.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIdeleGenerator
import Definitions.hex_db.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRealSpanEqConjFixedPrimeMulRelNormStatement
import Definitions.hex_20.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfIdem
import Definitions.hex_a4.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPrimeNatCastMem
import Definitions.hex_be.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharacterTrivialAtInertPrimes
import Theorems.hex_5a.hex_16.Thm_GlobalTheory_InertTrivial_assoc_of_span_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators Pointwise
open GlobalTheory GlobalTheory.InertTrivial
variable (D : D7)
variable {D}
namespace GlobalTheory.InertTrivial
namespace Gen
theorem _root_.solution {B : Ideal (𝓞 D.host.E)} {y z : (AE D)ˣ} (hy : Gen D B y) (hz : Gen D B z) :
    IntU D (y * z⁻¹) := by
  obtain ⟨h1, h2⟩ := hy
  obtain ⟨h3, h4⟩ := hz
  exact assoc_of_span_eq (OhE D) y z h1 h3 (h2.symm.trans h4)
end Gen
end GlobalTheory.InertTrivial
