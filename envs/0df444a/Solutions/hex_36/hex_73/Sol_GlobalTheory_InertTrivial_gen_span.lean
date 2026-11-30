-- Prove2me | solution 1 for GlobalTheory.InertTrivial.gen_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:40:19.813044+00:00
-- url     : https://prove2.me/submissions/effde47d-c795-4958-be37-38129e0265a3

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_6d.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjInvolutiveAndExistsHalfIdempotent
import Definitions.hex_d3.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIdeleGenerator
import Definitions.hex_db.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRealSpanEqConjFixedPrimeMulRelNormStatement
import Definitions.hex_20.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfIdem
import Definitions.hex_a4.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPrimeNatCastMem
import Definitions.hex_be.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharacterTrivialAtInertPrimes
import Theorems.hex_ea.hex_a7.Thm_GlobalTheory_NormSum_VacMove_inc_int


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
theorem _root_.solution (t : 𝓞 D.host.E) (a : D.host.Eˣ) (h : (a : D.host.E) = t) :
    Gen D (Ideal.span {t}) (Units.map (inc D).toMonoidHom a) := by
  have h1 : ((Units.map (inc D).toMonoidHom a : (AE D)ˣ) : AE D) = inc D (t : D.host.E) := by
    rw [← h]; rfl
  refine ⟨h1 ▸ VacMove.inc_int D t, ?_⟩
  rw [Ideal.map_span, Set.image_singleton]
  congr 2
  exact Subtype.ext h1.symm
end GlobalTheory.InertTrivial
