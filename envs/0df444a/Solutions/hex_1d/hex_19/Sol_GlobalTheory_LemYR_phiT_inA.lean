-- Prove2me | solution 1 for GlobalTheory.LemYR.phiT_inA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T22:17:00.943371+00:00
-- url     : https://prove2.me/submissions/36eec0ce-8ef1-46a9-abcf-6d9b04989f72

import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_75.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusOfPadic
import Definitions.hex_1e.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TiltIsDomainValuationRing
import Definitions.hex_f7.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusTwistedDivisibilityStatement
import Definitions.hex_80.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfCoefficientPsiProperty

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LemYR
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O] {Λ : Type} [CommRing Λ] [Algebra ℤ_[p] Λ]
namespace GlobalTheory.LemYR
theorem _root_.solution (a : Ainf p O) : phiT (inA a : RL p O Λ) = inA (WittVector.frobenius a) := by
  show phiT (a ⊗ₜ 1) = WittVector.frobenius a ⊗ₜ 1
  rfl
end GlobalTheory.LemYR
