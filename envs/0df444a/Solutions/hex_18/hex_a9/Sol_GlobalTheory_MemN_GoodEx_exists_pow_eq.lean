-- Prove2me | solution 1 for GlobalTheory.MemN.GoodEx.exists_pow_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:05:24.180122+00:00
-- url     : https://prove2.me/submissions/64ec9a0d-336e-413d-b708-97a357fd0ebd

import Mathlib
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
import Definitions.hex_d9.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_FrobeniusTorusMinpolyDegreeRootPowerSum
import Definitions.hex_c5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CentralBinomLePowCardPrimesBetween
import Definitions.hex_78.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimeWindow
import Theorems.hex_b5.hex_20.Thm_GlobalTheory_MemN_GoodEx_pow_primeToPart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Formalism.CyclotomicNorms
open GlobalTheory GlobalTheory.MemN GlobalTheory.MemN.GoodEx
namespace GlobalTheory.MemN.GoodEx
theorem _root_.solution {M : Type*} [Monoid M] {l : ℕ} (hl : l.Prime) {x y : M} (hx : IsOfFinOrder x)
    (hy : IsOfFinOrder y) (h : primeToPart l x = primeToPart l y) : ∃ s, x ^ l ^ s = y ^ l ^ s := by
  obtain ⟨a, ha⟩ := pow_primeToPart hl hx
  obtain ⟨b, hb⟩ := pow_primeToPart hl hy
  refine ⟨a + b, ?_⟩
  rw [pow_add, pow_mul, ← ha, h, ← pow_mul, mul_comm, pow_mul, hb, ← pow_mul]
end GlobalTheory.MemN.GoodEx
