-- Prove2me | solution 1 for GlobalTheory.MemN.GoodEx.mem_rootsBar_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:57:22.786972+00:00
-- url     : https://prove2.me/submissions/6c467dd0-6084-4c86-8c99-5e22e93c6f20

import Mathlib
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
import Definitions.hex_d9.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_FrobeniusTorusMinpolyDegreeRootPowerSum
import Definitions.hex_c5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CentralBinomLePowCardPrimesBetween
import Definitions.hex_78.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimeWindow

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
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.MemN.GoodEx
theorem _root_.solution {P Q : (ZMod g)[X]} (hP : P.Monic) (hQ : Q.Monic) {y : Fbar g} (h : y ∈ rootsBar (P * Q)) :
    y ∈ rootsBar P ∨ y ∈ rootsBar Q := by
  unfold rootsBar at *
  rwa [Polynomial.map_mul, roots_mul (mul_ne_zero (hP.map _).ne_zero (hQ.map _).ne_zero), Multiset.mem_add] at h
end GlobalTheory.MemN.GoodEx
