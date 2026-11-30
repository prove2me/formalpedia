-- Prove2me | Definitions.hex_78.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimeWindow
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimeWindow
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T06:01:18.306706+00:00
-- url     : https://prove2.me/theorems/78931b68-3132-447e-a8f8-f2550dadabcc
-- title:
--   Exists Prime Window
-- statement:
--   Definitions and structural lemmas for Exists Prime Window, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPrimeWindow.lean

import Mathlib
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
import Definitions.hex_d9.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_FrobeniusTorusMinpolyDegreeRootPowerSum
import Definitions.hex_c5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CentralBinomLePowCardPrimesBetween
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
namespace GlobalTheory.MemN.GoodEx
variable {g : ℕ} [Fact g.Prime]
def Gen (d : ℕ) (T : Finset (ZMod g)ˣ) (x : Fbar g) : Prop :=
  x ≠ 0 ∧ (minpoly (ZMod g) x).natDegree = d ∧
    (∀ l s a : ℕ, l.Prime → 0 < a → a < d → (x ^ l ^ s) ^ g ^ a = x ^ l ^ s → Exc g d l) ∧
    ∀ l s : ℕ, l.Prime → ∀ t ∈ T, x ^ l ^ s ≠ algebraMap (ZMod g) (Fbar g) (t : ZMod g) ^ l ^ s
end GlobalTheory.MemN.GoodEx
namespace GlobalTheory.MemN
open Formalism.BasicNotions GlobalTheory.Mem
end GlobalTheory.MemN


