-- Prove2me | solution 1 for GlobalTheory.T.inPar_conj_of_mem_adjoin_incl_of_inPar_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T18:07:09.533649+00:00
-- url     : https://prove2.me/submissions/1ea89d2c-a512-46f3-8d08-1f7db7e2fa17

import Mathlib
import Definitions.hex_8d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjoinConjInPar
import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_da.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjoinConjInParStatement
import Theorems.hex_b3.hex_56.Thm_GlobalTheory_adjoin_conj_inPar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F F' : Type) [Field F] [Field F'] [Algebra F F'] (a n : ℕ) (γ y₀ : GL (Fin n) F) (δ : GL (Fin n) F'), (δ : Matrix (Fin n) (Fin n) F') ∈ Algebra.adjoin F' {((incl F F' n γ : GL (Fin n) F') : Matrix (Fin n) (Fin n) F')} → InPar a (y₀⁻¹ * γ * y₀) → InPar a ((incl F F' n y₀)⁻¹ * δ * incl F F' n y₀) := by
  first | (exact @GlobalTheory.adjoin_conj_inPar) | (exact GlobalTheory.adjoin_conj_inPar) | (intros; apply GlobalTheory.adjoin_conj_inPar <;> assumption)
end _root_.GlobalTheory.T
