-- Prove2me | solution 1 for GlobalTheory.T.exists_prime_notInert_place_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:41:09.735328+00:00
-- url     : https://prove2.me/submissions/ea451909-008d-408b-9b71-63d35e5f00f8

import Mathlib
import Definitions.hex_e3.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimeNotInertPlaceOfMem
import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_f7.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimeNotInertPlaceOfMemStatement
import Theorems.hex_bd.hex_7a.Thm_GlobalTheory_FunObj_SqNum_exists_prime_notInert_place
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {D : D7} {T : Type} {L : LevCh D T} (P : Places L) (v : HeightOneSpectrum (𝓞 D.host.F)), v ∈ P.S0 → ∃ q : ℕ, q.Prime ∧ ¬ InertQ D q ∧ ((q : ℕ) : 𝓞 D.host.F) ∈ v.asIdeal := by
  first | exact @GlobalTheory.FunObj.SqNum.exists_prime_notInert_place | exact GlobalTheory.FunObj.SqNum.exists_prime_notInert_place | (intros; apply GlobalTheory.FunObj.SqNum.exists_prime_notInert_place <;> assumption)
end _root_.GlobalTheory.T
