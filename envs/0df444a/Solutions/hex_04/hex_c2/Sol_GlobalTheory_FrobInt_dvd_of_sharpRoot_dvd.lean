-- Prove2me | solution 1 for GlobalTheory.FrobInt.dvd_of_sharpRoot_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T03:34:08.527675+00:00
-- url     : https://prove2.me/submissions/832120c2-7260-4c92-89ae-99cd02f31728

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_b1.hex_19.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ValuationCoeEqNorm
import Definitions.hex_12.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusIntegralityWittTiltAinf
import Theorems.hex_90.hex_24.Thm_GlobalTheory_FrobInt_sharpRoot_pow_succ
import Theorems.hex_03.hex_2a.Thm_GlobalTheory_FrobInt_mk_sharpRoot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
noncomputable section
open GlobalTheory GlobalTheory.FrobInt
open Ideal
variable {p : ℕ} [hp : Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (span {(p : O)}) O]
namespace GlobalTheory.FrobInt
theorem _root_.solution [IsDomain O] (a b : PreTilt O p) (ha : ∀ n, sharpRoot a n ≠ 0)
    (h : ∀ n, sharpRoot a n ∣ sharpRoot b n) : a ∣ b := by
  choose e he using h
  have hcomp : ∀ n, e (n + 1) ^ p = e n := by
    intro n
    have h2 := sharpRoot_pow_succ b n
    rw [he (n + 1), he n, mul_pow, sharpRoot_pow_succ] at h2
    exact mul_left_cancel₀ (ha n) h2
  let c : PreTilt O p := ⟨fun n => Ideal.Quotient.mk (span {(p : O)}) (e n), fun n => by
    show (Ideal.Quotient.mk (span {(p : O)}) (e (n + 1))) ^ p = _
    rw [← map_pow, hcomp]⟩
  refine ⟨c, Perfection.ext fun n => ?_⟩
  show PreTilt.coeff n b = PreTilt.coeff n (a * c)
  rw [map_mul, ← mk_sharpRoot, ← mk_sharpRoot, he n, map_mul]
  rfl
end GlobalTheory.FrobInt
