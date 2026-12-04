-- Prove2me | solution 1 for GlobalTheory.PsCo.Pc3.ReproPf.star_evL
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T09:25:01.308646+00:00
-- url     : https://prove2.me/submissions/91e1d3a3-5a32-4061-ad19-19ac91355d2e

import Mathlib
import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_c1.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsReproducingPolynomialValueAtOneMaxCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory MvPolynomial
open Formalism.REAL (UJ KG toM toMK muK)
open GlobalTheory.PsCo.Pc1
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Pc3 GlobalTheory.PsCo.Pc3.ReproPf
variable {n : ℕ} (ε : Fin n → Bool)

theorem solution (P : Poly n) : ∃ Q : Poly n, Q.totalDegree ≤ P.totalDegree ∧
    ∀ k, star (evL ε P k) = evL ε Q k := by
  refine ⟨rename Sum.swap (map (starRingEnd ℂ) P), ?_, fun k => ?_⟩
  · exact (totalDegree_rename_le _ _).trans (Finset.sup_mono (support_map_subset _ _))
  · change (starRingEnd ℂ) (eval (pt ε k) P) = eval (pt ε k) (rename Sum.swap (map (starRingEnd ℂ) P))
    rw [eval_rename, eval_map, ← coe_eval₂Hom]
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p v hp =>
      simp only [map_mul, hp, eval_X, coe_eval₂Hom, eval₂_X]
      rcases v with x | x <;> simp [pt]
