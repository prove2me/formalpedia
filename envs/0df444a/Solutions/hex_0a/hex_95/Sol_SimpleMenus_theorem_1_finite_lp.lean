-- Prove2me | solution 1 for SimpleMenus.theorem_1_finite_lp
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-10T15:22:09.185533+00:00
-- url     : https://prove2.me/submissions/b14ea336-57d7-4fe3-92f5-166eec1669fb

import Mathlib
import Definitions.hex_f2.hex_2b.Def_SimpleMenus_pay
import Definitions.hex_b7.hex_95.Def_SimpleMenus_rev
import Definitions.hex_5f.hex_71.Def_SimpleMenus_opt
import Definitions.hex_8e.hex_e6.Def_SimpleMenus_ambiguitySet
import Definitions.hex_d6.hex_69.Def_SimpleMenus_CR
import Definitions.hex_1a.hex_77.Def_SimpleMenus_IsPiece
import Definitions.hex_e3.hex_87.Def_SimpleMenus_ConstraintQualification
import Definitions.hex_44.hex_bc.Def_SimpleMenus_BreakpointAssumption
import Definitions.hex_f0.hex_e4.Def_SimpleMenus_ClosingSide
import Definitions.hex_77.hex_6b.Def_SimpleMenus_IsMergedGrid
import Definitions.hex_6c.hex_2e.Def_SimpleMenus_phiLow
import Definitions.hex_10.hex_7b.Def_SimpleMenus_Rsum
import Definitions.hex_da.hex_9b.Def_SimpleMenus_value4
import Theorems.hex_49.hex_dc.Thm_SimpleMenus_proposition_1
import Theorems.hex_89.hex_5b.Thm_SimpleMenus_theorem_1_constraint_reduction
import Theorems.hex_6e.hex_a3.Thm_SimpleMenus_theorem_1_lambda_reduction

open MeasureTheory Set SimpleMenus

theorem solution (vbar : ℝ) {K : ℕ} (phi : Fin K → ℝ → ℝ) (B : Finset ℝ)
    (hB : BreakpointAssumption vbar phi B) (hCS : ClosingSide phi B)
    (hCQ : ConstraintQualification vbar phi) {n : ℕ} (hn : 1 ≤ n) (v : Fin n → ℝ)
    (hv_mono : Monotone v) (hv_range : ∀ i, v i ∈ Icc 0 vbar) (u : Fin (n + B.card) → ℝ)
    (hu : IsMergedGrid v B u) :
    (∀ x ∈ stdSimplex ℝ (Fin n), CR vbar phi v x = value4 phi v x (extGrid u vbar)) ∧
    (⨆ x ∈ stdSimplex ℝ (Fin n), CR vbar phi v x) = value4Joint phi v (extGrid u vbar) := by
  have hA : Assumption1 vbar phi := by
    intro k
    refine ⟨(hB.2 k).1, B, hB.1.trans Ioo_subset_Icc_self, (hB.2 k).2.1⟩
  have hpart1 : ∀ x ∈ stdSimplex ℝ (Fin n),
      CR vbar phi v x = value4 phi v x (extGrid u vbar) := by
    intro x hx
    rw [(proposition_1 vbar phi hA hCQ n hn).1 v x hv_mono hv_range hx,
        theorem_1_constraint_reduction vbar phi B hB hCS v hv_mono hv_range u hu x hx,
        theorem_1_lambda_reduction vbar phi B hB.1 v hv_mono hv_range u hu x hx]
  refine ⟨hpart1, ?_⟩
  unfold value4Joint
  exact iSup_congr fun x => iSup_congr fun hx => hpart1 x hx
