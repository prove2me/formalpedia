-- Prove2me | solution 1 for GroundTheory.PAdicHodge.AnnulusRing.eq_zpow_mul_aeval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T14:35:33.537045+00:00
-- url     : https://prove2.me/submissions/95ae32ff-4003-47f5-8294-f144a662dcf1

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_84.hex_ea.Def_GroundTheory_PAdicHodge_RobbaDivision
import Definitions.hex_ec.hex_d1.Def_GroundTheory_PAdicHodge_RobbaPreparation
import Definitions.hex_af.hex_44.Def_GroundTheory_PAdicHodge_RobbaAnnulusBezout
import Theorems.hex_a5.hex_ee.Thm_GroundTheory_PAdicHodge_AnnulusRing_coeff_unitT_zpow
import Theorems.hex_93.hex_ee.Thm_GroundTheory_PAdicHodge_AnnulusRing_coeff_aeval_alt
import Theorems.hex_44.hex_6a.Thm_GroundTheory_PAdicHodge_AnnulusRing_coeff_mul
import Theorems.hex_d2.hex_89.Thm_GroundTheory_PAdicHodge_Laurent_cmul_single_left
import Theorems.hex_db.hex_e2.Thm_GroundTheory_PAdicHodge_Laurent_rev_apply
import Theorems.hex_b9.hex_3e.Thm_GroundTheory_PAdicHodge_Laurent_rev_rev
import Theorems.hex_c6.hex_30.Thm_GroundTheory_PAdicHodge_Robba_coeff_mul
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_apply
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_rev
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent Polynomial
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.AnnulusRing
variable {I : Set ℝ} [Fact (∃ ρ ∈ I, 0 < ρ)]
namespace GroundTheory.PAdicHodge.AnnulusRing
theorem _root_.solution (P : AnnulusRing K I) {L H : ℤ}
    (hsupp : ∀ n, (n < L ∨ H < n) → P.coeff n = 0) :
    ∃ p : K[X], P = ((unitT ^ L : (AnnulusRing K I)ˣ) : AnnulusRing K I) * aeval T p := by
  refine ⟨∑ i ∈ Finset.range (H - L + 1).toNat, monomial i (P.coeff (L + i)), ?_⟩
  ext n
  rw [coeff_mul, coeff_unitT_zpow, coeff_aeval_alt, cmul_single_left]
  simp only [one_mul, polySeq, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_range]
  by_cases h1 : 0 ≤ n - L
  · rw [if_pos h1]
    by_cases h2 : (n - L).toNat < (H - L + 1).toNat
    · rw [if_pos h2]; congr 1; omega
    · rw [if_neg h2]; exact hsupp n (Or.inr (by omega))
  · rw [if_neg h1]; exact hsupp n (Or.inl (by omega))
end GroundTheory.PAdicHodge.AnnulusRing
