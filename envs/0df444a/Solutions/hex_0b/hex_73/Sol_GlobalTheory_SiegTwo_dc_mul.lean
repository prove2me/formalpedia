-- Prove2me | solution 1 for GlobalTheory.SiegTwo.dc_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T14:48:34.828584+00:00
-- url     : https://prove2.me/submissions/de480755-cba8-4259-bdd2-2473e6cf9559

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_1d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableAtGP
import Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitQExpansionCoeffsIntegral
import Definitions.hex_db.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitQExpansionCoefficients
import Definitions.hex_30.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerAnEqSiegelUnitOnComplex
import Definitions.hex_43.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisActionSiegelUnitInTower
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinsupp
import Theorems.hex_81.hex_c3.Thm_GlobalTheory_SiegTwo_tc_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open GlobalTheory.Sieg GlobalTheory.QFam GlobalTheory.SiegQ GlobalTheory.Sieg.DlogOne GlobalTheory.Sieg.Model Filter
open GlobalTheory GlobalTheory.SiegTwo
variable {M : ℕ} {A : ℤ} {v : ℂ}
namespace GlobalTheory.SiegTwo
theorem _root_.solution {U L U' L' : ℂ → ℂ} (h1 : Hol U) (h2 : Hol L) (h3 : Hol U') (h4 : Hol L') (n : ℕ) :
    dc (fun z => U z * U' z) (fun z => L z + L' z) n =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, dm (dc U L p.1) (dc U' L' p.2) := by
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sum, dc, dm, tc_mul h1 h3, conv]
  · have e : (fun z => U z * U' z * (L z + L' z)) = fun z => U z * (U' z * L' z) + (U z * L z) * U' z := by
      funext z; ring
    simp only [Prod.snd_sum, dc, dm, e]
    rw [tc_add (h1.fun_mul (h3.fun_mul h4)) ((h1.fun_mul h2).fun_mul h3), tc_mul h1 (h3.fun_mul h4),
      tc_mul (h1.fun_mul h2) h3]
    simp only [conv, Finset.sum_add_distrib]
end GlobalTheory.SiegTwo
