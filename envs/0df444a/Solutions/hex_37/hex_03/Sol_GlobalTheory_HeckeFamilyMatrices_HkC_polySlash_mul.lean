-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.HkC.polySlash_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:32:03.891902+00:00
-- url     : https://prove2.me/submissions/65e2975f-9069-4817-b95e-3974b49b7a73

import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_44.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorOnCocycleMapsCocycleCoboundaryConj
import Theorems.hex_d8.hex_ea.Thm_GlobalTheory_HeckeFamilyMatrices_HkC_polySlash_apply
import Theorems.hex_46.hex_65.Thm_GlobalTheory_HeckeFamilyMatrices_HkC_polySlash_monomial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
noncomputable section
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.HkC
namespace GlobalTheory.HeckeFamilyMatrices.HkC
theorem _root_.solution (h : Matrix (Fin 2) (Fin 2) ℤ) (m n : ℕ) (q r : ℂ[X]) (hq : q.natDegree ≤ m)
    (hr : r.natDegree ≤ n) : slP (m + n) h (q * r) = slP m h q * slP n h r := by
  have eq := as_sum_range' q (m + 1) (by omega)
  have er := as_sum_range' r (n + 1) (by omega)
  rw [polySlash_apply m h q, polySlash_apply n h r, Finset.sum_mul_sum]
  conv_lhs => rw [eq, er, Finset.sum_mul_sum]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun t ht => ?_
  simp only [Finset.mem_range] at hs ht
  rw [monomial_mul_monomial, polySlash_monomial _ _ _ _ (by omega)]
  have e : m + n - (s + t) = (m - s) + (n - t) := by omega
  rw [e, C_mul, pow_add, pow_add]; ring
end GlobalTheory.HeckeFamilyMatrices.HkC
