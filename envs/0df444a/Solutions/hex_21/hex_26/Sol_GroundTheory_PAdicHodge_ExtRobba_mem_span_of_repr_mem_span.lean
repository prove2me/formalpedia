-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ExtRobba.mem_span_of_repr_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T05:02:58.892139+00:00
-- url     : https://prove2.me/submissions/18c08694-c1c3-4d49-8075-6d6212320684

import Mathlib
import Definitions.hex_1c.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaCohen
import Definitions.hex_75.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaGamma
import Theorems.hex_79.hex_f9.Thm_GroundTheory_PAdicHodge_ExtRobba_wittOver_equiv_natCast
import Theorems.hex_ae.hex_11.Thm_GroundTheory_PAdicHodge_ExtRobba_repr_sum_tmul
import Theorems.hex_d0.hex_5d.Thm_GroundTheory_PAdicHodge_ExtRobba_repr_natCast_pow_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ExtRobba
open IsLocalRing WittVector Ideal TensorProduct
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)] [CharZero K]
variable (p : ℕ) [hp : Fact p.Prime] [CharP (ResidueField (normInteger K)) p]
  [PerfectRing (ResidueField (normInteger K)) p]
variable {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]
  [CharP L p] [PerfectRing L p]
variable (ι : ResidueField (normInteger K) →+* L)
variable {ϖ : normInteger K} (hϖ : Irreducible ϖ)
include hϖ
include hϖ
namespace GroundTheory.PAdicHodge.ExtRobba
theorem _root_.solution {x : Gamma p ι} {m : ℕ}
    (h : ∀ j, WittOver.equiv p ι ((gammaBasis p ι hϖ).repr x j) ∈ span {(p : WittVector p L) ^ m}) :
    x ∈ span {(p : Gamma p ι) ^ m} := by
  choose c hc using fun j => mem_span_singleton.1 (h j)
  set z : Gamma p ι := ∑ j, (WittOver.equiv p ι).symm (c j) ⊗ₜ (ϖ ^ (j : ℕ))
  have hx : x = (p : Gamma p ι) ^ m * z := by
    apply (gammaBasis p ι hϖ).repr.injective
    ext j
    rw [repr_natCast_pow_mul p ι hϖ, repr_sum_tmul p ι hϖ]
    apply (WittOver.equiv p ι).injective
    rw [hc j, map_mul, map_pow, wittOver_equiv_natCast, RingEquiv.apply_symm_apply]
  exact mem_span_singleton'.2 ⟨z, by rw [hx, mul_comm]⟩
end GroundTheory.PAdicHodge.ExtRobba
