-- Prove2me | solution 1 for Formalism.L2.Col.clPf_exists_of_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:36:58.027779+00:00
-- url     : https://prove2.me/submissions/bc520396-12cc-4446-b3d3-7a2f7ab63906

import Definitions.hex_dc.hex_b5.Def_Formalism_LocalToGlobal_Columns_ChainLawPhi
import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Definitions.hex_59.hex_c5.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiA
import Theorems.hex_fe.hex_f2.Thm_Formalism_L2_Th1_A_CubeR_mem_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
variable {k : Type} [CommRing k] {k₀ rS r t : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {N : ℕ} {X Y : ℕ → ℕ → k} {p p' : ℕ} (h : clPfMul N X Y p p' ≠ 0) :
    ∃ u, u < N ∧ X p u ≠ 0 ∧ Y u p' ≠ 0 := by
  by_contra hc
  push_neg at hc
  apply h
  unfold clPfMul
  apply Finset.sum_eq_zero
  intro u hu
  rw [Finset.mem_range] at hu
  by_cases hx : X p u = 0
  · rw [hx, zero_mul]
  · rw [hc u hu hx, mul_zero]
end Formalism.L2.Col
