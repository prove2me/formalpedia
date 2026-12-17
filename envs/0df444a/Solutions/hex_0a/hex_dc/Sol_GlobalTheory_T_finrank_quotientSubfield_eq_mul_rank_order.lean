-- Prove2me | solution 1 for GlobalTheory.T.finrank_quotientSubfield_eq_mul_rank_order
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:18:17.00823+00:00
-- url     : https://prove2.me/submissions/8cba14c3-7257-4bd3-9093-58271b98909f

import Mathlib
import Definitions.hex_9a.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankQuotientSubfieldEqMulRankOrder
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_12.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankQuotientSubfieldEqMulRankOrderStatement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_3a.hex_44.Thm_GlobalTheory_HSAmp_finrank_ratF_eq_mul_rank
import Theorems.hex_1d.hex_5e.Thm_GlobalTheory_SS_OrdProd_InSpan_closure
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_UU_RedOnto_Coords_succ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HSAmp
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k K : Type) [CommRing k] [IsDomain k] [Module.Finite ℤ k] [Field K] [CharZero K] (ι : k →+* K) (D : ℕ) (x : Fin (D + 1) → K), Function.Injective ι → AlgebraicIndependent ℤ (fun j : Fin D => x j.succ / x 0) → Module.finrank (ratF x) K = Module.finrank (Subfield.closure (Set.range ι ∪ Set.range fun j : Fin D => x j.succ / x 0)) K * Module.finrank ℤ k ∧ Function.Injective (MvPolynomial.eval₂Hom ι fun j : Fin D => x j.succ / x 0) := by
  first | exact @GlobalTheory.HSAmp.finrank_ratF_eq_mul_rank | exact GlobalTheory.HSAmp.finrank_ratF_eq_mul_rank | (intros; apply GlobalTheory.HSAmp.finrank_ratF_eq_mul_rank <;> assumption)
end _root_.GlobalTheory.T
