-- Prove2me | solution 1 for GlobalTheory.Shin.BlockPar.sm_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:29:16.94286+00:00
-- url     : https://prove2.me/submissions/c3d99641-01eb-45cd-88bc-8ec86ae22135

import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_19.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockParabolicSubgroupLeviProjection

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.BlockPar
variable {F : Type} [Field F] {a b : ℕ}
namespace GlobalTheory.Shin.BlockPar
theorem _root_.solution (M N : Matrix (Fin (a + b)) (Fin (a + b)) F) : sm (M * N) = sm M * sm N :=
  (Matrix.submatrix_mul_equiv M N _ _ _).symm
end GlobalTheory.Shin.BlockPar
