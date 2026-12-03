-- Prove2me | solution 2 for GroundTheory.PAdicHodge.ExtRobba.gammaRed_gammaPi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T05:02:54.201167+00:00
-- url     : https://prove2.me/submissions/32b86bb3-0dc9-475b-b262-53f04ac90be2

import Mathlib
import Definitions.hex_1c.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaCohen
import Definitions.hex_75.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaGamma
import Theorems.hex_5e.hex_cb.Thm_GroundTheory_PAdicHodge_ExtRobba_gammaPi_eq
import Theorems.hex_5a.hex_8e.Thm_GroundTheory_PAdicHodge_ExtRobba_gammaRed_tmul_unif_pow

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
theorem _root_.solution : gammaRed p ι (gammaPi p ι ϖ) = 0 := by
  rw [gammaPi_eq, ← pow_one ϖ]
  exact gammaRed_tmul_unif_pow p ι hϖ 1 one_ne_zero
end GroundTheory.PAdicHodge.ExtRobba
