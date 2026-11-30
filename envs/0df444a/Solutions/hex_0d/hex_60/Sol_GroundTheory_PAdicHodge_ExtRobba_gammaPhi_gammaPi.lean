-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ExtRobba.gammaPhi_gammaPi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T22:46:08.095676+00:00
-- url     : https://prove2.me/submissions/31826c46-51b1-46fe-9bc5-6f977b1c2895

import Mathlib
import Definitions.hex_1c.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaCohen
import Definitions.hex_75.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaGamma
import Theorems.hex_5e.hex_cb.Thm_GroundTheory_PAdicHodge_ExtRobba_gammaPi_eq
import Theorems.hex_71.hex_14.Thm_GroundTheory_PAdicHodge_ExtRobba_gammaPhi_tmul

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
variable (a : ℕ) (σ : normInteger K →+* normInteger K)
namespace GroundTheory.PAdicHodge.ExtRobba
theorem _root_.solution (hσ : ∀ x, residue (normInteger K) (σ x) = residue (normInteger K) x ^ p ^ a) (ϖ : normInteger K) : gammaPhi p ι a σ hσ (gammaPi p ι ϖ) = gammaPi p ι (σ ϖ) := by
  rw [gammaPi_eq, gammaPhi_tmul, map_one, gammaPi_eq]
end GroundTheory.PAdicHodge.ExtRobba
