-- Prove2me | solution 1 for MassDataIdxStIm.span_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:51:10.591454+00:00
-- url     : https://prove2.me/submissions/bc0fc746-a491-45b2-af89-cb9354ed4289

import Definitions.hex_8b.hex_0d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_RowFlagIff
import Definitions.hex_f0.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_MemSGIffFlagC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxStIm
open Matrix Formalism.FourierDecayAlt.S3
variable {K : Type} [Field K] {n : Type} [Fintype n] [DecidableEq n] {m : ℕ}
namespace MassDataIdxStIm
theorem _root_.solution (M : Matrix n n K) {w : n → K} {S : Set (n → K)} (h : w ∈ Submodule.span K S) :
    M *ᵥ w ∈ Submodule.span K ((fun u => M *ᵥ u) '' S) := by
  have e : (fun u => M *ᵥ u) = ⇑(Matrix.mulVecLin M) := rfl
  rw [e, Submodule.span_image]
  exact Submodule.mem_map_of_mem h
end MassDataIdxStIm
