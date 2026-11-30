-- Prove2me | solution 1 for GlobalTheory.SgInf.IsomBound.herm_re_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:15:41.116141+00:00
-- url     : https://prove2.me/submissions/155c75ab-bc97-4a72-a389-2e1c5e0bf380

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_01.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RegularPosCompl
import Definitions.hex_29.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelRegionNormBound
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_4f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsometryOpNormBoundedByTwoFrames
import Theorems.hex_d7.hex_bd.Thm_GlobalTheory_SgInf_IsomBound_norm_star_dot_le
import Theorems.hex_b7.hex_d8.Thm_GlobalTheory_SgInf_IsomBound_eucl_mulVec_of_unitary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.IsomBound
open GlobalTheory.SgInf.FrameBound
variable {n : ℕ} {ι : Type} [Fintype ι]
namespace GlobalTheory.SgInf.IsomBound
theorem _root_.solution {H : Matrix (Fin n) (Fin n) ℂ} (hH : Hᴴ * H = 1) (w : Fin n → ℂ) :
    (herm H w w).re ≤ eucl w ^ 2 := by
  refine (Complex.re_le_norm _).trans ?_
  unfold herm
  refine (norm_star_dot_le _ _).trans ?_
  rw [eucl_mulVec_of_unitary hH, sq]
end GlobalTheory.SgInf.IsomBound
