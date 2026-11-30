-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_CP_fsNormPoly_le_supNorm_5e327f6ee7e3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:19:31.589766+00:00
-- url     : https://prove2.me/submissions/3a84b5dc-3065-4162-9b7f-3d2d76e33d59

import Mathlib
import Definitions.hex_cb.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyIntegral
import Definitions.hex_c4.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyChern
import Definitions.hex_63.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudy
import Theorems.hex_a7.hex_52.Thm_P2M_GroundTheory_Heights__Heights_CP_bddAbove_fsNormPoly_04d7169abdb0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open scoped LinearAlgebra.Projectivization ContDiff
open MeasureTheory Topology Set MvPolynomial
noncomputable section
variable {N : ℕ}
open GroundTheory.Heights₂.Heights.CP
namespace GroundTheory.Heights₂.Heights.CP
theorem _root_.solution {n : ℕ} {P : MvPolynomial (Fin (N + 1)) ℂ} (hP : P.IsHomogeneous n)
    (x : CP N) : fsNormPoly n P x ≤ supNorm n P :=
  le_ciSup (bddAbove_fsNormPoly hP) x
end GroundTheory.Heights₂.Heights.CP
