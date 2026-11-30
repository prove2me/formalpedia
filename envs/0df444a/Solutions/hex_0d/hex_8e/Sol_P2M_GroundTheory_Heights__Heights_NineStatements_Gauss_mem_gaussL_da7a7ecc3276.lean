-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_Gauss_mem_gaussL_da7a7ecc3276
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:44:41.453131+00:00
-- url     : https://prove2.me/submissions/f68a83db-4ce6-4b4d-a872-4ed82e0ed68d

import Mathlib
import Definitions.hex_c3.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ThreeLeLevel
import Definitions.hex_83.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_GaussCM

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements GroundTheory.Heights₂.Heights.NineStatements.Gauss
open NumberField Polynomial
open scoped Matrix ComplexConjugate
namespace GroundTheory.Heights₂.Heights.NineStatements.Gauss
theorem _root_.solution {x : Fin 2 → Em} : x ∈ gaussL ↔ ∀ a, IsIntegral ℤ (x a) := Iff.rfl
end GroundTheory.Heights₂.Heights.NineStatements.Gauss
