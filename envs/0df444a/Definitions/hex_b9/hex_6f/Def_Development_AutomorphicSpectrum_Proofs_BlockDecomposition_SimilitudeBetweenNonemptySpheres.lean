-- Prove2me | Definitions.hex_b9.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SimilitudeBetweenNonemptySpheres
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SimilitudeBetweenNonemptySpheres
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T06:49:46.656149+00:00
-- url     : https://prove2.me/theorems/b96f9a9e-4197-5857-bb94-cdb237f84b7c
-- title:
--   Similitude Between Nonempty Spheres
-- statement:
--   Definitions and structural lemmas for Similitude Between Nonempty Spheres, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SimilitudeBetweenNonemptySpheres.lean

import Mathlib
import Definitions.hex_1a.hex_c3.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BinaryMassMeans_MeanVal
import Definitions.hex_c4.hex_e3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelWeilMeasureOfCongruentForm
import Definitions.hex_c3.hex_4d.Def_Development_WeilBound_CoreStatements_ThetaDilations_ThetaLint
import Definitions.hex_35.hex_11.Def_Development_WeilBound_CoreStatements_ThetaDilations_SdTransport
import Theorems.hex_f0.hex_36.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_StabilizerLevi_frame_0d474e499bcf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
namespace GlobalTheory.CompanionTheory.SimilExists
variable {F E : Type} [Field F] [Field E] [Algebra F E]
def frame (σ : E →ₐ[F] E) (J : Matrix (Fin 2) (Fin 2) E) (x : Fin 2 → E) : Matrix (Fin 2) (Fin 2) E :=
  !![x 0, -(σ (x 0) * J 0 1 + σ (x 1) * J 1 1); x 1, σ (x 0) * J 0 0 + σ (x 1) * J 1 0]
end GlobalTheory.CompanionTheory.SimilExists
end


