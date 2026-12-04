-- Prove2me | Definitions.hex_b0.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFinIdele
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFinIdele
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T10:43:26.655497+00:00
-- url     : https://prove2.me/theorems/b0881293-4966-5f21-8f35-c54c5645b466
-- title:
--   Exists Fin Idele
-- statement:
--   Definitions and structural lemmas for Exists Fin Idele, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsFinIdele.lean

import Mathlib
import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GroundTheory.Global GroundTheory.Global.AdeleBaseChange GroundTheory.Global.SemiLocal
open scoped TensorProduct NumberField.AdeleRing WithZero
noncomputable section
namespace GlobalTheory.CompanionTheory.CMDelta
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
end GlobalTheory.CompanionTheory.CMDelta


