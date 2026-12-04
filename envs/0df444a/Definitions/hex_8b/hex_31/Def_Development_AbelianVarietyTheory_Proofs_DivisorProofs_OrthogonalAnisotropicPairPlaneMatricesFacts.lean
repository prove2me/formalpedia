-- Prove2me | Definitions.hex_8b.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrthogonalAnisotropicPairPlaneMatricesFacts
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrthogonalAnisotropicPairPlaneMatricesFacts
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T21:50:18.878686+00:00
-- url     : https://prove2.me/theorems/8b3195b7-03ce-58ae-a1ce-c3f610d5a3bc
-- title:
--   Orthogonal Anisotropic Pair Plane Matrices Facts
-- statement:
--   Definitions and structural lemmas for Orthogonal Anisotropic Pair Plane Matrices Facts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrthogonalAnisotropicPairPlaneMatricesFacts.lean

import Mathlib
import Definitions.hex_71.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published GlobalTheory.QSA GlobalTheory.PlaneSU
open scoped TensorProduct Quaternion
noncomputable section
namespace GlobalTheory.PlaneSU
open Matrix
section PlaneFacts
variable {F E : Type} [Field F] [Field E] [Algebra F E] {M : ℕ}
end PlaneFacts
end GlobalTheory.PlaneSU


