-- Prove2me | Definitions.hex_c7.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalVectorIsotropicNondegeneratePlanes
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalVectorIsotropicNondegeneratePlanes
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T14:31:28.845892+00:00
-- url     : https://prove2.me/theorems/c77e6c74-fce4-5641-a540-a640ffd2833d
-- title:
--   Exists Rational Vector Isotropic Nondegenerate Planes
-- statement:
--   Definitions and structural lemmas for Exists Rational Vector Isotropic Nondegenerate Planes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRationalVectorIsotropicNondegeneratePlanes.lean

import Mathlib
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_e6.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitNormOne
import Definitions.hex_71.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitNormGramDetPlaneReductionStatement
import Definitions.hex_d7.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalUnitNormVectorIsotropicHermitianStatement
import Definitions.hex_48.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitNormGramDetRationalApproximationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published GlobalTheory.PlaneNorm
open scoped TensorProduct
namespace GlobalTheory.PlaneNorm
end GlobalTheory.PlaneNorm


