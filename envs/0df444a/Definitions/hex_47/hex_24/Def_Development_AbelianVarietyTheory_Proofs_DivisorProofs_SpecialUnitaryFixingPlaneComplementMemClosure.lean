-- Prove2me | Definitions.hex_47.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryFixingPlaneComplementMemClosure
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryFixingPlaneComplementMemClosure
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T01:19:25.424733+00:00
-- url     : https://prove2.me/theorems/4724d9ad-cb44-5390-981b-fe454af63a90
-- title:
--   Special Unitary Fixing Plane Complement Mem Closure
-- statement:
--   Definitions and structural lemmas for Special Unitary Fixing Plane Complement Mem Closure, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecialUnitaryFixingPlaneComplementMemClosure.lean

import Mathlib
import Definitions.hex_71.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbUnitary
import Definitions.hex_36.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrongApproximationQuaternionNormOneSplitStatement
import Definitions.hex_24.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianFormFiniteZerosOnLineCmExt
import Definitions.hex_0e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrthogonalAnisotropicPairPlaneMatricesFactsStatement
import Definitions.hex_10.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixFixesLowRankProjectorOfFixesRationalKernelStatement
import Definitions.hex_58.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFixingKernelEqOneAddLowRankOfUnitaryStatement
import Definitions.hex_99.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuaternionMatrixEqOfUnitaryDetOneStatement
import Definitions.hex_65.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOneAddLowRankEmbeddingQuaternionMatrixStatement
import Definitions.hex_28.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegInvRatioIsNormOfNegRatioIsNormStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published GlobalTheory.QSA GlobalTheory.PlaneSU
open scoped TensorProduct Quaternion
namespace GlobalTheory.PlaneSU
end GlobalTheory.PlaneSU
end


