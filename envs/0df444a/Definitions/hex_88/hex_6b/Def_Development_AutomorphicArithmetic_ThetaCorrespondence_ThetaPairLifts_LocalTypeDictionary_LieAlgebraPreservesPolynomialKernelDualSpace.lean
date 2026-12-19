-- Prove2me | Definitions.hex_88.hex_6b.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_LieAlgebraPreservesPolynomialKernelDualSpace
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_LieAlgebraPreservesPolynomialKernelDualSpace
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-19T01:12:18.498572+00:00
-- url     : https://prove2.me/theorems/886b73f0-1f99-50cf-855b-beaa52a0a1e1
-- title:
--   Lie Algebra Preserves Polynomial Kernel Dual Space
-- statement:
--   Definitions and structural lemmas for Lie Algebra Preserves Polynomial Kernel Dual Space, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/LieAlgebraPreservesPolynomialKernelDualSpace.lean

import Definitions.hex_53.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DiscreteSpectrumResidualClassification
import Definitions.hex_36.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatchedMapsKernelIntegral
import Definitions.hex_cb.hex_fc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_BernsteinUnitaryProductIrreducible
import Definitions.hex_07.hex_f0.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_MemPolarizationStabilizerOfDualPair
import Definitions.hex_53.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatchedMapsKernelIntegralStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
section
open NumberField IsDedekindDomain
open scoped TensorProduct
namespace GlobalTheory.PolKerLieV
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
local notation "pureT" => GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure
end GlobalTheory.PolKerLieV
end
section
open NumberField IsDedekindDomain
open scoped TensorProduct
end


