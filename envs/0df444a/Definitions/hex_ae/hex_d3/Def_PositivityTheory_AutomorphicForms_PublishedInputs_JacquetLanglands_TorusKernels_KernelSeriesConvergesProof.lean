-- Prove2me | Definitions.hex_ae.hex_d3.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_KernelSeriesConvergesProof
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_KernelSeriesConvergesProof
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T11:21:49.960967+00:00
-- url     : https://prove2.me/theorems/aed33582-6bf5-4f99-ba94-a4bb08d7f9fa
-- title:
--   Kernel Series Converges Proof
-- statement:
--   Definitions and structural lemmas for Kernel Series Converges Proof, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/KernelSeriesConvergesProof.lean

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
namespace UpperTheory.Esk.KernelSeriesConvergence
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I]
end UpperTheory.Esk.KernelSeriesConvergence


