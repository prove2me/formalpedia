-- Prove2me | Definitions.hex_43.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitarisableDegenerateSeries
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitarisableDegenerateSeries
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T14:18:06.356196+00:00
-- url     : https://prove2.me/theorems/4372aa10-c45e-5e19-972f-075081b68bce
-- title:
--   Is Unitarisable Degenerate Series
-- statement:
--   Definitions and structural lemmas for Is Unitarisable Degenerate Series, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsUnitarisableDegenerateSeries.lean

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_d0.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocallyConstantModulus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL
open scoped TensorProduct
namespace GlobalTheory.CompanionTheory.DegenerateSeries
end GlobalTheory.CompanionTheory.DegenerateSeries


