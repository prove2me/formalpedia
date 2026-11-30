-- Prove2me | Definitions.hex_e3.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_HermitianForms_ExistsIsCharAFOfStd
-- name    : Development_AutomorphicSpectrum_Proofs_HermitianForms_ExistsIsCharAFOfStd
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T14:55:52.259117+00:00
-- url     : https://prove2.me/theorems/e3ff7aff-2cf6-560b-a4f0-90306996ba16
-- title:
--   Exists Is Char AFOf Std
-- statement:
--   Definitions and structural lemmas for Exists Is Char AFOf Std, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/HermitianForms/ExistsIsCharAFOfStd.lean

import Mathlib
import Definitions.hex_fc.hex_42.Def_Formalism_UnipotentAdelicQuotients_SiegelWeilUnitaryConvergent
import Definitions.hex_04.hex_78.Def_Formalism_UnipotentAdelicQuotients_StdAdditiveCharExists
import Definitions.hex_90.hex_ef.Def_Formalism_PeriodIntegrals_ExplicitFormulaCounts_BridgeStdAddChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory HeckeCharacterZeroLocus.SiegelWeilU
open scoped TensorProduct
namespace GlobalTheory.CompanionTheory.AdelicChar
end GlobalTheory.CompanionTheory.AdelicChar


