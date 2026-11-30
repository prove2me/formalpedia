-- Prove2me | Definitions.hex_2f.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateEpsilonTransportStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateEpsilonTransportStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T06:28:25.044533+00:00
-- url     : https://prove2.me/theorems/2f72c2c9-f190-5b54-a9a8-e91463dd62cf
-- title:
--   Tate Epsilon Transport Statement
-- statement:
--   Definitions and structural lemmas for Tate Epsilon Transport Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TateEpsilonTransportStatement.lean

import Mathlib
import Definitions.hex_b1.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateEpsilonTransport
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Langlands
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.Published
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


