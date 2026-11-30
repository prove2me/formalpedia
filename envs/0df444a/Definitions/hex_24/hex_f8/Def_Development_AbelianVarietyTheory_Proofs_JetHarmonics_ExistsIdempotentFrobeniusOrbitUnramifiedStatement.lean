-- Prove2me | Definitions.hex_24.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIdempotentFrobeniusOrbitUnramifiedStatement
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIdempotentFrobeniusOrbitUnramifiedStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T12:44:07.619338+00:00
-- url     : https://prove2.me/theorems/24f8361e-b4fc-5837-aaf7-a5412b0caac9
-- title:
--   Exists Idempotent Frobenius Orbit Unramified Statement
-- statement:
--   Definitions and structural lemmas for Exists Idempotent Frobenius Orbit Unramified Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsIdempotentFrobeniusOrbitUnramifiedStatement.lean

import Mathlib
import Definitions.hex_3e.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIdempotentFrobeniusOrbitUnramified
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators TensorProduct
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.GoodDepth
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ


