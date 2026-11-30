-- Prove2me | Definitions.hex_12.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionDegreeSlopeBoundStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionDegreeSlopeBoundStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T15:35:23.951576+00:00
-- url     : https://prove2.me/theorems/1241046e-aa69-504c-b9fc-2fda777d5ccd
-- title:
--   Torus Extension Degree Slope Bound Statement
-- statement:
--   Definitions and structural lemmas for Torus Extension Degree Slope Bound Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusExtensionDegreeSlopeBoundStatement.lean

import Mathlib
import Definitions.hex_f1.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionDegreeSlopeBound
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LieHt
open scoped ComplexOrder


