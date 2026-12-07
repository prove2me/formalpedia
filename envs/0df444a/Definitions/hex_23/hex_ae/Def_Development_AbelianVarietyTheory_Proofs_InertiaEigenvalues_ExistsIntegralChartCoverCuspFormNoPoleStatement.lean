-- Prove2me | Definitions.hex_23.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralChartCoverCuspFormNoPoleStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralChartCoverCuspFormNoPoleStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T20:31:53.190608+00:00
-- url     : https://prove2.me/theorems/23aed47c-2456-5723-8cca-b7638c5cb866
-- title:
--   Exists Integral Chart Cover Cusp Form No Pole Statement
-- statement:
--   Definitions and structural lemmas for Exists Integral Chart Cover Cusp Form No Pole Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIntegralChartCoverCuspFormNoPoleStatement.lean

import Mathlib
import Definitions.hex_c1.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralChartCoverCuspFormNoPole
import Mathlib
import Definitions.hex_37.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BddGood
import Definitions.hex_ba.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThGerm
import Definitions.hex_f0.hex_88.Def_Formalism_LocalToGlobal_ProjectiveLattices_MulCMemSec
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj


