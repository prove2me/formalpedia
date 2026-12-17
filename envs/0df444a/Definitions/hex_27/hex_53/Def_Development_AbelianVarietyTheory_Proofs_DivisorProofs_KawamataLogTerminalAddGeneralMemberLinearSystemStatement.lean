-- Prove2me | Definitions.hex_27.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KawamataLogTerminalAddGeneralMemberLinearSystemStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_KawamataLogTerminalAddGeneralMemberLinearSystemStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:38:22.081283+00:00
-- url     : https://prove2.me/theorems/2753bf63-c607-5a53-bfa4-e4b03f2f4854
-- title:
--   Kawamata Log Terminal Add General Member Linear System Statement
-- statement:
--   Definitions and structural lemmas for Kawamata Log Terminal Add General Member Linear System Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KawamataLogTerminalAddGeneralMemberLinearSystemStatement.lean

import Mathlib
import Definitions.hex_3f.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KawamataLogTerminalAddGeneralMemberLinearSystem
import Definitions.hex_12.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentreAtOfIsAt
import Definitions.hex_d8.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLogMult
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.QCoh GlobalTheory.Discrepancy GlobalTheory.PairStep


