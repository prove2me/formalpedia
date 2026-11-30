-- Prove2me | Definitions.hex_4d.hex_58.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselColumnStepsFunctionalEigenStatement
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselColumnStepsFunctionalEigenStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T14:01:44.301048+00:00
-- url     : https://prove2.me/theorems/4d58d971-ee69-5440-90c1-b3812e17f284
-- title:
--   Bessel Column Steps Functional Eigen Statement
-- statement:
--   Definitions and structural lemmas for Bessel Column Steps Functional Eigen Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BesselColumnStepsFunctionalEigenStatement.lean

import Mathlib
import Definitions.hex_87.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselColumnStepsFunctionalEigen
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal


