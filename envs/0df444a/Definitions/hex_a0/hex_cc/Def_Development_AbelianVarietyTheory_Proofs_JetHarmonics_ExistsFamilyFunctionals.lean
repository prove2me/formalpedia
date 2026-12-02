-- Prove2me | Definitions.hex_a0.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFamilyFunctionals
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFamilyFunctionals
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-02T18:20:25.34873+00:00
-- url     : https://prove2.me/theorems/a0ccd47e-5ac1-5115-8f34-6f3b0c7e0c09
-- title:
--   Exists Family Functionals
-- statement:
--   Definitions and structural lemmas for Exists Family Functionals, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsFamilyFunctionals.lean

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_a4.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Jets_TauZero
import Definitions.hex_e8.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselGapExistsFunctionalStatement
import Definitions.hex_87.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselDatumBothSidesAreSidesStatement
import Definitions.hex_e9.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NumericalFamilyShapeGaps
import Definitions.hex_87.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AbsCoordLeOfLOneNormLe
import Definitions.hex_0c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HaarEqSmul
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


