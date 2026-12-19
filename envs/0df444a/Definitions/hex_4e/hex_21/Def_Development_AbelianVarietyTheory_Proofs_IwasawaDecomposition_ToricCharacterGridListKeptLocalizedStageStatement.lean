-- Prove2me | Definitions.hex_4e.hex_21.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToricCharacterGridListKeptLocalizedStageStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToricCharacterGridListKeptLocalizedStageStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-19T07:07:49.784033+00:00
-- url     : https://prove2.me/theorems/4e215676-cfa4-5d22-bcae-9710543dcb57
-- title:
--   Toric Character Grid List Kept Localized Stage Statement
-- statement:
--   Definitions and structural lemmas for Toric Character Grid List Kept Localized Stage Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ToricCharacterGridListKeptLocalizedStageStatement.lean

import Mathlib
import Definitions.hex_49.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToricCharacterGridListKeptLocalizedStage
import Definitions.hex_83.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistDataAgreeAcrossCoefficientsLocalized
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR Formalism.IndefR.NX NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Tr GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up GlobalTheory.HeightCounting.Fin3
attribute [local instance] Formalism.BasicNotions.Host.cmStar


