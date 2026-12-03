-- Prove2me | Definitions.hex_7b.hex_74.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ImNegOfFramePeriodVectorStatement
-- name    : Development_AbelianVarietyTheory_Proofs_GenericRegularity_ImNegOfFramePeriodVectorStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T05:36:58.970478+00:00
-- url     : https://prove2.me/theorems/7b74f1a9-babb-5f5f-8ddb-62e7d35537fb
-- title:
--   Im Neg Of Frame Period Vector Statement
-- statement:
--   Definitions and structural lemmas for Im Neg Of Frame Period Vector Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/ImNegOfFramePeriodVectorStatement.lean

import Mathlib
import Definitions.hex_90.hex_56.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ImNegOfFramePeriodVector
import Definitions.hex_d1.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_RigFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Frames GlobalTheory.FrameUnif GlobalTheory.FrameNorm
open scoped Matrix nonZeroDivisors


