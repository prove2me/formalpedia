-- Prove2me | Definitions.hex_4e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationGradedProjectionExistsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationGradedProjectionExistsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T22:40:35.341184+00:00
-- url     : https://prove2.me/theorems/4e1eb2fa-ba48-5bbf-99bb-929b8fa9ac45
-- title:
--   Filtration Graded Projection Exists Statement
-- statement:
--   Definitions and structural lemmas for Filtration Graded Projection Exists Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiltrationGradedProjectionExistsStatement.lean

import Mathlib
import Definitions.hex_8d.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationGradedProjectionExists
import Definitions.hex_2c.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFrameCokernelP
import Definitions.hex_31.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlueMorphismOfCompatibleFrames
import Definitions.hex_ec.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlagOfTriangularFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open GlobalTheory GlobalTheory.VB GlobalTheory.LieFilt GlobalTheory.GrFilt
open GlobalTheory.Twist (resM)
open scoped Classical


