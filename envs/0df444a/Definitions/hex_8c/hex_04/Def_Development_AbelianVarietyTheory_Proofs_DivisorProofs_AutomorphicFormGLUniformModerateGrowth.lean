-- Prove2me | Definitions.hex_8c.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFormGLUniformModerateGrowth
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFormGLUniformModerateGrowth
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T04:50:29.101195+00:00
-- url     : https://prove2.me/theorems/8c04f76b-4d83-59f9-8291-ef73441aae1b
-- title:
--   Automorphic Form GLUniform Moderate Growth
-- statement:
--   Definitions and structural lemmas for Automorphic Form GLUniform Moderate Growth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AutomorphicFormGLUniformModerateGrowth.lean

import Mathlib
import Definitions.hex_29.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspRapidDecaySiegelGL_ef5aadc944433f57
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_a9.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFormEqOwnRealLieSmoothingStatement
import Definitions.hex_16.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothingGrowthExponentStatement
import Definitions.hex_a0.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WordEqSmoothingOfReproducedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspQuot GlobalTheory.AutGrowth MeasureTheory GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction


