-- Prove2me | Definitions.hex_7b.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousGLAdelicProjectionsInclusions
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousGLAdelicProjectionsInclusions
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-08T00:13:28.458482+00:00
-- url     : https://prove2.me/theorems/7b42f76d-a4a7-517f-ad9d-43cfe0b28cdb
-- title:
--   Continuous GLAdelic Projections Inclusions
-- statement:
--   Definitions and structural lemmas for Continuous GLAdelic Projections Inclusions, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousGLAdelicProjectionsInclusions.lean

import Mathlib
import Definitions.hex_29.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspRapidDecaySiegelGL_ef5aadc944433f57
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_66.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SetIntegralNormRmulLe
import Definitions.hex_10.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContinuousIntegralInvMulOfLocallyIntegrable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.CuspQuot GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace MeasureTheory Matrix
namespace GlobalTheory.GLProj
end GlobalTheory.GLProj


