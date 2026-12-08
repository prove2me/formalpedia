-- Prove2me | Definitions.hex_ee.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelSetAdelicGLExistsCompactDecomposition
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelSetAdelicGLExistsCompactDecomposition
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-08T04:13:37.444905+00:00
-- url     : https://prove2.me/theorems/eef66018-bee5-52cb-935f-44d06ee672e7
-- title:
--   Siegel Set Adelic GLExists Compact Decomposition
-- statement:
--   Definitions and structural lemmas for Siegel Set Adelic GLExists Compact Decomposition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelSetAdelicGLExistsCompactDecomposition.lean

import Mathlib
import Definitions.hex_29.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspRapidDecaySiegelGL_ef5aadc944433f57
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_21.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactConeDiagonalConjUpperTriangularStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspQuot GlobalTheory.AutGrowth MeasureTheory GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
open Pointwise Matrix
namespace GlobalTheory.SiegelSetGL
variable (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ)
end GlobalTheory.SiegelSetGL


