-- Prove2me | Definitions.hex_2d.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FinAdeleAlgebraMapInj
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_FinAdeleAlgebraMapInj
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T03:35:26.489106+00:00
-- url     : https://prove2.me/theorems/2db0b841-95d1-4d7d-aad8-b69cf186591d
-- title:
--   Fin Adele Algebra Map Inj
-- statement:
--   Definitions and structural lemmas for Fin Adele Algebra Map Inj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FinAdeleAlgebraMapInj.lean

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.Forms Formalism.UG Matrix NumberField IsDedekindDomain
open scoped InnerProductSpace TensorProduct
namespace GlobalTheory.ClassDict
end GlobalTheory.ClassDict


