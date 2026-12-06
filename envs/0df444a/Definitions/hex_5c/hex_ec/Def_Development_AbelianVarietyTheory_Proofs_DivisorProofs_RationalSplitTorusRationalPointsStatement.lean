-- Prove2me | Definitions.hex_5c.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSplitTorusRationalPointsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSplitTorusRationalPointsStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T18:48:21.35181+00:00
-- url     : https://prove2.me/theorems/5cecef86-622b-5f6c-9531-366665b57f18
-- title:
--   Rational Split Torus Rational Points Statement
-- statement:
--   Definitions and structural lemmas for Rational Split Torus Rational Points Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalSplitTorusRationalPointsStatement.lean

import Mathlib
import Definitions.hex_ba.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSplitTorusRationalPoints
import Mathlib
import Definitions.hex_9f.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIdTorusEltOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.StdPar GlobalTheory.IdTorus
open GlobalTheory.Doubling (absE conjUnit)
open scoped TensorProduct


