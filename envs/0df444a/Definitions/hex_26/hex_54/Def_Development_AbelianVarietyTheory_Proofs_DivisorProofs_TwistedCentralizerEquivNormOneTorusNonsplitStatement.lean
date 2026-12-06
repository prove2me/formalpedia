-- Prove2me | Definitions.hex_26.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedCentralizerEquivNormOneTorusNonsplitStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedCentralizerEquivNormOneTorusNonsplitStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T23:02:27.461561+00:00
-- url     : https://prove2.me/theorems/26542e85-96eb-5d96-a583-5aec71b8b836
-- title:
--   Twisted Centralizer Equiv Norm One Torus Nonsplit Statement
-- statement:
--   Definitions and structural lemmas for Twisted Centralizer Equiv Norm One Torus Nonsplit Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedCentralizerEquivNormOneTorusNonsplitStatement.lean

import Mathlib
import Definitions.hex_28.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedCentralizerEquivNormOneTorusNonsplit
import Mathlib
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LinearDescent
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_c4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulMat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT
open scoped Classical


