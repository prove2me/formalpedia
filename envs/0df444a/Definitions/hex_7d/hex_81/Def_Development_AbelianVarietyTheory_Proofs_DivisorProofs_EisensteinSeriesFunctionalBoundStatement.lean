-- Prove2me | Definitions.hex_7d.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinSeriesFunctionalBoundStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinSeriesFunctionalBoundStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T09:05:42.36694+00:00
-- url     : https://prove2.me/theorems/7d8173f0-841f-52bc-a3fe-db459e284cd3
-- title:
--   Eisenstein Series Functional Bound Statement
-- statement:
--   Definitions and structural lemmas for Eisenstein Series Functional Bound Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisensteinSeriesFunctionalBoundStatement.lean

import Mathlib
import Definitions.hex_cd.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinSeriesFunctionalBound
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)


