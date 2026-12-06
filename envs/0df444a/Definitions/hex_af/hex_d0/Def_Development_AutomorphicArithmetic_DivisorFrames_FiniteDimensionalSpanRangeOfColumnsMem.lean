-- Prove2me | Definitions.hex_af.hex_d0.Def_Development_AutomorphicArithmetic_DivisorFrames_FiniteDimensionalSpanRangeOfColumnsMem
-- name    : Development_AutomorphicArithmetic_DivisorFrames_FiniteDimensionalSpanRangeOfColumnsMem
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T06:23:56.99895+00:00
-- url     : https://prove2.me/theorems/afd02c32-bc84-5005-bc48-e0cb4db1df5e
-- title:
--   Finite Dimensional Span Range Of Columns Mem
-- statement:
--   Definitions and structural lemmas for Finite Dimensional Span Range Of Columns Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/FiniteDimensionalSpanRangeOfColumnsMem.lean

import Mathlib
import Definitions.hex_2f.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Gl2LocalToAdelicEmbedding
import Definitions.hex_59.hex_76.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ULieDefs
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ComplexConjugate ContDiff
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.GLTwoHecke GlobalTheory.StdPar GlobalTheory.ULie
open GlobalTheory.Doubling (absE ideleAtInf)
open GlobalTheory.UAut (IsMaxCpt)


