-- Prove2me | Definitions.hex_f2.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerFiniteIndexChainStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerFiniteIndexChainStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-08T02:35:13.953474+00:00
-- url     : https://prove2.me/theorems/f223a878-4c64-5243-8716-2b09f74de73d
-- title:
--   Stabilizer Finite Index Chain Statement
-- statement:
--   Definitions and structural lemmas for Stabilizer Finite Index Chain Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabilizerFiniteIndexChainStatement.lean

import Mathlib
import Definitions.hex_ea.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerFiniteIndexChain
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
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


