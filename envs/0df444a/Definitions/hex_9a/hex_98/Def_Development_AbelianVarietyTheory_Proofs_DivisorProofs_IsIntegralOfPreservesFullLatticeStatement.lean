-- Prove2me | Definitions.hex_9a.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOfPreservesFullLatticeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOfPreservesFullLatticeStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T19:01:31.842826+00:00
-- url     : https://prove2.me/theorems/9a989983-798e-5a63-a18e-6768f79e45cb
-- title:
--   Is Integral Of Preserves Full Lattice Statement
-- statement:
--   Definitions and structural lemmas for Is Integral Of Preserves Full Lattice Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralOfPreservesFullLatticeStatement.lean

import Mathlib
import Definitions.hex_4c.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOfPreservesFullLattice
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


