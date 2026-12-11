-- Prove2me | Definitions.hex_73.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalIsotropicStabiliserSplitLatticeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalIsotropicStabiliserSplitLatticeStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T21:57:17.71774+00:00
-- url     : https://prove2.me/theorems/7346679d-bf3c-504f-abce-3ad65b2026d7
-- title:
--   Rational Isotropic Stabiliser Split Lattice Statement
-- statement:
--   Definitions and structural lemmas for Rational Isotropic Stabiliser Split Lattice Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalIsotropicStabiliserSplitLatticeStatement.lean

import Mathlib
import Definitions.hex_48.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalIsotropicStabiliserSplitLattice
import Definitions.hex_90.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ScalesBy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.ResLine GlobalTheory.ResidueEisenstein
open GlobalTheory.Doubling (absE)


