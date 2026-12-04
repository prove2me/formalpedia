-- Prove2me | Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFractionalIdealSmulMemLatticeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFractionalIdealSmulMemLatticeStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T00:54:33.06369+00:00
-- url     : https://prove2.me/theorems/7037ed61-70c3-59c9-8fbd-0fdbe275e1a2
-- title:
--   Exists Fractional Ideal Smul Mem Lattice Statement
-- statement:
--   Definitions and structural lemmas for Exists Fractional Ideal Smul Mem Lattice Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFractionalIdealSmulMemLatticeStatement.lean

import Mathlib
import Definitions.hex_29.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFractionalIdealSmulMemLattice
import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_0c.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLowLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix nonZeroDivisors
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.PlaneSkew


