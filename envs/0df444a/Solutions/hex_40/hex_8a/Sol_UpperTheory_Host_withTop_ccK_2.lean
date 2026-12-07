-- Prove2me | solution 2 for UpperTheory.Host.withTop_ccK
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:42:13.963562+00:00
-- url     : https://prove2.me/submissions/99dc6e04-e3c0-4b75-9df7-797575d0928f

import Mathlib
import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_be.hex_3c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_NonemptyFieldAxiomsCyclicPow
import Definitions.hex_00.hex_6c.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_ExistsHost
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.Host
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField
open scoped Pointwise
theorem solution {R : Ranks} (H : Host R) : (withTop H).ccK = ⊤ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
