-- Prove2me | solution 2 for PositivityTheory.KB.BlockInvariants.BlockSumPreservesCone.coe_stab
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:59:18.520986+00:00
-- url     : https://prove2.me/submissions/9dd325f2-30b6-4fd9-90ba-76832f372a42

import Definitions.hex_e5.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PStab
import Definitions.hex_0b.hex_c5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_Transport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open scoped Kronecker ComplexOrder
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockInvariants
open PositivityTheory.KB.BlockInvariants.BlockSumPreservesCone
variable {L : Type} [Field L] [NumberField L]
theorem solution {R : Type} [CommRing R] {n N : ℕ} (h : n ≤ N) (g : GL (Fin n) R) :
    ((stab R n N h g : GL (Fin N) R) : Matrix (Fin N) (Fin N) R) = padMat R (g : Matrix (Fin n) (Fin n) R) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
