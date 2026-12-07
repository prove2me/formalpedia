-- Prove2me | solution 2 for GlobalTheory.ClassFin.CosetSep.mem_vanC
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:53:17.72748+00:00
-- url     : https://prove2.me/submissions/0608b00b-22b6-4824-ac67-c81277591bca

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_5c.hex_de.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsLeftInvariantPolySeparatingCoset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin GlobalTheory.ClassFin.CosetSep
variable {ι : Type} [Fintype ι] [DecidableEq ι]
omit [Fintype ι] [DecidableEq ι]
theorem solution {S : Set (Matrix ι ι ℂ)} {f : MvPolynomial (ι × ι) ℂ} :
    f ∈ vanC S ↔ ∀ g ∈ S, evC f g = 0 := by 
  exact Iff.rfl
