-- Prove2me | solution 2 for Formalism.InvariantFactorPaths.GelfandTsetlinBases.conjS_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:46:03.062884+00:00
-- url     : https://prove2.me/submissions/9ae49faf-331c-4519-a5f5-d1a2ec55bdd2

import Mathlib
import Definitions.hex_58.hex_5a.Def_Formalism_ThetaLogCoordinates_JacobiPathWeights_StatementE
import Definitions.hex_d0.hex_98.Def_Formalism_ThetaLogCoordinates_JacobiPathWeights_JacobiMinorProofs_ExistsSuppOfEvalNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset MvPolynomial
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.GelfandTsetlinBases
variable {ι ζ : Type*} {n : ℕ} {L : Type*} [CommRing L]
theorem solution (τ : Type*) (g gi : Matrix (Fin n) (Fin n) L) (last : Bool) (e : ℤ) :
    conjS τ g gi last e = g.map (cc τ L) * diagS (MvPolynomial τ L) n last e * gi.map (cc τ L) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
