-- Prove2me | solution 2 for GlobalTheory.RealLift.QuadFock.cv_true
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T12:06:52.823042+00:00
-- url     : https://prove2.me/submissions/58b513c9-c302-4ba7-b2b1-a9b1a97f1393

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_7a.hex_e6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RealMetaplecticRepresentation
import Definitions.hex_29.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockToSchwartzIntertwinesMetaplecticQuadratic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open MeasureTheory Formalism.BasicNotions.TH GlobalTheory.RealLift GlobalTheory.RealWeil
noncomputable section
open GlobalTheory GlobalTheory.RealLift GlobalTheory.RealLift.QuadFock
variable {P Q R S : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
theorem solution (w : ι) (a : Ix P Q) (b : Ix R S) :
    cv (w, a, b, true) = (Pi.single w (Matrix.single a b Complex.I) : ι → Matrix (Ix P Q) (Ix R S) ℂ) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
