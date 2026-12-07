-- Prove2me | solution 2 for GlobalTheory.RealWeil.SchurSchwartz.qPart_trPt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:19:45.975546+00:00
-- url     : https://prove2.me/submissions/5fa763c5-6562-4e83-8f9d-37b058b5a693

import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_7a.hex_e6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RealMetaplecticRepresentation
import Definitions.hex_76.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchwartzUnitaryIntertwinerScalar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
noncomputable section
open MeasureTheory Complex
open scoped Real RealInnerProductSpace ComplexConjugate FourierTransform SchwartzMap
open GlobalTheory GlobalTheory.RealWeil GlobalTheory.RealWeil.SchurSchwartz
variable {l : Type} [Fintype l]
theorem solution (p : EuclideanSpace ℝ l) : qPart (trPt p) = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | (ext; simp) | simp | simp_all | ring | omega | tauto
