-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.UnitNorm.evalRight_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:18:19.253162+00:00
-- url     : https://prove2.me/submissions/569cce00-1f67-491a-9179-598924f49b30

import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_b6.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormMapIntegralProperty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitNorm
open PositivityTheory.Rg.Tf.Loc
noncomputable section
variable {O O' E : Type} [CommRing O] [CommRing O'] [Algebra O O'] [Field E] [Algebra O E]
  {n : ℕ}
theorem solution (P : O[X]) (M : Matrix (Fin n) (Fin n) E) (hM : aeval M P = 0) (f : O[X]) :
    evalRight P M hM (AdjoinRoot.mk P f) = aeval M f := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
