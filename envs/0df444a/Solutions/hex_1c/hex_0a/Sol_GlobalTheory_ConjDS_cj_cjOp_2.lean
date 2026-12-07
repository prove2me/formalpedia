-- Prove2me | solution 2 for GlobalTheory.ConjDS.cj_cjOp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:08:27.1603+00:00
-- url     : https://prove2.me/submissions/a82242e2-fa4e-4dd5-b605-d3d64e50c342

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_67.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesModelOfDualParameter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.ConjDS
open Matrix Formalism.REAL Formalism.QuantumDeterminants
variable (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {H}
theorem solution (A : H →L[ℂ] H) (x : Cj H) : cj H (cjOp A x) = A (cj H x) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
