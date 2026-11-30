-- Prove2me | solution 1 for GlobalTheory.SmoothForms.Reduce.den_cT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:25:44.688236+00:00
-- url     : https://prove2.me/submissions/fe1563e3-d428-42d3-9fa5-14a8cef60777

import Mathlib
import Definitions.hex_6d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_DenomBound
import Definitions.hex_f2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CompletedLatticeEqAdelicCompletionAndGram
import Definitions.hex_2d.hex_17.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FinitePartPreservesFormDetNormOne
import Definitions.hex_65.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RationalPointsAdelicUnitaryEqUnitary
import Definitions.hex_b3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicElementLatticeFullAndCompletion
import Definitions.hex_ef.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryLatticeSelfDualTraceForm
import Definitions.hex_2c.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryReductionPolynomialHeightBound
import Theorems.hex_af.hex_c2.Thm_GlobalTheory_SmoothForms_Reduce_sig_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.SmoothForms Matrix NumberField
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance 100] LieRing.ofAssociativeRing
open GlobalTheory GlobalTheory.SmoothForms GlobalTheory.SmoothForms.Reduce
variable {D : D7}
namespace GlobalTheory.SmoothForms.Reduce
theorem _root_.solution {n d : ℕ} (X : Matrix (Fin n) (Fin n) (Af D.host.F ⊗[D.host.F] D.host.E))
    (h : ∀ i j, d • X i j ∈ intAE D) (i j : Fin n) :
    d • Formalism.UG.cT (sigR (Af D.host.F) D.sp.cm.sig) X i j ∈ intAE D := by
  have h5 := sig_mem (h j i)
  rw [map_nsmul] at h5
  exact h5
end GlobalTheory.SmoothForms.Reduce
