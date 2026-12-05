-- Prove2me | solution 1 for GlobalTheory.CovRep.isInducing_coe
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T05:37:00.583497+00:00
-- url     : https://prove2.me/submissions/3f18f834-a120-4d4f-8dff-4f1c10b14824

import Mathlib
import Definitions.hex_03.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TupMemLatT
import Definitions.hex_08.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousRepOfMatrixTuplePadicBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong Matrix
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.CovRep
variable {l : ℕ} [Fact l.Prime]
theorem solution : Topology.IsInducing (fun x : ℤ_[l] => (x : ℚ_[l])) := by
  exact { eq_induced := rfl }
