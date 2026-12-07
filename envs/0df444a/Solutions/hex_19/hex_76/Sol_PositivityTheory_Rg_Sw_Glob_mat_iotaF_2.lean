-- Prove2me | solution 2 for PositivityTheory.Rg.Sw.Glob.mat_iotaF
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:53:36.733546+00:00
-- url     : https://prove2.me/submissions/9ddd2710-3682-41ac-b296-83c16439d6eb

import Definitions.hex_e7.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_ContinuousAtMN
import Definitions.hex_b4.hex_ff.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_ReidxConjTranspose
import Theorems.hex_1f.hex_e2.Thm_Formalism_IndefR_Eqv_eq_thetaC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum
open GlobalTheory.StdUnn
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob
open EmbP
open Formalism.IndefR.Eqv (psiT thetaC eq_thetaC)
variable {D : D7} {n : ℕ}
theorem solution (τ : D.what₂.Tau) (y : GR n) : mat (iotaF τ y) = atMN D τ (reidx (mR y)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
