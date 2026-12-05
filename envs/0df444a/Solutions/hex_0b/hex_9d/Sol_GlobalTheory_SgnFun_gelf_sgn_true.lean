-- Prove2me | solution 1 for GlobalTheory.SgnFun.gelf_sgn_true
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:21:28.963792+00:00
-- url     : https://prove2.me/submissions/d3006885-48ef-4e22-a4e2-051421da3b2e

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_97.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SignedUnitaryGroupCompatStatement
import Definitions.hex_ea.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AutomorphicCuspFormsHermitianSpaceSignTwist
import Theorems.hex_c3.hex_ba.Thm_GlobalTheory_SgnFun_foldr_rderC_sgn_true
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
open GlobalTheory GlobalTheory.SgnFun
variable {D : D7}
variable {θ : InfFam D} {V : HSp D}
theorem solution (hL : SgnLaw θ true V) (τ : D.what₂.Tau) (k : ℕ) (f : GA D V → ℂ) :
    gelf θ (sgn true V) τ k (fun g => f (ofSgn true V g)) = fun g => gelf θ V τ k f (ofSgn true V g) := by
  funext g
  simp only [gelf, Finset.sum_apply]
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [foldr_rderC_sgn_true hL τ (k + 1) (fun a => Matrix.single (idx a) (idx (a + 1)) 1) f]
