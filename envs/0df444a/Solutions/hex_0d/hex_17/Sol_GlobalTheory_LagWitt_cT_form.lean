-- Prove2me | solution 1 for GlobalTheory.LagWitt.cT_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T00:40:35.019894+00:00
-- url     : https://prove2.me/submissions/633b0ede-852c-434a-b50f-cda10eddc9bb

import Mathlib
import Definitions.hex_b3.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameOfFst
import Definitions.hex_25.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRationalUnitaryDoubledLagrangianFrameWitt
import Theorems.hex_f3.hex_9a.Thm_GlobalTheory_LagWitt_cT_cT
import Theorems.hex_c3.hex_23.Thm_GlobalTheory_AutFunCounterexample_cT_cT


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open GlobalTheory.RawLift GlobalTheory.SWLagTerms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LagWitt
open Matrix Formalism.UG
variable {K : Type} [Field K] (σ : K →+* K)
namespace GlobalTheory.LagWitt
theorem _root_.solution (hσ : ∀ x, σ (σ x) = x) {m ι κ : Type} [Fintype m] (J : Matrix m m K) (hJ : cT σ J = J)
    (Z : Matrix m ι K) (X : Matrix m κ K) : cT σ (cT σ Z * J * X) = cT σ X * J * Z := by
  rw [_root_.Formalism.UG.cT_mul, _root_.Formalism.UG.cT_mul, cT_cT σ hσ, hJ, Matrix.mul_assoc]
end GlobalTheory.LagWitt
