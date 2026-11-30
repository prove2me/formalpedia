-- Prove2me | solution 1 for GlobalTheory.RealWeil.exists_deriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:29:21.717421+00:00
-- url     : https://prove2.me/submissions/75e31be3-7dbc-43af-9300-19f50fde078a

import Mathlib
import Definitions.hex_5a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralNormSqEqToL2
import Definitions.hex_bb.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulEqZeroOfInf
import Definitions.hex_0e.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergSmoothOfWeakDerivativeClosedSetStatement
import Definitions.hex_0f.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOscillatorActionUnitaryGroupHermitianStatement
import Definitions.hex_fa.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralEqOfNorms
import Theorems.hex_83.hex_c0.Thm_GlobalTheory_RealWeil_coe_toB
import Theorems.hex_1c.hex_53.Thm_Formalism_MainNotions_PrimeDegreeVariant_FamilyFreeObjectInputs_toB
import Theorems.hex_6f.hex_c1.Thm_GlobalTheory_FockCompare_smooth_iff_sm_and_real_lines
import Theorems.hex_61.hex_de.Thm_GlobalTheory_OrientedHeis_hasDerivAt_heisO
import Theorems.hex_62.hex_d9.Thm_GlobalTheory_OrientedHeis_heisO_zero
import Theorems.hex_4d.hex_8b.Thm_GlobalTheory_OrientedHeis_theta_dLine
import Theorems.hex_f9.hex_8e.Thm_GlobalTheory_RealWeil_coe_rhoV
import Theorems.hex_fe.hex_a9.Thm_GlobalTheory_RealWeil_ev_apply
import Theorems.hex_86.hex_11.Thm_GlobalTheory_SplitScalar_heisO_zero
import Theorems.hex_89.hex_c2.Thm_GlobalTheory_WeilVacMove_heisO_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct Kronecker ContDiff ComplexOrder BoundedContinuousFunction
open GlobalTheory GlobalTheory.RealWeil
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockCompare GlobalTheory.OrientedHeis
variable {D : D7} {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ Formalism.L2.Theta.AE D} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
namespace GlobalTheory.RealWeil
theorem _root_.solution (h : Chart θ σ) (hψ : IsStdChar D ψ (-1)) (F : BB ψ S T) (hF : IsThetaFunO ψ S T F.1)
    (z : Ix S T → ℂ) : ∃ F' : BB ψ S T, IsThetaFunO ψ S T F'.1 ∧ ∀ w,
      HasDerivAt (fun t : ℝ => ev _ _ w (rhoV hψ σ S T (t • z) F)) (ev _ _ w F') 0 := by
  obtain ⟨L, hL, e⟩ := (smooth_iff_sm_and_real_lines D θ σ h T S).2.2 (unvecL z)
  have h1 := theta_dLine h.inf hψ hL hF
  refine ⟨toB hψ _ h1, by rw [coe_toB]; exact h1, fun w => ?_⟩
  have h2 := hasDerivAt_heisO h.inf hψ hL hF w 0
  rw [L.map_zero, heisO_zero] at h2
  rw [ev_apply, coe_toB]
  convert h2 using 2 with t
  rw [ev_apply, coe_rhoV, e]
  unfold iotaV
  rw [map_smul]
end GlobalTheory.RealWeil
