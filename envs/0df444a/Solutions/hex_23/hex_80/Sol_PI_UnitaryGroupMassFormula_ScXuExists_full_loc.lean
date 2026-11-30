-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.ScXuExists.full_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:04:27.659172+00:00
-- url     : https://prove2.me/submissions/d3d5d537-f915-4dd0-86b4-e0ecb402bc0b

import Definitions.hex_0d.hex_a7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeAutomorphismApprox_ValNatCastLtOne
import Definitions.hex_1c.hex_11.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeAutomorphismApprox_NatCastTmul
import Theorems.hex_af.hex_45.Thm_PI_UnitaryGroupMassFormula_ScXuExists_incl_mem_Lf
import Theorems.hex_a7.hex_82.Thm_PI_UnitaryGroupMassFormula_ScXuExists_vecV_incl
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_83.hex_cf.Thm_P2M_PI_UnitaryGroupMassFormula_ScXuExists_vecV_smul__5475ffa01793
import Theorems.hex_dc.hex_66.Thm_PI_FinKW_LocTo_ov_smul_vec
import Theorems.hex_f2.hex_c5.Thm_PI_UnitaryGroupMassFormula_AdIndexEq_psiV_sigR
import Theorems.hex_82.hex_94.Thm_PI_UnitaryGroupMassFormula_ScXuExists_vecV_mL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.ScXuExists
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix
open scoped TensorProduct
open Formalism.MainNotions.S PI.ScRefExists
namespace PI.UnitaryGroupMassFormula.ScXuExists
theorem _root_.solution {I : AutInst} {g r k : ℕ} {e f : Fin r → Fin I.n → I.E} (Rf : RefData I g r k e f)
    (v : HeightOneSpectrum (𝓞 I.F)) (x : Fin I.n → RV I v)
    (hx : x ∈ Formalism.L2.SG.Sub.latLoc v (I.L : Set (Fin I.n → I.E))) :
    ∃ w ∈ Formalism.L2.SG.Sub.latLoc v (I.L : Set (Fin I.n → I.E)),
      (1 - PI.FinKW.psiV I v Rf.ew - PI.UnitaryGroupMassFormula.AdIndexEq.sigV I v (PI.FinKW.psiV I v Rf.ew)) • x =
        (g : RV I v) • w := by
  set c := (1 - PI.FinKW.psiV I v Rf.ew - PI.UnitaryGroupMassFormula.AdIndexEq.sigV I v (PI.FinKW.psiV I v Rf.ew)) with hc
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨l, hl, rfl⟩ := hy
    have hy := Rf.ew_full _ (incl_mem_Lf I l hl)
    obtain ⟨w, hw, hw'⟩ := vecV_mL I v g _ hy
    refine ⟨w, hw, ?_⟩
    rw [← hw', vecV_smul', vecV_incl, map_sub, map_sub, map_one]
    have : PI.FinKW.psiV I v (sigA I Rf.ew) = PI.UnitaryGroupMassFormula.AdIndexEq.sigV I v (PI.FinKW.psiV I v Rf.ew) :=
      PI.UnitaryGroupMassFormula.AdIndexEq.psiV_sigR I v Rf.ew
    rw [this]
  | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨w1, hw1, h1⟩ := hx
    obtain ⟨w2, hw2, h2⟩ := hy
    exact ⟨w1 + w2, Submodule.add_mem _ hw1 hw2, by rw [smul_add, h1, h2, smul_add]⟩
  | smul o x _ hx =>
    obtain ⟨w, hw, h⟩ := hx
    refine ⟨o • w, Submodule.smul_mem _ o hw, ?_⟩
    rw [PI.FinKW.LocTo.ov_smul_vec, PI.FinKW.LocTo.ov_smul_vec, smul_comm, h, smul_comm]
end PI.UnitaryGroupMassFormula.ScXuExists
