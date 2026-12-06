-- Prove2me | solution 1 for GlobalTheory.TypeAsm.CovTrans.isFund_trI
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:29:50.951766+00:00
-- url     : https://prove2.me/submissions/65f0216e-463e-44b1-8400-96f343a5be85

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_0c.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StrictFundamentalSetUnipotentOnBesselModels
import Theorems.hex_9a.hex_74.Thm_Formalism_L2_SG_Pf_NOsub_coe
import Theorems.hex_ac.hex_d5.Thm_GlobalTheory_TypeAsm_CovTrans_inUJ_conj
import Theorems.hex_f5.hex_62.Thm_GlobalTheory_TypeAsm_CovTrans_measEmb_trI
import Theorems.hex_f0.hex_66.Thm_GlobalTheory_TypeAsm_CovTrans_trI_back
import Theorems.hex_27.hex_f5.Thm_GlobalTheory_TypeAsm_CovTrans_trI_inj
import Theorems.hex_00.hex_de.Thm_GlobalTheory_TypeAsm_CovTrans_trI_mul
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise NNReal
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TypeAsm GlobalTheory.TypeAsm.CovTrans
open Formalism.L2.SG.LocWSOf
theorem solution : ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u : D.what₂.Word) (C : Choice X 1),
    GlobalTheory.DegVol.IsFund (trI C '' Formalism.L2.SG.PoincareInHH.PoincareSetting.NOinf X u)
      (GlobalTheory.DegVol.RP D.R.k D.R.rS (fun _ => 1)) (trI C '' Y.FN u) := by
  intro D X Y u C
  have hsub : ∀ a b, a ∈ Formalism.L2.SG.PoincareInHH.PoincareSetting.NOinf X u → b ∈ Formalism.L2.SG.PoincareInHH.PoincareSetting.NOinf X u →
      a * b⁻¹ ∈ Formalism.L2.SG.PoincareInHH.PoincareSetting.NOinf X u := by
    intro a b ha hb
    rw [← Formalism.L2.SG.Pf.NOsub_coe X u Y.hK] at ha hb ⊢
    exact Subgroup.mul_mem _ ha (Subgroup.inv_mem _ hb)
  obtain ⟨hFm, hcov, hstr⟩ := Y.FN_fund u
  refine ⟨(measEmb_trI C).measurableSet_image.2 hFm, fun x hx => ?_⟩
  have hxS : x ∈ Sg C := fun τ =>
    inUJ_conj _ _ _ (C.isT τ).2.1 (C.isT τ).2.2.1 _ (hx τ).1.1
  have hy : trI C (back C x) = x := trI_back C hxS
  obtain ⟨s, hs, hsF⟩ := hcov (back C x)
  refine ⟨trI C s, ⟨⟨s, hs, rfl⟩, ?_⟩, ?_⟩
  · rw [← hy, ← trI_mul]
    exact ⟨_, hsF, rfl⟩
  · rintro m ⟨⟨s', hs', rfl⟩, ⟨f, hf, hfe⟩⟩
    rw [← hy, ← trI_mul] at hfe
    have e : f = s' * back C x := trI_inj C hfe
    rw [e] at hf
    have h1 := hstr _ hsF (s' * s⁻¹) (hsub _ _ hs' hs) (by rwa [mul_assoc, inv_mul_cancel_left])
    rw [mul_inv_eq_one.1 h1]
