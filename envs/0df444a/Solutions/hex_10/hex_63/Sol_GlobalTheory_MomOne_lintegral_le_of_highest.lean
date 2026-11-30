-- Prove2me | solution 1 for GlobalTheory.MomOne.lintegral_le_of_highest
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:21:10.572136+00:00
-- url     : https://prove2.me/submissions/318f9850-b4a1-4342-b08e-6f27d349f705

import Mathlib
import Definitions.hex_d6.hex_7b.Def_Formalism_PeriodIntegrals_IsLowUnitH
import Definitions.hex_43.hex_20.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LowerSmoothStability_ExistsFinStableOfMemSSup
import Definitions.hex_3d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CayleyExistsAndAny
import Definitions.hex_19.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralLeOfHighest
import Theorems.hex_35.hex_0e.Thm_GlobalTheory_MomOne_lintegral_sq_eq
import Theorems.hex_6a.hex_7b.Thm_GlobalTheory_MomOne_memLp_of_lt_top
import Theorems.hex_7d.hex_2a.Thm_GlobalTheory_MomOne_exists_linear_sq
import Theorems.hex_9e.hex_d5.Thm_GlobalTheory_MomOne_isWtOn_smul
import Theorems.hex_31.hex_a6.Thm_GlobalTheory_MomOne_norm_normalise
import Theorems.hex_dc.hex_25.Thm_GlobalTheory_MomOne_form_le_of_highest
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_56.hex_bc.Thm_PI_UnitaryGroupMassFormula_LowSmooth_exists_finStable_of_mem_sSup
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open Matrix MeasureTheory
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.MomOne
open PI.UpqRep
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {τ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace GlobalTheory.MomOne
theorem _root_.solution {X Ω : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [MeasurableSpace Ω]
    {m : Measure Ω} (hτ : IsURepOn (UJset ε) τ) (Λ : Fin n → ℝ) (D : Submodule ℂ H)
    (hD : ∀ S : Submodule ℂ H, FiniteDimensional ℂ S → IsKStableOn ε τ S → S ≤ D) (T : H → Ω → X)
    (hadd : ∀ v ∈ D, ∀ w ∈ D, T (v + w) =ᵐ[m] T v + T w) (hsm : ∀ (a : ℂ), ∀ v ∈ D, T (a • v) =ᵐ[m] a • T v)
    (hme : ∀ v ∈ D, AEStronglyMeasurable (T v) m)
    (hinv : ∀ g ∈ Kset ε, ∀ v ∈ D, ∫⁻ x, ENNReal.ofReal (‖T (τ g v) x‖ ^ 2) ∂m =
      ∫⁻ x, ENNReal.ofReal (‖T v x‖ ^ 2) ∂m) (C : ℝ) (hC : 0 ≤ C)
    (hw : ∀ S : Submodule ℂ H, FiniteDimensional ℂ S → IsKStableOn ε τ S →
      (∀ (μ : Fin n → ℝ) (v : H), v ∈ S → v ≠ 0 → IsWtOn (Kset ε) τ μ v → CDom ε μ Λ) →
      ∀ v ∈ S, ‖v‖ = 1 → IsWtOn (Kset ε) τ Λ v → ∫⁻ x, ENNReal.ofReal (‖T v x‖ ^ 2) ∂m ≤ ENNReal.ofReal C)
    (w : H) (hwL : w ∈ sSup {S | IsKTypeOf ε τ Λ S}) (hw1 : ‖w‖ = 1) :
    ∫⁻ x, ENNReal.ofReal (‖T w x‖ ^ 2) ∂m ≤ ENNReal.ofReal C := by
  let W : Submodule ℂ H :=
    { carrier := {x | x ∈ D ∧ MemLp (T x) 2 m}
      zero_mem' := ⟨D.zero_mem, by
        have := hsm 0 0 D.zero_mem
        rw [zero_smul, zero_smul] at this
        exact (memLp_congr_ae this).2 MemLp.zero⟩
      add_mem' := by
        rintro x y ⟨hx, ex⟩ ⟨hy, ey⟩
        exact ⟨D.add_mem hx hy, (memLp_congr_ae (hadd x hx y hy)).2 (ex.add ey)⟩
      smul_mem' := by
        rintro a x ⟨hx, ex⟩
        exact ⟨D.smul_mem a hx, (memLp_congr_ae (hsm a x hx)).2 (ex.const_smul a)⟩ }
  have hLW : sSup {S | IsKTypeOf ε τ Λ S} ≤ W := by
    refine sSup_le fun S hS => ?_
    obtain ⟨hfd, hSs, hirr, ⟨v, hvS, hv0, hvw⟩, hcd⟩ := hS
    have hSD := hD S hfd hSs
    have hst : IsKStableOn ε τ (S ⊓ W) := by
      rintro g hg x ⟨hx, hxD, hxL⟩
      have hgx := hSs g hg x hx
      refine ⟨hgx, hSD hgx, memLp_of_lt_top (hme _ (hSD hgx)) ?_⟩
      rw [hinv g hg x hxD, lintegral_sq_eq]
      exact ENNReal.pow_ne_top hxL.2.ne
    rcases hirr _ inf_le_left hst with e | e
    · exfalso
      have hu := S.smul_mem ((‖v‖⁻¹ : ℝ) : ℂ) hvS
      have : ((‖v‖⁻¹ : ℝ) : ℂ) • v ∈ S ⊓ W := ⟨hu, hSD hu, memLp_of_lt_top (hme _ (hSD hu))
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
          (hw S hfd hSs hcd _ hu (norm_normalise hv0) (isWtOn_smul hvw _)))⟩
      rw [e, Submodule.mem_bot] at this
      have h1 := norm_normalise hv0
      rw [this] at h1
      simp at h1
    · rw [← e]; exact inf_le_right
  obtain ⟨V₀, ⟨hfd, hst⟩, hwV⟩ := PI.UnitaryGroupMassFormula.LowSmooth.exists_finStable_of_mem_sSup (Kset ε) τ
    (F := {S | IsKTypeOf ε τ Λ S}) (fun S hS => ⟨hS.1, hS.2.1⟩) hwL
  set V : Submodule ℂ H := V₀ ⊓ sSup {S | IsKTypeOf ε τ Λ S} with hVdef
  haveI : FiniteDimensional ℂ V := Submodule.finiteDimensional_of_le (inf_le_left : V ≤ V₀)
  have hVs : IsKStableOn ε τ V := by
    rintro g hg x ⟨hx, hxL⟩
    refine ⟨hst g hg x hx, ?_⟩
    have : sSup {S | IsKTypeOf ε τ Λ S} ≤
        (sSup {S | IsKTypeOf ε τ Λ S} : Submodule ℂ H).comap ((τ g : H →L[ℂ] H) : H →ₗ[ℂ] H) :=
      sSup_le fun S hS y hy => (le_sSup hS : S ≤ sSup {S | IsKTypeOf ε τ Λ S}) (hS.2.1 g hg y hy)
    exact this hxL
  have hVW : V ≤ W := inf_le_right.trans hLW
  obtain ⟨F, hF⟩ := exists_linear_sq (μ := m) (fun v : V => T v)
    (fun v w => hadd _ (hVW v.2).1 _ (hVW w.2).1) (fun a v => hsm a _ (hVW v.2).1) (fun v => (hVW v.2).2)
  set N : H → ℝ := fun v => (∫⁻ x, ENNReal.ofReal (‖T v x‖ ^ 2) ∂m).toReal with hN
  have hNF : ∀ (v : H) (hv : v ∈ V), N v = ‖F ⟨v, hv⟩‖ ^ 2 := fun v hv => by
    have := hF ⟨v, hv⟩
    simp only [hN]
    rw [this, ENNReal.toReal_ofReal (by positivity)]
  have key := form_le_of_highest hτ Λ V hVs inf_le_right N ?_ ?_ ?_ ?_ C ?_ w ⟨hwV, hwL⟩ hw1
  · have hwV' : w ∈ V := ⟨hwV, hwL⟩
    rw [hNF w hwV'] at key
    exact (hF ⟨w, hwV'⟩).trans_le (ENNReal.ofReal_le_ofReal key)
  · intro x hx y hy
    rw [hNF x hx, hNF y hy, hNF _ (V.add_mem hx hy), hNF _ (V.sub_mem hx hy)]
    have h3 := parallelogram_law_with_norm ℂ (F ⟨x, hx⟩) (F ⟨y, hy⟩)
    rw [← map_add, ← map_sub] at h3
    simp only [sq] at h3 ⊢
    exact h3.trans (by ring)
  · intro a x hx
    rw [hNF x hx, hNF _ (V.smul_mem a hx), ← mul_pow, ← norm_smul, ← map_smul]
    rfl
  · have : (fun v : V => N v) = fun v => ‖F v‖ ^ 2 := funext fun v => hNF v v.2
    rw [this]
    exact (F.continuous_of_finiteDimensional.norm).pow 2
  · intro g hg x hx
    simp only [hN]
    rw [hinv g hg x (hVW hx).1]
  · intro S hSV hSs hcd v hv h1 hwt
    exact ENNReal.toReal_le_of_le_ofReal hC (hw S (Submodule.finiteDimensional_of_le hSV) hSs hcd v hv h1 hwt)
end GlobalTheory.MomOne
