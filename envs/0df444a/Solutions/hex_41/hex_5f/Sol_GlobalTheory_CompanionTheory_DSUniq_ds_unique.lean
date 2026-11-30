-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DSUniq.ds_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:19:10.972799+00:00
-- url     : https://prove2.me/submissions/642bf241-19d6-42df-a7fc-f33738a5f442

import Mathlib
import Definitions.hex_9e.hex_96.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_LowKMultOnePOf
import Definitions.hex_a3.hex_eb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Closure
import Definitions.hex_15.hex_3e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_SopNegComm
import Definitions.hex_01.hex_10.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_IsDerivedOnOfIsKMod
import Theorems.hex_ca.hex_ad.Thm_GlobalTheory_CompanionTheory_DSUniq_equiv_of_graph
import Theorems.hex_9d.hex_4a.Thm_GlobalTheory_CompanionTheory_DSUniq_exists_closed_stable
import Theorems.hex_89.hex_0e.Thm_GlobalTheory_CompanionTheory_DSUniq_isDerivedOn_of_isKMod
import Theorems.hex_9d.hex_19.Thm_GlobalTheory_CompanionTheory_DSUniq_inner_sD
import Theorems.hex_6f.hex_eb.Thm_GlobalTheory_CompanionTheory_DSUniq_toProd_prodMap
import Theorems.hex_af.hex_93.Thm_P2M_GlobalTheory_CompanionTheory_DSUniq_toProd_injective__e149abdd9e22
import Theorems.hex_ed.hex_62.Thm_GlobalTheory_CompanionTheory_DSUniq_isUnitary_sE
import Theorems.hex_cc.hex_e1.Thm_GlobalTheory_CompanionTheory_DSUniq_locFin_sE
import Theorems.hex_c7.hex_28.Thm_GlobalTheory_CompanionTheory_DSUniq_kHighest_sE_iff
import Theorems.hex_be.hex_5f.Thm_GlobalTheory_CompanionTheory_DSUniq_isMin_sE
import Theorems.hex_09.hex_36.Thm_GlobalTheory_CompanionTheory_DSUniq_kHighest_smul
import Theorems.hex_28.hex_ac.Thm_GlobalTheory_CompanionTheory_DSUniq_core
import Theorems.hex_f3.hex_90.Thm_CompanionTheory_D_DSIC_lift_apply
import Theorems.hex_57.hex_68.Thm_CompanionTheory_D_LK_cyc_stab
import Theorems.hex_31.hex_92.Thm_CompanionTheory_D_LK_mem_cyc
import Theorems.hex_59.hex_5e.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_USum_isDerivedOn_s__20eda4b900b8
import Theorems.hex_3a.hex_33.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_USum_isURepOn_s__7ce07fef4a6d
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CompanionTheory.D.DSIC.lift_apply



set_option autoImplicit false
open Matrix Finset WithLp
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DSUniq
open Formalism.REAL (GlRel IsUnitary KHighest IsWeight Cas)
open PI.UpqRep (lowK IsURepOn IsIrredOn UJset IsDS)
open CompanionTheory.D.DSIC (KUnit KStab)
open CompanionTheory.D.LK (Cyc LocFin IsMin IsKMod MultAlg KModExists OrthCyc mem_cyc cyc_stab ev)
open ReciprocityTheory.ChartRestriction.DS (genSub IsDerivedOn)
open ReciprocityTheory.ChartRestriction.DS.USum (sD sE sσ ofP toP lift)
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.DSUniq
theorem _root_.solution (hM : MultAlg) (hE : KModExists) (hO : OrthCyc) (n : ℕ) (ε : Fin n → Bool) (lam : Fin n → ℝ)
    (H H' : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (σ' : Matrix (Fin n) (Fin n) ℂ → (H' →L[ℂ] H'))
    (hlam : Formalism.QuantumDeterminants.IsHCParam lam) (hσ : IsDS ε lam σ) (hσ' : IsDS ε lam σ') :
    ∃ U : H ≃ₗᵢ[ℂ] H', ∀ g ∈ UJset ε, ∀ x, U (σ g x) = σ' g (U x) := by
  obtain ⟨hc, -, hU, hI, -, ⟨S, hS⟩, hmin⟩ := hσ
  obtain ⟨hc', -, hU', hI', -, ⟨S', hS'⟩, hmin'⟩ := hσ'
  obtain ⟨D, E, hK⟩ := hE n ε H σ hU hI
  obtain ⟨D', E', hK'⟩ := hE n ε H' σ' hU' hI'
  have hm : IsMin ε (sE E E') lam := isMin_sE
    (fun μ x hx0 hx => (hK.ty μ x hx0 hx).elim fun T hT => hmin μ T hT)
    (fun μ x hx0 hx => (hK'.ty μ x hx0 hx).elim fun T hT => hmin' μ T hT)
  obtain ⟨v, hv0, -, hv⟩ := hK.hw _ S hS
  obtain ⟨v', hv0', -, hv'⟩ := hK'.hw _ S' hS'
  have hD := ReciprocityTheory.ChartRestriction.DS.USum.isDerivedOn_sσ (isDerivedOn_of_isKMod hK) (isDerivedOn_of_isKMod hK')
  have hR : IsURepOn (UJset ε) (sσ σ σ') := ReciprocityTheory.ChartRestriction.DS.USum.isURepOn_sσ hU hU'
  have hgl : GlRel (sE E E') := hD.glRep
  have hun := isUnitary_sE hK.unit hK'.unit
  have hF := locFin_sE hK.locFin hK'.locFin
  set w : D := ((‖v'‖ : ℝ) : ℂ) • v with hw
  set w' : D' := ((‖v‖ : ℝ) : ℂ) • v' with hw'
  have hw0 : w ≠ 0 := smul_ne_zero (by simpa using hv0') hv0
  have hww : ‖w‖ = ‖w'‖ := by
    rw [hw, hw', norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, norm_norm, norm_norm, mul_comm]
  set y : sD D D' := ofP (w, w') with hy
  have hy0 : y ≠ 0 := fun h => hw0 (congrArg (fun z => (toP z).1) h)
  have hyK : KHighest ε (sE E E') (lowK ε lam) y := kHighest_sE_iff.2 ⟨kHighest_smul _ hv, kHighest_smul _ hv'⟩
  let J : Module.End ℂ (sD D D') := lift 1 (-1)
  have hJp : ∀ x, toP (J x) = ((toP x).1, -(toP x).2) := fun x => rfl
  have hJ : ∀ a b x, J (sE E E' a b x) = sE E E' a b (J x) := fun a b x => toProd_injective₂ (by
    rw [hJp, toProd_prodMap, toProd_prodMap, hJp, map_neg])
  have hJi : ∀ x, ⟪x, J x⟫_ℂ = ((‖(toP x).1‖ ^ 2 - ‖(toP x).2‖ ^ 2 : ℝ) : ℂ) := fun x => by
    rw [inner_sD, hJp, inner_neg_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  obtain ⟨⟨c, hcas⟩, hall⟩ := core hM hO hlam.1 hgl hun hF hm hy0 hyK J hJ (by
    rw [hJi]
    show ((‖w‖ ^ 2 - ‖w'‖ ^ 2 : ℝ) : ℂ) = 0
    rw [hww, sub_self, Complex.ofReal_zero])
  obtain ⟨Y, hYc, hYs, hyY, hYle⟩ := exists_closed_stable hR hD hun hF hy0 hcas
  refine equiv_of_graph hI hI' Y hYc hYs (fun z hz => ?_) hyY fun h => hy0 (Subtype.ext h)
  have hcl : IsClosed {z : WithLp 2 (H × H') | ‖(ofLp z).1‖ = ‖(ofLp z).2‖} := isClosed_eq (by fun_prop) (by fun_prop)
  refine (hcl.closure_subset_iff.2 ?_) (hYle hz)
  rintro _ ⟨x, hx, rfl⟩
  have h := hall x hx
  rw [hJi, Complex.ofReal_eq_zero, sub_eq_zero] at h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h
end GlobalTheory.CompanionTheory.DSUniq
