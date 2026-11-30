-- Prove2me | solution 1 for CompanionTheory.D.DSIC.capelli_spread
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T07:31:13.151256+00:00
-- url     : https://prove2.me/submissions/893b3e4b-5555-40f2-b82e-2a102ddbdda0

import Definitions.hex_4b.hex_9a.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_DiscreteSeriesCharacters_CapelliDeterminantBlockProduct
import Definitions.hex_e3.hex_1b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QnCovDet
import Definitions.hex_d5.hex_8b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QnCovLin
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_6b.hex_c8.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_DiscreteSeriesCharacters_Spread
import Theorems.hex_f0.hex_45.Thm_CompanionTheory_D_DSIC_qdet_adj
import Theorems.hex_00.hex_74.Thm_CompanionTheory_D_DSIC_qminor_intertwine
import Theorems.hex_f3.hex_90.Thm_CompanionTheory_D_DSIC_lift_apply
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_8e.hex_bd.Thm_Formalism_REAL_coeMatrix_left_inv
import Theorems.hex_d5.hex_3a.Thm_covariant_det_of_lin
import Theorems.hex_eb.hex_63.Thm_covariant_linear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CompanionTheory.D.DSIC.lift_apply



set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.DSIC
open Formalism.REAL Formalism.FourierDecayAlt.Q
namespace CompanionTheory.D.DSIC
theorem _root_.solution : Spread := by
  intro n ε lam H _ _ σ S E hU hI hS v₀ h0 hv₀ v Y
  let c : ℂ → ℂ := fun Y => Formalism.QuantumDeterminants.capP (fun s => (lam s : ℂ)) Y
  let K : Submodule ℂ S :=
    { carrier := {x | ∀ Y : ℂ, qdet E (Y + ((n : ℂ) - 1) / 2) x = c Y • x}
      add_mem' := fun ha hb Y => by rw [map_add, ha Y, hb Y, smul_add]
      zero_mem' := fun Y => by simp
      smul_mem' := fun s x hx Y => by rw [map_smul, hx Y, smul_comm] }
  have hK : ∀ g ∈ PI.UpqRep.UJset ε, ∀ x ∈ K.map S.subtype, σ g x ∈ K.map S.subtype := by
    rintro g hg _ ⟨x, hx, rfl⟩
    let τ : Module.End ℂ S := (σ g : H →ₗ[ℂ] H).restrict (hS.stab g hg)
    have h1 : g⁻¹ * g = 1 := by
      have := PI.UpqRep.coeMatrix_left_inv ε g hg
      rw [Matrix.inv_eq_left_inv this, this]
    have hτ : ∀ a b, τ * E a b = Econj E g g⁻¹ a b * τ := by
      intro a b
      ext y
      have := hS.conj g hg a b y (τ y) rfl
      simp only [Econj, Module.End.mul_apply, LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum,
        Submodule.coe_smul]
      exact this
    refine ⟨τ x, fun Y => ?_, rfl⟩
    have := qminor_intertwine τ E _ hτ id id (Y + ((n : ℂ) - 1) / 2)
    have h2 := covariant_det_of_lin covariant_linear _ n E g g⁻¹ hS.gl h1 (mul_eq_one_comm.1 h1) (Y + ((n : ℂ) - 1) / 2)
    unfold qdet at h2
    rw [h2] at this
    have h3 := congrArg (fun T : Module.End ℂ S => T x) this
    simp only [Module.End.mul_apply] at h3
    rw [qdet, ← h3]
    have h4 := hx Y
    rw [qdet] at h4
    rw [h4, map_smul]
  have hcl : (K.map S.subtype).topologicalClosure = ⊤ := by
    refine (hI _ (K.map S.subtype).isClosed_topologicalClosure fun g hg x hx => ?_).resolve_left fun hb => h0 ?_
    · exact map_mem_closure (σ g).continuous hx (hK g hg)
    · have : (v₀ : H) ∈ (K.map S.subtype).topologicalClosure :=
        Submodule.le_topologicalClosure _ ⟨v₀, hv₀, rfl⟩
      rw [hb] at this
      exact Subtype.ext this
  set d : S := qdet E (Y + ((n : ℂ) - 1) / 2) v - c Y • v with hd
  have horth : (d : H) ∈ (K.map S.subtype)ᗮ := by
    rintro _ ⟨x, hx, rfl⟩
    show ⟪x, d⟫_ℂ = 0
    have h1 := qdet_adj hS.gl hS.unit (star Y + ((n : ℂ) - 1) / 2) x v
    have h2 : star (star Y + ((n : ℂ) - 1) / 2) = Y + ((n : ℂ) - 1) / 2 := by simp
    have h3 : starRingEnd ℂ (c (star Y)) = c Y := by simp [c, Formalism.QuantumDeterminants.capP]
    rw [h2, hx (star Y), inner_smul_left, h3] at h1
    rw [hd, inner_sub_right, inner_smul_right, h1, sub_self]
  rw [← Submodule.orthogonal_closure, hcl, Submodule.top_orthogonal_eq_bot] at horth
  exact sub_eq_zero.1 (Subtype.ext horth)
end CompanionTheory.D.DSIC
