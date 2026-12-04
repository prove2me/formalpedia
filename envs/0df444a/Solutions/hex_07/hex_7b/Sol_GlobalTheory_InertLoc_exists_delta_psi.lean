-- Prove2me | solution 1 for GlobalTheory.InertLoc.exists_delta_psi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:57:08.180573+00:00
-- url     : https://prove2.me/submissions/ed4b26ed-16b6-41f0-8dc1-03c3eaeabe4b

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_cc.hex_31.Def_Formalism_SharpRestriction_Divisibility_KudlaSiegelWeil
import Definitions.hex_d2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertPlaceHeckeDoubleCosetsInverseRepsLabel
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_ba.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHomLatticeIffIntegralMatrixSplitChart
import Definitions.hex_f4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedConjugatePlaceUniformiser
import Definitions.hex_23.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFinWeil
import Definitions.hex_7b.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDeltaPsi
import Theorems.hex_5a.hex_ac.Thm_GlobalTheory_InertLoc_mem_intL
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Datum Formalism.IndefR.Mult
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.InertLoc
open Formalism.UG (intL IsUnramInv UJ GLint cT bc)
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {ϖ : L} {σ : L →+* L} {q : ℕ}
namespace GlobalTheory.InertLoc
theorem _root_.solution (h : IsUnramInv ϖ σ q) (h2 : Valued.v (2 : L) = 1) (θ : AddChar L ℂ) (hθ : ∀ z, θ (σ z) * θ z = 1)
    (hc : ∀ z, (∀ u ∈ intL L, θ (z * u) = 1) ↔ z ∈ intL L) :
    ∃ (δ : L) (ψ : AddChar L ℂ), (Valued.v δ = 1 ∧ σ δ = -δ) ∧ (∀ a ∈ intL L, σ a = a → ψ a = 1) ∧
      (∃ a ∈ intL L, σ a = a ∧ ψ (ϖ⁻¹ * a) ≠ 1) ∧ ∀ t, ψ ((δ * t + σ (δ * t)) / 2) = θ (2⁻¹ * t) := by
  obtain ⟨hσσ, hσv, hϖ, hϖv, ⟨x, -, hx⟩, -⟩ := h
  set δ := σ x - x with hδ
  have hσδ : σ δ = -δ := by rw [hδ, map_sub, hσσ, neg_sub]
  have h20 : (2 : L) ≠ 0 := fun e => by rw [e, map_zero] at h2; exact zero_ne_one h2
  have hδ0 : δ ≠ 0 := fun e => by rw [e, map_zero] at hx; exact zero_ne_one hx
  have key : ∀ t, θ (2⁻¹ * (t - σ t)) = θ t := fun t => by
    have e1 : t = 2⁻¹ * (t - σ t) + (σ (2⁻¹ * t) + 2⁻¹ * t) := by
      rw [map_mul, map_inv₀, map_ofNat]; field_simp; ring
    conv_rhs => rw [e1, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, hθ, mul_one]
  refine ⟨δ, θ.mulShift (2 * δ)⁻¹, ⟨hx, hσδ⟩, fun a ha _ => ?_, ?_, fun t => ?_⟩
  · rw [AddChar.mulShift_apply]
    exact (hc _).2 (mem_intL.2 (by rw [map_inv₀, map_mul, h2, hx, mul_one, inv_one])) a ha
  · have h1 : ϖ⁻¹ ∉ intL L := by
      rw [mem_intL, map_inv₀, hϖv]
      decide
    rw [← hc] at h1
    push Not at h1
    obtain ⟨u, hu, hu'⟩ := h1
    refine ⟨δ * (u - σ u), mul_mem (mem_intL.2 hx.le) (sub_mem hu (mem_intL.2 ((hσv u).trans_le hu))), ?_, ?_⟩
    · rw [map_mul, hσδ, map_sub, hσσ]; ring
    · rw [← key (ϖ⁻¹ * u), σ.map_mul, map_inv₀ σ, hϖ] at hu'
      rw [AddChar.mulShift_apply]
      convert hu' using 2
      field_simp
  · rw [AddChar.mulShift_apply, ← key (2⁻¹ * t), σ.map_mul, hσδ, σ.map_mul, map_inv₀ σ, map_ofNat]
    congr 1
    field_simp
    ring
end GlobalTheory.InertLoc
