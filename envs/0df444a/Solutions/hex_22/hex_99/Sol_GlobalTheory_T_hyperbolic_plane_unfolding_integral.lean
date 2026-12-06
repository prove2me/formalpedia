-- Prove2me | solution 1 for GlobalTheory.T.hyperbolic_plane_unfolding_integral
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:40:32.483643+00:00
-- url     : https://prove2.me/submissions/e8ca4213-0cc3-4837-a921-ba3aadd2b164

import Mathlib
import Definitions.hex_ec.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HyperbolicPlaneUnfoldingIntegral
import Definitions.hex_01.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCovolOne
import Definitions.hex_f9.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HyperbolicPlaneUnfoldingIntegralStatement
import Definitions.hex_8e.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActWOneApply
import Theorems.hex_10.hex_95.Thm_GlobalTheory_AdeleCocompact_exists_compact_adele
import Theorems.hex_1e.hex_a5.Thm_GlobalTheory_AdeleCocompactExt_exists_compact_adele_ext
import Theorems.hex_4d.hex_24.Thm_GlobalTheory_CompanionTheory_AdeleTop_adele_top
import Theorems.hex_de.hex_7f.Thm_GlobalTheory_CompanionTheory_SW_HaarCoord_conj_facts
import Theorems.hex_bc.hex_e3.Thm_GlobalTheory_CompanionTheory_SW_HaarCoord_sigR_sigR
import Theorems.hex_aa.hex_94.Thm_GlobalTheory_CompanionTheory_SW_HaarCoord_sigR_tmul
import Theorems.hex_91.hex_4c.Thm_GlobalTheory_CompanionTheory_SW_ThetaStage_exists_ratH
import Theorems.hex_d1.hex_31.Thm_GlobalTheory_CompanionTheory_SW_ThetaStage_gact_gact_inv
import Theorems.hex_b9.hex_c6.Thm_GlobalTheory_CompanionTheory_SW_ThetaStage_gact_inv_gact
import Theorems.hex_c0.hex_8e.Thm_GlobalTheory_CompanionTheory_SW_ThetaStage_mem_HFinIn_iff
import Theorems.hex_8c.hex_6b.Thm_GlobalTheory_CompanionTheory_SW_ThetaStage_ratH_inv
import Theorems.hex_14.hex_52.Thm_GlobalTheory_CompanionTheory_SW_ThetaStage_ratH_mem
import Theorems.hex_70.hex_60.Thm_GlobalTheory_CompanionTheory_SW_ThetaStage_ratTup_adele_injective
import Theorems.hex_86.hex_2a.Thm_GlobalTheory_CompanionTheory_SW_TopK_topTens_props
import Theorems.hex_d8.hex_0e.Thm_GlobalTheory_CompanionTheory_SW_finVol_unitaryGroup
import Theorems.hex_45.hex_30.Thm_GlobalTheory_CompanionTheory_SW_rational_countable_discrete
import Theorems.hex_13.hex_af.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_actW_iotaR
import Theorems.hex_d0.hex_00.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_actW_ker
import Theorems.hex_a8.hex_de.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_continuous_hv
import Theorems.hex_cd.hex_ec.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_continuous_iotaR
import Theorems.hex_3b.hex_b4.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_continuous_matStab
import Theorems.hex_0c.hex_62.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_continuous_nM
import Theorems.hex_75.hex_78.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_continuous_piR
import Theorems.hex_c3.hex_5e.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_continuous_stab_iff
import Theorems.hex_59.hex_8f.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_eq_tmul_of_skew
import Theorems.hex_10.hex_b7.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_exists_ker_top
import Theorems.hex_68.hex_a2.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_exists_left_inv
import Theorems.hex_4f.hex_67.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_exists_nP
import Theorems.hex_83.hex_4a.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_halfR_add
import Theorems.hex_ca.hex_07.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_iotaR_rat
import Theorems.hex_2c.hex_28.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_lift_hz
import Theorems.hex_36.hex_46.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_nM_form
import Theorems.hex_31.hex_25.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_nP_mem_ker
import Theorems.hex_ca.hex_98.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_nP_mem_ratP
import Theorems.hex_49.hex_5c.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_piR_iotaR
import Theorems.hex_6f.hex_26.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_piR_rat
import Theorems.hex_64.hex_ca.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_s_hv
import Theorems.hex_39.hex_91.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_sigR_halfR
import Theorems.hex_98.hex_5f.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_stabilizer_ext
import Theorems.hex_1c.hex_22.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_toMatrix_unipotent
import Theorems.hex_29.hex_27.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_topRow_ker_mul
import Theorems.hex_9b.hex_5d.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_topRow_rat
import Theorems.hex_2a.hex_00.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_z_half
import Theorems.hex_3f.hex_a6.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_continuous_consA
import Theorems.hex_55.hex_5f.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_ratTup_consA
import Theorems.hex_2e.hex_06.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_ratTup_e0
import Theorems.hex_95.hex_c2.Thm_GlobalTheory_T_adelic_unitary_group_locally_compact
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_T_frames_sum_by_first_vector
import Theorems.hex_e3.hex_bf.Thm_GlobalTheory_T_frames_sum_invariant_under_stabiliser
import Theorems.hex_75.hex_f7.Thm_GlobalTheory_T_fundamental_domain_fibration_volume
import Theorems.hex_d0.hex_2e.Thm_GlobalTheory_T_global_unitary_moves_isotropic_frame
import Theorems.hex_bf.hex_ce.Thm_GlobalTheory_T_hyperbolic_frames_unitary_stable
import Theorems.hex_ab.hex_41.Thm_GlobalTheory_T_isotropic_frames_sum_by_orbit
import Theorems.hex_aa.hex_56.Thm_GlobalTheory_T_quotient_measure_tower
import Theorems.hex_22.hex_4c.Thm_GlobalTheory_T_siegel_mean_value_nonnegative
import Theorems.hex_65.hex_cb.Thm_GlobalTheory_T_split_extension_fundamental_domain
import Theorems.hex_db.hex_91.Thm_GlobalTheory_T_tensor_locally_compact_ring
import Theorems.hex_9d.hex_aa.Thm_P2M_GlobalTheory_CompanionTheory_SW_ThetaStage_actW_ratH__f72d2ab1d416
import Theorems.hex_c8.hex_be.Thm_P2M_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_toMatrix_mul__a833241942ac
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
namespace GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf
open GlobalTheory.CompanionTheory.SW.ThetaStage
section Unip
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
  (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
end Unip
end GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct
end
end
section
noncomputable section
namespace GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf
open GlobalTheory.CompanionTheory.SW.ThetaStage
section Unip
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
  (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
end Unip
end GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct
end
end
section
noncomputable section
namespace GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf
open GlobalTheory.CompanionTheory.SW.ThetaStage
section Gen
variable {A : Type} [CommRing A] {M : ℕ}
end Gen
end GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct
end
end
section
noncomputable section
namespace GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf
open GlobalTheory.CompanionTheory.SW.ThetaStage
section Gen
variable {A : Type} [CommRing A] {M : ℕ}
end Gen
end GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct
end
end
section
noncomputable section
namespace GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf
open GlobalTheory.CompanionTheory.SW.ThetaStage
section Gen
variable {A : Type} [CommRing A] {M : ℕ}
variable {s : A →+* A} {J : Matrix (Fin M) (Fin M) A}
end Gen
end GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct
end
end
section
noncomputable section
namespace GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf
open GlobalTheory.CompanionTheory.SW.ThetaStage
section Gen
variable {A : Type} [CommRing A] {M : ℕ}
end Gen
end GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct
end
end
section
noncomputable section
namespace GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf
open GlobalTheory.CompanionTheory.SW.ThetaStage
section Gen
variable {A : Type} [CommRing A] {M : ℕ}
variable {s : A →+* A} {J : Matrix (Fin M) (Fin M) A}
end Gen
end GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct
end
end
section
noncomputable section
namespace GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf
open GlobalTheory.CompanionTheory.SW.ThetaStage
section Cont
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
  [TopologicalSpace R] (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
variable {R σ J}
theorem exists_move_alt [CharZero E] (hσ : ∀ x, σ (σ x) = x) (hJ : ∀ i j, σ (J j i) = J i j)
    (h2 : Module.finrank F E = 2) {δ : E} (hδ : δ ≠ 0) (hσδ : σ δ = -δ)
    {C₀ : Set R} (hC₀c : ∀ a, ∃ x : F, a - algebraMap F R x ∈ C₀)
    (w : Fin M → R ⊗[F] E) (z : R ⊗[F] E) (hz : z + sigR R σ z + hv (sigR R σ) (JR R J) w w = 0) :
    ∃ γ ∈ ratP R σ J, γ ∈ (piR R σ J).ker ∧ ∃ c ∈ C₀, ∀ hz₁,
      γ * nP hσ hJ w z hz =
        nP hσ hJ w (c ⊗ₜ[F] δ - halfR F E R * hv (sigR R σ) (JR R J) w w) hz₁ := by
  have hsR := HaarCoord.sigR_sigR R hσ
  have hJR := JR_herm R σ J hJ
  have hH := halfR_add (F := F) (E := E) R
  have hHs := sigR_halfR (F := F) (E := E) R σ
  have hskt : sigR R σ (z + halfR F E R * hv (sigR R σ) (JR R J) w w) =
      -(z + halfR F E R * hv (sigR R σ) (JR R J) w w) := by
    rw [map_add, map_mul, hHs, s_hv hsR hJR]
    linear_combination hz + (hv (sigR R σ) (JR R J) w w) * hH
  obtain ⟨b, hb⟩ := eq_tmul_of_skew R h2 hδ hσδ hskt
  obtain ⟨x, hx⟩ := hC₀c b
  have hz₂ : -(x • δ) + σ (-(x • δ)) + hv (σ : E →+* E) J 0 0 = 0 := by
    have : hv (σ : E →+* E) J 0 0 = 0 := by simp [hv, rowv]
    rw [this, map_neg, Algebra.smul_def, map_mul, AlgHom.commutes, hσδ]
    ring
  have hz₂' := lift_hz (R := R) hz₂
  refine ⟨_, nP_mem_ratP hσ hJ _ _ hz₂ hz₂', nP_mem_ker hσ hJ _ _ hz₂', _, hx, fun hz₁ => ?_⟩
  apply stabilizer_ext
  rw [toMatrix_mul₂, toMatrix_unipotent, toMatrix_unipotent, toMatrix_unipotent, nM_mul]
  have h0 : (fun i => inclR (F := F) R ((0 : Fin M → E) i)) = 0 := by
    funext i
    simp
  have hv0 : hv (sigR R σ) (JR R J) (0 : Fin M → R ⊗[F] E) w = 0 := by simp [hv, rowv]
  have hx' : inclR R (x • δ) = (algebraMap F R x) ⊗ₜ[F] δ := by
    change (1 : R) ⊗ₜ[F] (x • δ) = _
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.algebraMap_eq_smul_one]
  rw [h0, hv0, zero_add, map_neg, hx', TensorProduct.sub_tmul, ← hb]
  congr 1
  ring
end Cont
end GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct
end
end
section
noncomputable section
namespace GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf
open GlobalTheory.CompanionTheory.SW.ThetaStage
section Cont
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
  [TopologicalSpace R] (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
variable {R σ J}
theorem exists_move_w [CharZero E] (hσ : ∀ x, σ (σ x) = x) (hJ : ∀ i j, σ (J j i) = J i j)
    {C : Set (R ⊗[F] E)} (hCc : ∀ a, ∃ α : E, a - inclR R α ∈ C)
    (w : Fin M → R ⊗[F] E) (z : R ⊗[F] E) (hz : z + sigR R σ z + hv (sigR R σ) (JR R J) w w = 0) :
    ∃ γ ∈ ratP R σ J, γ ∈ (piR R σ J).ker ∧ ∃ (w₁ : Fin M → R ⊗[F] E) (z₁ : R ⊗[F] E)
      (hz₁ : z₁ + sigR R σ z₁ + hv (sigR R σ) (JR R J) w₁ w₁ = 0),
      γ * nP hσ hJ w z hz = nP hσ hJ w₁ z₁ hz₁ ∧ ∀ i, w₁ i ∈ C := by
  choose α hα using fun i => hCc (w i)
  have hE2 : (2⁻¹ : E) + 2⁻¹ = 1 := by norm_num
  have hEs : (σ : E →+* E) (2⁻¹ : E) = 2⁻¹ := by
    rw [map_inv₀, map_ofNat]
  have hz₀ := z_half (s := (σ : E →+* E)) (J := J) hσ hJ hE2 hEs (t := 0) (by simp) (-α)
  have hz₀' := lift_hz (R := R) hz₀
  have hk₀ := nP_mem_ker (R := R) hσ hJ _ _ hz₀'
  have hm₁ := mul_mem hk₀ (nP_mem_ker hσ hJ w z hz)
  obtain ⟨hz₁, e₁⟩ := nM_form hσ hJ hm₁ (by rw [toMatrix_mul₂, toMatrix_unipotent, toMatrix_unipotent, nM_mul])
  refine ⟨_, nP_mem_ratP hσ hJ _ _ hz₀ hz₀', hk₀, _, _, hz₁, e₁, fun i => ?_⟩
  have h : ((fun i => inclR (F := F) R ((-α) i)) + w) i = w i - inclR R (α i) := by
    change inclR R ((-α) i) + w i = _
    rw [Pi.neg_apply, map_neg]
    ring
  rw [h]
  exact hα i
end Cont
end GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct
end
end
section
noncomputable section
namespace GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf
open GlobalTheory.CompanionTheory.SW.ThetaStage
section Cont
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
  [TopologicalSpace R] (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
variable {R σ J}
theorem exists_cover [CharZero E] [IsTopologicalRing (R ⊗[F] E)] [ContinuousSMul R (R ⊗[F] E)]
    (hσ : ∀ x, σ (σ x) = x) (hJ : ∀ i j, σ (J j i) = J i j) (h2 : Module.finrank F E = 2)
    {δ : E} (hδ : δ ≠ 0) (hσδ : σ δ = -δ) (hsc : Continuous (sigR R σ))
    {C : Set (R ⊗[F] E)} (hC : IsCompact C) (hCc : ∀ a, ∃ α : E, a - inclR R α ∈ C)
    {C₀ : Set R} (hC₀ : IsCompact C₀) (hC₀c : ∀ a, ∃ x : F, a - algebraMap F R x ∈ C₀) :
    ∃ K : Set (stabilizer₂ R σ J), IsCompact K ∧ ∀ m ∈ (piR R σ J).ker,
      ∃ γ ∈ ratP R σ J, piR R σ J γ = 1 ∧ γ * m ∈ K := by
  have hsR := HaarCoord.sigR_sigR R hσ
  have hJR := JR_herm R σ J hJ
  have hH := halfR_add (F := F) (E := E) R
  have hHs := sigR_halfR (F := F) (E := E) R σ
  have hskew : ∀ c : R, sigR R σ (c ⊗ₜ[F] δ) = -(c ⊗ₜ[F] δ) := fun c => by
    rw [HaarCoord.sigR_tmul, hσδ, TensorProduct.tmul_neg]
  let f : (Fin M → R ⊗[F] E) × R → stabilizer₂ R σ J := fun q =>
    nP hσ hJ q.1 (q.2 ⊗ₜ[F] δ - halfR F E R * hv (sigR R σ) (JR R J) q.1 q.1)
      (z_half hsR hJR hH hHs (hskew q.2) q.1)
  have hfst : Continuous fun q : (Fin M → R ⊗[F] E) × R => q.1 := continuous_fst
  have hcz : Continuous fun q : (Fin M → R ⊗[F] E) × R =>
      q.2 ⊗ₜ[F] δ - halfR F E R * hv (sigR R σ) (JR R J) q.1 q.1 := by
    have h1 : Continuous fun q : (Fin M → R ⊗[F] E) × R => q.2 ⊗ₜ[F] δ := by
      have e : (fun q : (Fin M → R ⊗[F] E) × R => q.2 ⊗ₜ[F] δ) =
          fun q => q.2 • ((1 : R) ⊗ₜ[F] δ) := by
        funext q
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [e]
      exact (continuous_snd : Continuous fun q : (Fin M → R ⊗[F] E) × R => q.2).smul
        (continuous_const (y := (1 : R) ⊗ₜ[F] δ))
    have h3 : Continuous fun q : (Fin M → R ⊗[F] E) × R => hv (sigR R σ) (JR R J) q.1 q.1 :=
      continuous_hv hsc _ hfst hfst
    exact h1.sub (continuous_const.mul h3)
  have hf : Continuous f := by
    rw [continuous_stab_iff]
    exact ⟨continuous_nM hsc _ hfst hcz, continuous_nM hsc _ hfst.neg (hsc.comp hcz)⟩
  refine ⟨f '' ((Set.univ.pi fun _ => C) ×ˢ C₀),
    ((isCompact_univ_pi fun _ => hC).prod hC₀).image hf, fun m hm => ?_⟩
  obtain ⟨w, z, hz, rfl⟩ := exists_nP hσ hJ hm
  obtain ⟨γ₀, hr₀, hk₀, w₁, z₁, hz₁, e₁, hw₁⟩ := exists_move_w hσ hJ hCc w z hz
  obtain ⟨γ₁, hr₁, hk₁, c, hc, e₂⟩ := exists_move_alt hσ hJ h2 hδ hσδ hC₀c w₁ z₁ hz₁
  refine ⟨γ₁ * γ₀, mul_mem hr₁ hr₀, by
    rw [map_mul, MonoidHom.mem_ker.1 hk₀, MonoidHom.mem_ker.1 hk₁, mul_one], ?_⟩
  refine ⟨(w₁, c), ⟨fun i _ => hw₁ i, hc⟩, ?_⟩
  rw [mul_assoc, e₁, e₂]
end Cont
end GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct
end
end
section
noncomputable section
namespace GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf
open GlobalTheory.CompanionTheory.SW.ThetaStage
theorem stab_structure : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → ∃ (ι : HA (AF F) σ J →* stabilizer₂ (AF F) σ J) (π : stabilizer₂ (AF F) σ J →* HA (AF F) σ J), Continuous ι ∧ Continuous π ∧ (∀ u, π (ι u) = u) ∧ (∀ u ∈ HFinIn (AF F) σ J, ι u ∈ ratP (AF F) σ J) ∧ (∀ p ∈ ratP (AF F) σ J, π p ∈ HFinIn (AF F) σ J) ∧ (∃ K : Set (stabilizer₂ (AF F) σ J), IsCompact K ∧ ∀ m ∈ π.ker, ∃ γ ∈ ratP (AF F) σ J, π γ = 1 ∧ γ * m ∈ K) ∧ (∀ (k : ℕ) (u : HA (AF F) σ J) (a : Fin 1 → Fin k → AF F ⊗[F] E) (Y : Fin k → Fin M → AF F ⊗[F] E), actW (AF F) σ (hypOne J) (ι u : HA (AF F) σ (hypOne J)) (consA a Y) = consA a (actW (AF F) σ J u Y)) ∧ ∀ (k : ℕ) (Y : Fin k → Fin M → E), LinearIndependent E Y → ∃ l : π.ker → Fin 1 → Fin k → AF F ⊗[F] E, Continuous l ∧ (∀ x y, l (x * y) = l x + l y) ∧ Function.Surjective l ∧ (∀ m : π.ker, (m : stabilizer₂ (AF F) σ J) ∈ ratP (AF F) σ J → l m ∈ ratA (F := F) (E := E) k) ∧ ∀ (m : π.ker) (a : Fin 1 → Fin k → AF F ⊗[F] E), actW (AF F) σ (hypOne J) ((m : stabilizer₂ (AF F) σ J) : HA (AF F) σ (hypOne J)) (consA a (ratTup (AF F) Y)) = consA (a + l m) (ratTup (AF F) Y) := by
  intro F E _ _ _ _ _ σ hσ M J hJ
  obtain ⟨⟨i1, i2, i3⟩, -⟩ := GlobalTheory.CompanionTheory.AdeleTop.adele_top F
  haveI := i1
  haveI := i2
  haveI := i3
  obtain ⟨t1, -, -, -, t5, -⟩ := GlobalTheory.T.tensor_locally_compact_ring F E σ hσ (AF F)
  haveI := t1
  haveI : IsModuleTopology (AF F) (AF F ⊗[F] E) := ⟨rfl⟩
  haveI : ContinuousSMul (AF F) (AF F ⊗[F] E) := IsModuleTopology.toContinuousSMul (AF F) _
  obtain ⟨hinv, δ, hδ, hσδ⟩ := HaarCoord.conj_facts hσ
  have hinj : Function.Injective (inclR (F := F) (E := E) (AF F)) :=
    Algebra.TensorProduct.includeRight_injective (AdeleRing.algebraMap_injective _ _)
  obtain ⟨C, hC, hCc⟩ := GlobalTheory.AdeleCocompactExt.exists_compact_adele_ext F E
  obtain ⟨C₀, hC₀, hC₀c⟩ := GlobalTheory.AdeleCocompact.exists_compact_adele F
  refine ⟨iotaR (AF F) σ J, piR (AF F) σ J, continuous_iotaR _ σ J, continuous_piR _ σ J,
    piR_iotaR _ σ J, fun u hu => iotaR_rat _ σ J hu, fun p hp => piR_rat _ σ J hinj hp,
    exists_cover hinv hJ.1 hσ.2.2.1 hδ hσδ t5 hC hCc hC₀ hC₀c, actW_iotaR _ σ J, ?_⟩
  intro k Y hY
  obtain ⟨D, hD⟩ := exists_left_inv hJ.2 Y hY
  refine ⟨fun m _ j => topRow (matP (AF F) σ J m.1) (ratTup (AF F) Y j), ?_, ?_, ?_, ?_, ?_⟩
  · have hm : Continuous fun m : (piR (AF F) σ J).ker => matP (AF F) σ J m.1 :=
      (continuous_matStab (AF F) σ J).1.comp continuous_subtype_val
    refine continuous_pi fun _ => continuous_pi fun j => ?_
    exact continuous_finset_sum _ fun i _ => (hm.matrix_elem _ _).mul continuous_const
  · intro x y
    funext _ j
    exact topRow_ker_mul (AF F) σ J x y _
  · intro t
    obtain ⟨m, hm⟩ := exists_ker_top (R := AF F) hinv hJ.1 hD (t 0)
    refine ⟨m, ?_⟩
    funext a j
    have ha : a = 0 := Subsingleton.elim _ _
    subst ha
    exact hm j
  · intro m hm
    choose c hc using fun j => topRow_rat hm (Y j)
    exact ⟨fun _ => c, by funext _ j; exact (hc j).symm⟩
  · intro m a
    exact actW_ker (AF F) σ J m a _
end GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct
end
end
section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf
open GlobalTheory.CompanionTheory.SW.ThetaStage
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.stabiliser_splitting_adelic : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → ∃ (ι : HA (AF F) σ J →* stabilizer₂ (AF F) σ J) (π : stabilizer₂ (AF F) σ J →* HA (AF F) σ J), Continuous ι ∧ Continuous π ∧ (∀ u, π (ι u) = u) ∧ (∀ u ∈ HFinIn (AF F) σ J, ι u ∈ ratP (AF F) σ J) ∧ (∀ p ∈ ratP (AF F) σ J, π p ∈ HFinIn (AF F) σ J) ∧ (∃ K : Set (stabilizer₂ (AF F) σ J), IsCompact K ∧ ∀ m ∈ π.ker, ∃ γ ∈ ratP (AF F) σ J, π γ = 1 ∧ γ * m ∈ K) ∧ (∀ (k : ℕ) (u : HA (AF F) σ J) (a : Fin 1 → Fin k → AF F ⊗[F] E) (Y : Fin k → Fin M → AF F ⊗[F] E), actW (AF F) σ (hypOne J) (ι u : HA (AF F) σ (hypOne J)) (consA a Y) = consA a (actW (AF F) σ J u Y)) ∧ ∀ (k : ℕ) (Y : Fin k → Fin M → E), LinearIndependent E Y → ∃ l : π.ker → Fin 1 → Fin k → AF F ⊗[F] E, Continuous l ∧ (∀ x y, l (x * y) = l x + l y) ∧ Function.Surjective l ∧ (∀ m : π.ker, (m : stabilizer₂ (AF F) σ J) ∈ ratP (AF F) σ J → l m ∈ ratA (F := F) (E := E) k) ∧ ∀ (m : π.ker) (a : Fin 1 → Fin k → AF F ⊗[F] E), actW (AF F) σ (hypOne J) ((m : stabilizer₂ (AF F) σ J) : HA (AF F) σ (hypOne J)) (consA a (ratTup (AF F) Y)) = consA (a + l m) (ratTup (AF F) Y) := by
  first | exact @GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct.stab_structure | exact GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct.stab_structure | (intros; apply GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct.stab_structure <;> assumption)
end
section
noncomputable section
namespace GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep
open GlobalTheory.CompanionTheory.SW.ThetaStage
set_option maxHeartbeats 2000000
theorem meanP : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → ∀ n : ℕ, ∀ (μ₁ : Measure (HA (AF F) σ J)) 𝓕₁, IsHaarH F E σ M J μ₁ → IsFDH F E σ M J μ₁ 𝓕₁ → ∀ dA : Measure (Fin 1 → Fin n → AF F ⊗[F] E), IsCovolOne dA → ∀ (Φ : (Fin (n + 1) → Fin (M + 2) → AF F ⊗[F] E) → ℝ≥0∞) (Ψ : (Fin 1 → Fin (M + 2) → AF F ⊗[F] E) → ℝ≥0∞), Measurable Φ → (∀ h : HA (AF F) σ (hypOne J), Ψ (actW (AF F) σ (hypOne J) h (e0 _ M)) = ∫⁻ Y, ∫⁻ a, Φ (actW (AF F) σ (hypOne J) h (consA a Y)) ∂dA ∂(thetaMeas σ J μ₁ 𝓕₁ (framesE σ J (0 : Matrix (Fin n) (Fin n) E)))) → ∃ (μP : Measure (stabilizer₂ (AF F) σ J)) (𝓕P : Set (stabilizer₂ (AF F) σ J)), μP.IsHaarMeasure ∧ IsFundamentalDomain (ratP (AF F) σ J) 𝓕P μP ∧ μP 𝓕P < ⊤ ∧ ∀ g : HA (AF F) σ (hypOne J), (μP 𝓕P)⁻¹ * ∫⁻ u in 𝓕P, phiA σ J n Φ ((u : HA (AF F) σ (hypOne J)) * g) ∂μP = Ψ (actW (AF F) σ (hypOne J) g⁻¹ (e0 _ M)) := by
  intro F E _ _ _ _ _ σ hσ M J hJ n μ₁ 𝓕₁ hμ₁ h𝓕₁ dA hdA Φ Ψ hΦ hyp
  obtain ⟨⟨i1, i2, i3⟩, -⟩ := GlobalTheory.CompanionTheory.AdeleTop.adele_top F
  haveI := i1
  haveI := i2
  haveI := i3
  obtain ⟨hJb, -, -⟩ := GlobalTheory.T.hyperbolic_frames_unitary_stable F E σ hσ M J hJ
  obtain ⟨tg, lc, sc, t2, bs, act⟩ := GlobalTheory.T.adelic_unitary_group_locally_compact F E σ hσ (M + 2) _ hJb (AF F)
  obtain ⟨tg₁, lc₁, sc₁, t2₁, bs₁, act₁⟩ := GlobalTheory.T.adelic_unitary_group_locally_compact F E σ hσ M J hJ (AF F)
  haveI := tg
  haveI := lc
  haveI := sc
  haveI := t2
  haveI := bs
  haveI := tg₁
  haveI := lc₁
  haveI := sc₁
  haveI := t2₁
  haveI := bs₁
  obtain ⟨c1, c2, c3, c4, -, -, -, hB, -, -⟩ := TopK.topTens_props F E σ hσ (AF F)
  haveI := c1
  haveI := c2
  haveI := c3
  haveI := c4
  haveI := hB (n + 1) (M + 2)
  haveI := hB 1 (M + 2)
  haveI := hB n M
  haveI := hB 1 n
  haveI : μ₁.IsHaarMeasure := hμ₁
  haveI : dA.IsAddHaarMeasure := hdA.1
  obtain ⟨D, hD, hD1⟩ := hdA.2
  haveI : Countable E := (Module.finBasis ℚ E).equivFun.toEquiv.injective.countable
  have hPc : IsClosed ((stabilizer₂ (AF F) σ J : Subgroup (HA (AF F) σ (hypOne J))) : Set (HA (AF F) σ (hypOne J))) :=
    isClosed_eq ((act 1).1.comp (continuous_id.prodMk continuous_const)) continuous_const
  haveI : LocallyCompactSpace (stabilizer₂ (AF F) σ J) := hPc.isClosedEmbedding_subtypeVal.locallyCompactSpace
  haveI : SecondCountableTopology (stabilizer₂ (AF F) σ J) := TopologicalSpace.Subtype.secondCountableTopology _
  haveI : BorelSpace (stabilizer₂ (AF F) σ J) := Subtype.borelSpace _
  obtain ⟨ι, π, hιc, hπc, hπι, hι1, hπ1, hK, hιact, hl⟩ := GlobalTheory.T.stabiliser_splitting_adelic F E σ hσ M J hJ
  obtain ⟨hc0, U, hU, hU1⟩ := rational_countable_discrete F E σ hσ (M + 2) _ hJb
  haveI hc₁ : Countable (HFinIn (AF F) σ J) := (rational_countable_discrete F E σ hσ M J hJ).1
  let Γ₁ : Subgroup (HA (AF F) σ J) := HFinIn (AF F) σ J
  haveI hc₁' : Countable Γ₁ := hc₁
  haveI hcP : Countable (ratP (AF F) σ J) := by
    haveI := hc0
    have hinj : Function.Injective fun γ : ratP (AF F) σ J =>
        (⟨((γ : stabilizer₂ (AF F) σ J) : HA (AF F) σ (hypOne J)), γ.2⟩ : HFinIn (AF F) σ (hypOne J)) := by
      intro a b h
      exact Subtype.ext (Subtype.ext (congrArg (fun x : HFinIn (AF F) σ (hypOne J) => (x : HR (AF F) σ (hypOne J))) h))
    exact hinj.countable
  have hfin : μ₁ 𝓕₁ < ⊤ := ((finVol_unitaryGroup F E σ hσ M J hJ).2 μ₁ hμ₁).2 𝓕₁ h𝓕₁
  have hUP : ∃ U' ∈ 𝓝 (1 : stabilizer₂ (AF F) σ J), ∀ γ ∈ ratP (AF F) σ J, γ ∈ U' → γ = 1 := by
    refine ⟨Subtype.val ⁻¹' U, continuous_subtype_val.continuousAt.preimage_mem_nhds hU, ?_⟩
    intro γ hγ hγU
    refine Subtype.ext (hU1 _ hγU ?_)
    exact (mem_HFinIn_iff _ σ _ _).1 hγ
  obtain ⟨ν, 𝓕N, μP, 𝓕P, hν, h𝓕N, hν0, hνf, hμP, h𝓕P, hPf, hform⟩ :=
    GlobalTheory.T.split_extension_fundamental_domain (stabilizer₂ (AF F) σ J) (HA (AF F) σ J) ι π hιc hπc hπι (ratP (AF F) σ J) Γ₁
      hUP hι1 hπ1 μ₁ 𝓕₁ h𝓕₁ hfin hK
  refine ⟨μP, 𝓕P, hμP, h𝓕P, hPf, fun g => ?_⟩
  haveI := hν
  have hNc : IsClosed ((π.ker : Subgroup (stabilizer₂ (AF F) σ J)) : Set (stabilizer₂ (AF F) σ J)) := by
    have : ((π.ker : Subgroup (stabilizer₂ (AF F) σ J)) : Set (stabilizer₂ (AF F) σ J)) = π ⁻¹' {1} := by
      ext x
      simp [MonoidHom.mem_ker]
    rw [this]
    exact isClosed_singleton.preimage hπc
  haveI : LocallyCompactSpace π.ker := hNc.isClosedEmbedding_subtypeVal.locallyCompactSpace
  haveI : SecondCountableTopology π.ker := TopologicalSpace.Subtype.secondCountableTopology _
  haveI : BorelSpace π.ker := Subtype.borelSpace _
  haveI hcN : Countable ((ratP (AF F) σ J).subgroupOf π.ker) := by
    have hinj : Function.Injective fun γ : (ratP (AF F) σ J).subgroupOf π.ker =>
        (⟨(γ : π.ker), Subgroup.mem_subgroupOf.1 γ.2⟩ : ratP (AF F) σ J) := by
      intro a b h
      exact Subtype.ext (Subtype.ext (congrArg (fun x : ratP (AF F) σ J => (x : stabilizer₂ (AF F) σ J)) h))
    exact hinj.countable
  haveI hcΛ : Countable (ratA (F := F) (E := E) n) := by
    have hs : Function.Surjective fun a : Fin 1 → Fin n → E =>
        (⟨ratTup (AF F) a, ⟨a, rfl⟩⟩ : ratA (F := F) (E := E) n) := by
      rintro ⟨_, a, rfl⟩
      exact ⟨a, rfl⟩
    exact hs.countable
  have hl' : ∀ Y : framesE σ J (0 : Matrix (Fin n) (Fin n) E), ∃ l : π.ker → Fin 1 → Fin n → AF F ⊗[F] E,
      Continuous l ∧ (∀ x y, l (x * y) = l x + l y) ∧ Function.Surjective l ∧
      (∀ m : π.ker, (m : stabilizer₂ (AF F) σ J) ∈ ratP (AF F) σ J → l m ∈ ratA (F := F) (E := E) n) ∧
      ∀ (m : π.ker) (a : Fin 1 → Fin n → AF F ⊗[F] E),
        actW (AF F) σ (hypOne J) ((m : stabilizer₂ (AF F) σ J) : HA (AF F) σ (hypOne J)) (consA a (ratTup (AF F) Y.1)) =
          consA (a + l m) (ratTup (AF F) Y.1) := fun Y => hl n Y.1 Y.2.1
  choose ll hlc hladd hlsurj hlrat hlact using hl'

  let eA : (Fin 1 → Fin n → E) ≃ ratA (F := F) (E := E) n := Equiv.ofBijective
    (fun a => ⟨ratTup (AF F) a, ⟨a, rfl⟩⟩)
    ⟨fun a b h => ratTup_adele_injective (F := F) (congrArg Subtype.val h), by
      rintro ⟨_, a, rfl⟩
      exact ⟨a, rfl⟩⟩
  have hact : ∀ k : ℕ, Continuous fun X : Fin k → Fin (M + 2) → AF F ⊗[F] E =>
      actW (AF F) σ (hypOne J) g⁻¹ X := fun k =>
    (act k).1.comp (continuous_const.prodMk continuous_id)
  let K : (Fin n → Fin M → AF F ⊗[F] E) → ℝ≥0∞ := fun Y' =>
    ∫⁻ x, Φ (actW (AF F) σ (hypOne J) g⁻¹ (consA x Y')) ∂dA
  have hjoint : Measurable fun p : (Fin n → Fin M → AF F ⊗[F] E) × (Fin 1 → Fin n → AF F ⊗[F] E) =>
      Φ (actW (AF F) σ (hypOne J) g⁻¹ (consA p.2 p.1)) :=
    hΦ.comp ((hact (n + 1)).comp (continuous_consA.comp continuous_swap)).measurable
  have hKm : Measurable K := hjoint.lintegral_prod_right'
  have hslice : ∀ Y' : Fin n → Fin M → AF F ⊗[F] E, Measurable fun x : Fin 1 → Fin n → AF F ⊗[F] E =>
      Φ (actW (AF F) σ (hypOne J) g⁻¹ (consA x Y')) := fun Y' =>
    hΦ.comp ((hact (n + 1)).comp (continuous_consA.comp (continuous_id.prodMk continuous_const))).measurable

  have hterm : ∀ (u : HA (AF F) σ J) (m : π.ker),
      phiA σ J n Φ ((((m : stabilizer₂ (AF F) σ J) * ι u : stabilizer₂ (AF F) σ J) : HA (AF F) σ (hypOne J)) * g) =
      ∑' Y : framesE σ J (0 : Matrix (Fin n) (Fin n) E), ∑' a : ratA (F := F) (E := E) n,
        Φ (actW (AF F) σ (hypOne J) g⁻¹
          (consA ((a : Fin 1 → Fin n → AF F ⊗[F] E) + ll Y m⁻¹)
            (actW (AF F) σ J u⁻¹ (ratTup (AF F) Y.1)))) := by
    intro u m
    rw [phiA, GlobalTheory.T.frames_sum_by_first_vector F E σ M J n (fun X => Φ (actW (AF F) σ (hypOne J)
      ((((m : stabilizer₂ (AF F) σ J) * ι u : stabilizer₂ (AF F) σ J) : HA (AF F) σ (hypOne J)) * g)⁻¹ (ratTup (AF F) X)))]
    refine tsum_congr fun Y => ?_
    rw [← eA.tsum_eq]
    refine tsum_congr fun a => ?_
    congr 1
    have e1 : ((((m : stabilizer₂ (AF F) σ J) * ι u : stabilizer₂ (AF F) σ J) : HA (AF F) σ (hypOne J)) * g)⁻¹ =
        g⁻¹ * (((ι u⁻¹ : stabilizer₂ (AF F) σ J) : HA (AF F) σ (hypOne J)) *
          (((m⁻¹ : π.ker) : stabilizer₂ (AF F) σ J) : HA (AF F) σ (hypOne J))) := by
      rw [map_inv]
      simp [mul_assoc]
    rw [e1, actW_mul_apply, actW_mul_apply, ratTup_consA, hlact, hιact]
    rfl
  have hinner : ∀ u : HA (AF F) σ J,
      ∫⁻ m in 𝓕N, phiA σ J n Φ ((((m : stabilizer₂ (AF F) σ J) * ι u : stabilizer₂ (AF F) σ J) : HA (AF F) σ (hypOne J)) * g) ∂ν =
      ν 𝓕N * ∑' Y : framesE σ J (0 : Matrix (Fin n) (Fin n) E),
        K (actW (AF F) σ J u⁻¹ (ratTup (AF F) Y.1)) := by
    intro u
    rw [lintegral_congr (hterm u), lintegral_tsum, ← ENNReal.tsum_mul_left]
    · refine tsum_congr fun Y => ?_
      exact GlobalTheory.T.fundamental_domain_fibration_volume π.ker ν ((ratP (AF F) σ J).subgroupOf π.ker) 𝓕N h𝓕N hνf
        (Fin 1 → Fin n → AF F ⊗[F] E) dA (ratA (F := F) (E := E) n) D hD hD1 (ll Y) (hlc Y) (hladd Y)
        (hlsurj Y) (fun γ hγ => hlrat Y γ (Subgroup.mem_subgroupOf.1 hγ)) _ (hslice _)
    · intro Y
      refine Measurable.aemeasurable (Measurable.ennreal_tsum fun a => ?_)
      refine (hslice _).comp ?_
      exact (measurable_const.add ((hlc Y).measurable.comp measurable_inv))
  have hfm : Measurable fun p : stabilizer₂ (AF F) σ J =>
      phiA σ J n Φ ((p : HA (AF F) σ (hypOne J)) * g) := by
    refine Measurable.ennreal_tsum fun X => hΦ.comp ?_
    have : Continuous fun p : stabilizer₂ (AF F) σ J =>
        actW (AF F) σ (hypOne J) ((p : HA (AF F) σ (hypOne J)) * g)⁻¹ (ratTup (AF F) X.1) :=
      (act (n + 1)).1.comp (((continuous_subtype_val.mul continuous_const).inv).prodMk continuous_const)
    exact this.measurable
  have hvol : μP 𝓕P = ν 𝓕N * μ₁ 𝓕₁ := by
    have := hform (fun _ => 1) measurable_const
    simpa [mul_comm] using this
  rw [hform _ hfm, lintegral_congr hinner, lintegral_const_mul' _ _ hνf.ne, hvol, hyp g⁻¹,
    GlobalTheory.T.siegel_mean_value_nonnegative F E σ hσ M J hJ μ₁ 𝓕₁ hμ₁ h𝓕₁ n _ K hKm, ENNReal.mul_inv (Or.inl hν0) (Or.inl hνf.ne)]
  calc _ = (ν 𝓕N)⁻¹ * ν 𝓕N * ((μ₁ 𝓕₁)⁻¹ * ∫⁻ u in 𝓕₁, ∑' Y : framesE σ J (0 : Matrix (Fin n) (Fin n) E), K (actW (AF F) σ J u⁻¹ (ratTup (AF F) Y.1)) ∂μ₁) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel hν0 hνf.ne, one_mul]
end GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf
end
end
section
noncomputable section
namespace GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep
open GlobalTheory.CompanionTheory.SW.ThetaStage
set_option maxHeartbeats 2000000
theorem unfold_frames : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → ∀ n : ℕ, 1 ≤ n → 2 * n < M → ∀ (μ : Measure (HA (AF F) σ (hypOne J))) 𝓕, IsHaarH F E σ (M + 2) (hypOne J) μ → IsFDH F E σ (M + 2) (hypOne J) μ 𝓕 → ∀ (μ₁ : Measure (HA (AF F) σ J)) 𝓕₁, IsHaarH F E σ M J μ₁ → IsFDH F E σ M J μ₁ 𝓕₁ → ∀ dA : Measure (Fin 1 → Fin n → AF F ⊗[F] E), IsCovolOne dA → ∀ (Φ : (Fin (n + 1) → Fin (M + 2) → AF F ⊗[F] E) → ℝ≥0∞) (Ψ : (Fin 1 → Fin (M + 2) → AF F ⊗[F] E) → ℝ≥0∞), Measurable Φ → Measurable Ψ → (∀ h : HA (AF F) σ (hypOne J), Ψ (actW (AF F) σ (hypOne J) h (e0 _ M)) = ∫⁻ Y, ∫⁻ a, Φ (actW (AF F) σ (hypOne J) h (consA a Y)) ∂dA ∂(thetaMeas σ J μ₁ 𝓕₁ (framesE σ J (0 : Matrix (Fin n) (Fin n) E)))) → ∫⁻ X, Φ X ∂(thetaMeas σ (hypOne J) μ 𝓕 (framesE σ (hypOne J) (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) E))) = ∫⁻ y, Ψ y ∂(thetaMeas σ (hypOne J) μ 𝓕 (framesE σ (hypOne J) (0 : Matrix (Fin 1) (Fin 1) E))) := by
  intro F E _ _ _ _ _ σ hσ M J hJ n hn hM μ 𝓕 hμ h𝓕 μ₁ 𝓕₁ hμ₁ h𝓕₁ dA hdA Φ Ψ hΦ hΨ hyp
  obtain ⟨⟨i1, i2, i3⟩, -⟩ := GlobalTheory.CompanionTheory.AdeleTop.adele_top F
  haveI := i1
  haveI := i2
  haveI := i3
  obtain ⟨hJb, he0, hgq⟩ := GlobalTheory.T.hyperbolic_frames_unitary_stable F E σ hσ M J hJ
  obtain ⟨tg, lc, sc, t2, bs, act⟩ := GlobalTheory.T.adelic_unitary_group_locally_compact F E σ hσ (M + 2) _ hJb (AF F)
  haveI := tg
  haveI := lc
  haveI := sc
  haveI := t2
  haveI := bs
  obtain ⟨c1, c2, c3, c4, -, -, -, hB, -, -⟩ := TopK.topTens_props F E σ hσ (AF F)
  haveI := c1
  haveI := c2
  haveI := c3
  haveI := c4
  haveI := hB (n + 1) (M + 2)
  haveI := hB 1 (M + 2)
  haveI : μ.IsHaarMeasure := hμ
  haveI : Countable E := (Module.finBasis ℚ E).equivFun.toEquiv.injective.countable
  obtain ⟨μP, 𝓕P, hμP, h𝓕P, hPf, hmean⟩ := meanP F E σ hσ M J hJ n μ₁ 𝓕₁ hμ₁ h𝓕₁ dA hdA Φ Ψ hΦ hyp
  haveI := hμP
  have hPc : IsClosed ((stabilizer₂ (AF F) σ J : Subgroup (HA (AF F) σ (hypOne J))) : Set (HA (AF F) σ (hypOne J))) :=
    isClosed_eq ((act 1).1.comp (continuous_id.prodMk continuous_const)) continuous_const
  haveI : LocallyCompactSpace (stabilizer₂ (AF F) σ J) := hPc.isClosedEmbedding_subtypeVal.locallyCompactSpace
  haveI : SecondCountableTopology (stabilizer₂ (AF F) σ J) := TopologicalSpace.Subtype.secondCountableTopology _
  haveI : BorelSpace (stabilizer₂ (AF F) σ J) := Subtype.borelSpace _
  haveI hc : Countable (HFinIn (AF F) σ (hypOne J)) := (rational_countable_discrete F E σ hσ (M + 2) _ hJb).1
  let Γ : Subgroup (HA (AF F) σ (hypOne J)) := HFinIn (AF F) σ (hypOne J)
  haveI hc' : Countable Γ := hc
  haveI hcP : Countable (ratP (AF F) σ J) := by
    have hinj : Function.Injective fun γ : ratP (AF F) σ J =>
        (⟨((γ : stabilizer₂ (AF F) σ J) : HA (AF F) σ (hypOne J)), γ.2⟩ : HFinIn (AF F) σ (hypOne J)) := by
      intro a b h
      exact Subtype.ext (Subtype.ext (congrArg (fun x : HFinIn (AF F) σ (hypOne J) => (x : HR (AF F) σ (hypOne J))) h))
    exact hinj.countable
  have hW : ∀ q : framesE σ (hypOne J) (0 : Matrix (Fin 1) (Fin 1) E),
      ∃ g : UJ (σ : E →+* E) (hypOne J), gact σ g q.1 = e0 E M :=
    fun q => GlobalTheory.T.global_unitary_moves_isotropic_frame F E σ hσ M J hJ q.1 q.2
  choose rr hrr using hW
  let r := fun q => ratH (AF F) σ (hypOne J) (rr q)
  have hφ : Measurable (phiA σ J n Φ) := by
    refine Measurable.ennreal_tsum fun X => hΦ.comp ?_
    have : Continuous fun g : HA (AF F) σ (hypOne J) =>
        actW (AF F) σ (hypOne J) g⁻¹ (ratTup (AF F) X.1) :=
      (act (n + 1)).1.comp (continuous_inv.prodMk continuous_const)
    exact this.measurable
  have hmul : ∀ (g h : HA (AF F) σ (hypOne J)) {k : ℕ} (X : Fin k → Fin (M + 2) → AF F ⊗[F] E),
      actW (AF F) σ _ (g * h) X = actW (AF F) σ _ g (actW (AF F) σ _ h X) :=
    fun g h {k} X => actW_mul_apply _ σ _ g h X
  have hfix : ∀ g : UJ (σ : E →+* E) (hypOne J),
      actW (AF F) σ _ (ratH (AF F) σ _ g) (e0 _ M) = ratTup (AF F) (gact σ g (e0 E M)) := by
    intro g
    rw [← ratTup_e0, actW_ratH']
  have hinv : ∀ u ∈ ratP (AF F) σ J, ∀ g, phiA σ J n Φ ((stabilizer₂ (AF F) σ J).subtype u * g) = phiA σ J n Φ g := by
    intro u hu g
    obtain ⟨w, hw⟩ := exists_ratH (AF F) σ _ (u : HA (AF F) σ (hypOne J)) hu
    have hw0 : gact σ w (e0 E M) = e0 E M := by
      have h1 : actW (AF F) σ (hypOne J) (u : HA (AF F) σ (hypOne J)) (e0 _ M) = e0 _ M := u.2
      rw [hw, hfix, ← ratTup_e0] at h1
      exact ratTup_adele_injective (F := F) h1
    have hw1 : gact σ w⁻¹ (e0 E M) = e0 E M := by
      conv_lhs => rw [← hw0]
      exact gact_inv_gact σ w _
    have e : ∀ X : Fin (n + 1) → Fin (M + 2) → E,
        actW (AF F) σ _ ((stabilizer₂ (AF F) σ J).subtype u * g)⁻¹ (ratTup (AF F) X) =
          actW (AF F) σ _ g⁻¹ (ratTup (AF F) (gact σ w⁻¹ X)) := by
      intro X
      rw [mul_inv_rev, hmul]
      change actW (AF F) σ _ g⁻¹ (actW (AF F) σ _ (u : HA (AF F) σ (hypOne J))⁻¹ (ratTup (AF F) X)) = _
      rw [hw, ratH_inv, actW_ratH']
    simp only [phiA, e]
    exact GlobalTheory.T.frames_sum_invariant_under_stabiliser F E σ M J n w⁻¹ hw1 (fun X => Φ (actW (AF F) σ _ g⁻¹ (ratTup (AF F) X)))
  have hΓ : ∀ u ∈ ratP (AF F) σ J, (stabilizer₂ (AF F) σ J).subtype u ∈ Γ := fun u hu => hu
  have hrinv : ∀ q, gact σ (rr q)⁻¹ (e0 E M) = q.1 := by
    intro q
    rw [← hrr q, gact_inv_gact]
  have huniq : ∀ γ ∈ Γ, ∃! q, ∃ u ∈ ratP (AF F) σ J, γ = (stabilizer₂ (AF F) σ J).subtype u * r q := by
    intro γ hγ
    obtain ⟨g, rfl⟩ := exists_ratH (AF F) σ _ γ hγ
    have hy := hgq g⁻¹ _ he0
    let q : framesE σ (hypOne J) (0 : Matrix (Fin 1) (Fin 1) E) := ⟨_, hy⟩
    have hst : ratH (AF F) σ _ g * (r q)⁻¹ ∈ stabilizer₂ (AF F) σ J := by
      change actW (AF F) σ _ (ratH (AF F) σ _ g * (r q)⁻¹) (e0 _ M) = e0 _ M
      have e1 : (r q)⁻¹ = ratH (AF F) σ _ (rr q)⁻¹ := ratH_inv _ σ _ _
      rw [hmul, e1, hfix, hrinv, actW_ratH']
      change ratTup (AF F) (gact σ g (gact σ g⁻¹ _)) = _
      rw [gact_gact_inv, ratTup_e0]
    have hmemu : (⟨_, hst⟩ : stabilizer₂ (AF F) σ J) ∈ ratP (AF F) σ J :=
      Subgroup.mul_mem Γ (ratH_mem _ σ _ g) (Subgroup.inv_mem Γ (ratH_mem _ σ _ (rr q)))
    refine ⟨q, ⟨⟨_, hst⟩, hmemu, ?_⟩, ?_⟩
    · change ratH (AF F) σ _ g = ratH (AF F) σ _ g * (r q)⁻¹ * r q
      rw [inv_mul_cancel_right]
    rintro q' ⟨u', -, he⟩
    apply Subtype.ext
    apply ratTup_adele_injective (F := F)
    have e1 : actW (AF F) σ _ (ratH (AF F) σ _ g)⁻¹ (e0 _ M) = ratTup (AF F) q.1 := by
      rw [ratH_inv, hfix]
    have e2 : actW (AF F) σ _ (ratH (AF F) σ _ g)⁻¹ (e0 _ M) = ratTup (AF F) q'.1 := by
      have e3 : (r q')⁻¹ = ratH (AF F) σ _ (rr q')⁻¹ := ratH_inv _ σ _ _
      have h6 : (ratH (AF F) σ _ g)⁻¹ = (r q')⁻¹ * ((u'⁻¹ : stabilizer₂ (AF F) σ J) : HA (AF F) σ (hypOne J)) := by
        rw [he, mul_inv_rev]
        rfl
      have h7 : actW (AF F) σ (hypOne J) ((u'⁻¹ : stabilizer₂ (AF F) σ J) : HA (AF F) σ (hypOne J)) (e0 _ M) = e0 _ M :=
        (u'⁻¹).2
      rw [h6, hmul, h7, e3, hfix, hrinv]
    rw [← e1, ← e2]
  have key := GlobalTheory.T.quotient_measure_tower _ _ (stabilizer₂ (AF F) σ J).subtype hPc.isClosedEmbedding_subtypeVal μ μP Γ
    (ratP (AF F) σ J) 𝓕 𝓕P h𝓕 h𝓕P hPf hΓ _ r (fun q => ratH_mem _ σ _ _) huniq (phiA σ J n Φ) hφ hinv
  have hA : ∀ h : HA (AF F) σ (hypOne J),
      ∑' Y : framesE σ (hypOne J) (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) E),
        Φ (actW (AF F) σ _ h⁻¹ (ratTup (AF F) Y.1)) = ∑' q, phiA σ J n Φ (r q * h) := by
    intro h
    rw [GlobalTheory.T.isotropic_frames_sum_by_orbit F E σ M J n rr hrr (fun Y => Φ (actW (AF F) σ _ h⁻¹ (ratTup (AF F) Y)))]
    refine tsum_congr fun q => tsum_congr fun X => ?_
    have e3 : (r q)⁻¹ = ratH (AF F) σ _ (rr q)⁻¹ := ratH_inv _ σ _ _
    rw [mul_inv_rev, hmul, e3, actW_ratH']
  rw [GlobalTheory.T.siegel_mean_value_nonnegative F E σ hσ (M + 2) _ hJb μ 𝓕 hμ h𝓕 (n + 1) _ Φ hΦ,
    GlobalTheory.T.siegel_mean_value_nonnegative F E σ hσ (M + 2) _ hJb μ 𝓕 hμ h𝓕 1 _ Ψ hΨ]
  congr 1
  calc _ = ∫⁻ h in 𝓕, ∑' q, phiA σ J n Φ (r q * h) ∂μ := lintegral_congr hA
    _ = _ := key
    _ = _ := by
      refine lintegral_congr fun h => tsum_congr fun q => ?_
      have e3 : (r q)⁻¹ = ratH (AF F) σ _ (rr q)⁻¹ := ratH_inv _ σ _ _
      refine (hmean (r q * h)).trans ?_
      rw [mul_inv_rev, hmul, e3, hfix, hrinv]
end GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep
set_option maxHeartbeats 1000000
theorem solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → ∀ n : ℕ, 1 ≤ n → 2 * n < M → ∀ (μ : Measure (HA (AF F) σ (hypOne J))) 𝓕, IsHaarH F E σ (M + 2) (hypOne J) μ → IsFDH F E σ (M + 2) (hypOne J) μ 𝓕 → ∀ (μ₁ : Measure (HA (AF F) σ J)) 𝓕₁, IsHaarH F E σ M J μ₁ → IsFDH F E σ M J μ₁ 𝓕₁ → ∀ dA : Measure (Fin 1 → Fin n → AF F ⊗[F] E), IsCovolOne dA → ∀ (Φ : (Fin (n + 1) → Fin (M + 2) → AF F ⊗[F] E) → ℝ≥0∞) (Ψ : (Fin 1 → Fin (M + 2) → AF F ⊗[F] E) → ℝ≥0∞), Measurable Φ → Measurable Ψ → (∀ h : HA (AF F) σ (hypOne J), Ψ (actW (AF F) σ (hypOne J) h (e0 _ M)) = ∫⁻ Y, ∫⁻ a, Φ (actW (AF F) σ (hypOne J) h (consA a Y)) ∂dA ∂(thetaMeas σ J μ₁ 𝓕₁ (framesE σ J (0 : Matrix (Fin n) (Fin n) E)))) → ∫⁻ X, Φ X ∂(thetaMeas σ (hypOne J) μ 𝓕 (framesE σ (hypOne J) (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) E))) = ∫⁻ y, Ψ y ∂(thetaMeas σ (hypOne J) μ 𝓕 (framesE σ (hypOne J) (0 : Matrix (Fin 1) (Fin 1) E))) := by
  first | exact @GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.unfold_frames | exact GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.unfold_frames | (intros; apply GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.unfold_frames <;> assumption)
