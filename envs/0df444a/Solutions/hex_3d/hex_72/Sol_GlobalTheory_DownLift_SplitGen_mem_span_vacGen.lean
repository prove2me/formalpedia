-- Prove2me | solution 1 for GlobalTheory.DownLift.SplitGen.mem_span_vacGen
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-07T02:04:35.656481+00:00
-- url     : https://prove2.me/submissions/54e4d456-9695-4a3d-bf0e-a671bdb25a04

import Mathlib
import Definitions.hex_a0.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DropPlInsert
import Definitions.hex_3d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsInvariantForm
import Definitions.hex_9d.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalVAlgebraMapMem
import Definitions.hex_03.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSameImagesMatrix
import Definitions.hex_f0.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulAddOneSubInverse
import Definitions.hex_14.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSplitFrameSelfDualLatticeCompletion
import Definitions.hex_ba.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHomLatticeIffIntegralMatrixSplitChart
import Definitions.hex_25.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHyperspecialIffGIntOfSuppAtSplit
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_52.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FockVectorsChainIsVacuumOffThetaLevels
import Definitions.hex_77.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilActionLiftPairStepVectorInvLevelChar
import Definitions.hex_68.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedHomLatticeMultipleMemOpenLevel
import Definitions.hex_ec.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedHomLatticeFinitelyGenerated
import Definitions.hex_88.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaFunctionLocalGenerationSplitPlaceOffLevels
import Theorems.hex_e8.hex_79.Thm_Formalism_UG_P_glint_finite_residueField
import Theorems.hex_87.hex_fb.Thm_GlobalTheory_AdelicLatMove_mt_one
import Theorems.hex_95.hex_7f.Thm_GlobalTheory_DownLift_GenFinite_theta_add
import Theorems.hex_94.hex_9c.Thm_GlobalTheory_DownLift_GenFinite_theta_smul
import Theorems.hex_26.hex_d0.Thm_GlobalTheory_DownLift_GenFinite_theta_sub
import Theorems.hex_e7.hex_ee.Thm_GlobalTheory_DownLift_SplitGen_coord_tgt
import Theorems.hex_b9.hex_3e.Thm_GlobalTheory_DownLift_SplitGen_eq_zero_of_invForm
import Theorems.hex_59.hex_9e.Thm_GlobalTheory_DownLift_SplitGen_exists_invForm
import Theorems.hex_af.hex_31.Thm_GlobalTheory_DownLift_SplitGen_exists_same_images_matrix
import Theorems.hex_1d.hex_7a.Thm_GlobalTheory_DownLift_SplitGen_exists_vac
import Theorems.hex_a9.hex_fa.Thm_GlobalTheory_DownLift_SplitGen_heis_mem_locSpan
import Theorems.hex_a2.hex_dc.Thm_GlobalTheory_DownLift_SplitGen_invForm_heis_vac
import Theorems.hex_90.hex_ac.Thm_GlobalTheory_DownLift_SplitGen_invForm_om
import Theorems.hex_28.hex_d3.Thm_GlobalTheory_DownLift_SplitGen_invNat_nsmul
import Theorems.hex_8b.hex_7b.Thm_GlobalTheory_DownLift_SplitGen_isHalf_place_left
import Theorems.hex_24.hex_4e.Thm_GlobalTheory_DownLift_SplitGen_lat_facts
import Theorems.hex_9e.hex_de.Thm_GlobalTheory_DownLift_SplitGen_lat_level
import Theorems.hex_40.hex_b6.Thm_GlobalTheory_DownLift_SplitGen_locSpan_trans
import Theorems.hex_c7.hex_69.Thm_GlobalTheory_DownLift_SplitGen_psi_flip
import Theorems.hex_6b.hex_f8.Thm_GlobalTheory_DownLift_SplitGen_self_mem_locSpan
import Theorems.hex_bd.hex_32.Thm_GlobalTheory_DownLift_SplitGen_splitHalf_coordinate_source_matrix_identity
import Theorems.hex_d7.hex_3d.Thm_GlobalTheory_DownLift_SplitGen_sympl_down_up
import Theorems.hex_9e.hex_c2.Thm_GlobalTheory_DownLift_SplitGen_theta_heis
import Theorems.hex_aa.hex_c4.Thm_GlobalTheory_SplitChart_exists_chart
import Theorems.hex_02.hex_14.Thm_GlobalTheory_SplitFrame_exists_frame
import Theorems.hex_72.hex_02.Thm_GlobalTheory_SplitHecke_IntM_transpose
import Theorems.hex_bf.hex_c3.Thm_GlobalTheory_SplitHecke_Stab_mem_KsphC_iff_gInt
import Theorems.hex_07.hex_bf.Thm_GlobalTheory_SplitHecke_intM_iff
import Theorems.hex_12.hex_e2.Thm_GlobalTheory_SplitHecke_rho_val
import Theorems.hex_6b.hex_5b.Thm_GlobalTheory_SplitHomLattice_mem_latO_iff_intM
import Theorems.hex_fe.hex_d5.Thm_GlobalTheory_SplitLinear_chart_inj
import Theorems.hex_4d.hex_29.Thm_GlobalTheory_SplitLinear_exists_section
import Theorems.hex_fc.hex_da.Thm_GlobalTheory_SplitLinear_section_act
import Theorems.hex_64.hex_aa.Thm_GlobalTheory_SplitLinear_suppAt_of
import Theorems.hex_18.hex_f4.Thm_GlobalTheory_SplitLinear_suppAt_one
import Theorems.hex_40.hex_a5.Thm_GlobalTheory_SplitOnto_exists_suppAt_rho_eq
import Theorems.hex_7f.hex_a2.Thm_GlobalTheory_SplitScalar_half_fin
import Theorems.hex_68.hex_3e.Thm_GlobalTheory_SplitScalar_half_orth
import Theorems.hex_27.hex_14.Thm_GlobalTheory_SplitScalar_heisO_add_of_orth
import Theorems.hex_13.hex_3c.Thm_GlobalTheory_SplitScalar_heisO_comm
import Theorems.hex_86.hex_11.Thm_GlobalTheory_SplitScalar_heisO_zero
import Theorems.hex_38.hex_5c.Thm_GlobalTheory_SplitScalar_isHalf_nsmul
import Theorems.hex_36.hex_10.Thm_GlobalTheory_SplitScalar_off_smul_mt_inv
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
noncomputable section
namespace GlobalTheory.DownLift.SplitGen
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D} {e : AE D}
open GlobalTheory.SplitHecke GlobalTheory.SplitLinear
theorem exists_coord (S T : HSp D) (he : IsSplitIdem D e) :
    ∃ (v : HeightOneSpectrum (𝓞 D.host.F)) (τ : Matrix (Fin S.rank) (Fin T.rank) (Fv D.host.F v) →+ WO S T),
      (∀ m, IsHalf e (τ m)) ∧ (∀ x, IsHalf e x → ∃ m, τ m = x) ∧
      (∀ m, τ m ∈ lat0 S T ↔ ∃ z : Matrix (Fin S.rank) (Fin T.rank) (Ov D v), m = z.map (algebraMap (Ov D v) (Fv D.host.F v))) ∧
      (∀ k : GL (Fin S.rank) (Ov D v), ∃ g : GA D S, SuppAt e S g ∧ g ∈ KsphC S ∅ ∧
        ∀ m : Matrix (Fin S.rank) (Fin T.rank) (Fv D.host.F v), actO S T g⁻¹ 1⁻¹ (τ m) =
          τ ((((k : Matrix (Fin S.rank) (Fin S.rank) (Ov D v)).map (algebraMap (Ov D v) (Fv D.host.F v)) :
            Matrix (Fin S.rank) (Fin S.rank) (Fv D.host.F v)) * m : Matrix (Fin S.rank) (Fin T.rank) (Fv D.host.F v))))  ∧
      ∀ γ : GL (Fin T.rank) (Fv D.host.F v), ∃ h : GA D T, SuppAt e T h ∧
        ∀ m : Matrix (Fin S.rank) (Fin T.rank) (Fv D.host.F v), actO S T 1⁻¹ h⁻¹ (τ m) =
          τ (m * (γ : Matrix (Fin T.rank) (Fin T.rank) (Fv D.host.F v)) :
            Matrix (Fin S.rank) (Fin T.rank) (Fv D.host.F v)) := by
  obtain ⟨v, π, hπ⟩ := GlobalTheory.SplitChart.exists_chart e he
  obtain ⟨βS, hS⟩ := GlobalTheory.SplitFrame.exists_frame e v π he hπ S
  obtain ⟨βT, hT⟩ := GlobalTheory.SplitFrame.exists_frame e v π he hπ T
  obtain ⟨c, hc0, hc⟩ := GlobalTheory.SplitHomLattice.mem_latO_iff_intM e v π he hπ S T βS βT hS hT
  obtain ⟨σ, q1, q2⟩ := exists_section (S := S) (T := T) he.1 hπ
  let A : Matrix (Fin S.rank) (Fin T.rank) (Fv D.host.F v) →+ Matrix (Fin T.rank) (Fin S.rank) (Fv D.host.F v) :=
    AddMonoidHom.mk' (fun m => c⁻¹ • (βT.1 * mᵀ * (βS⁻¹).1)) fun a b => by
      rw [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul, smul_add]
  have hA : ∀ m, A m = c⁻¹ • (βT.1 * mᵀ * (βS⁻¹).1) := fun _ => rfl
  have one : ∀ V : HSp D, (mt V 1).map π = 1 := fun V => by
    rw [GlobalTheory.AdelicLatMove.mt_one, Matrix.map_one _ π.map_zero π.map_one]
  refine ⟨v, σ.comp A, fun m => q2 _, fun x hx => ⟨(c • ((βT⁻¹).1 * Matrix.map x π * βS.1))ᵀ, ?_⟩, fun m => ?_,
    fun k => ?_, fun γ => ?_⟩
  · refine chart_inj hπ (q2 _) hx ?_
    rw [AddMonoidHom.comp_apply, q1, hA, Matrix.transpose_transpose, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      inv_mul_cancel₀ hc0, one_smul]
    simp only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  · have e1 : c • ((βT⁻¹).1 * A m * βS.1) = mᵀ := by
      rw [hA, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hc0, one_smul]
      simp only [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
      rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    rw [AddMonoidHom.comp_apply, hc _ (q2 _), q1, e1]
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨z, hz⟩ := intM_iff.1 h.transpose
      exact ⟨z, hz.symm⟩
    · rintro ⟨z, rfl⟩
      exact (intM_iff.2 ⟨z, rfl⟩).transpose
  · let k' : GL (Fin S.rank) (Fv D.host.F v) :=
      ⟨((k : Matrix _ _ (Ov D v)).map (algebraMap (Ov D v) (Fv D.host.F v)))ᵀ,
        (((k⁻¹ : GL _ _) : Matrix _ _ (Ov D v)).map (algebraMap (Ov D v) (Fv D.host.F v)))ᵀ,
        by rw [← Matrix.transpose_mul, ← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _),
          Matrix.transpose_one],
        by rw [← Matrix.transpose_mul, ← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _),
          Matrix.transpose_one]⟩
    obtain ⟨g, hg, hρ⟩ := GlobalTheory.SplitOnto.exists_suppAt_rho_eq e v π he hπ S βS k'
    refine ⟨g, hg, (GlobalTheory.SplitHecke.Stab.mem_KsphC_iff_gInt e v π he hπ S βS hS g hg).2 (by
      rw [hρ]
      exact ⟨(intM_iff.2 ⟨_, rfl⟩).transpose, (intM_iff.2 ⟨_, rfl⟩).transpose⟩), fun m => ?_⟩
    have e1 : (βS⁻¹).1 * (mt S g).map π = k'.1 * (βS⁻¹).1 := by
      rw [← hρ, rho_val, Matrix.mul_assoc _ βS.1, Units.mul_inv, Matrix.mul_one]
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, section_act hπ q1 q2, inv_one, one]
    exact congrArg σ (splitHalf_coordinate_source_matrix_identity _ _ _ _ _ m e1)
  · let γ' : GL (Fin T.rank) (Fv D.host.F v) :=
      ⟨γ.1ᵀ, (γ⁻¹).1ᵀ, by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one],
        by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]⟩
    obtain ⟨h, hh, hρ⟩ := GlobalTheory.SplitOnto.exists_suppAt_rho_eq e v π he hπ T βT γ'
    refine ⟨h⁻¹, suppAt_of (GlobalTheory.SplitScalar.off_smul_mt_inv hh), fun m => ?_⟩
    have e1 : (mt T h).map π * βT.1 = βT.1 * γ'.1 := by
      rw [← hρ, rho_val, Matrix.mul_assoc (βT⁻¹).1, ← Matrix.mul_assoc βT.1, Units.mul_inv, Matrix.one_mul]
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, section_act hπ q1 q2, inv_inv, one]
    exact congrArg σ (coord_tgt _ _ _ _ _ m e1)
end GlobalTheory.DownLift.SplitGen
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
noncomputable section
open GlobalTheory GlobalTheory.DownLift GlobalTheory.DownLift.SplitGen
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D} {e : AE D}
open GlobalTheory.SplitScalar
variable {χS χT : (AE D)ˣ →* Circle} {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)}
open GlobalTheory.SplitHecke
theorem solution (hW : IsWeilDatumO ψ S T χS χT om) (hr : T.rank ≤ S.rank) (he : IsSplitIdem D e)
    {f₀ f : WO S T → ℂ} (hf₀ : HalfVac ψ S T e f₀) (h0 : f₀ ≠ 0) (hf : IsThetaFunO ψ S T f)
    (hK : ∀ g, SuppAt e S g → g ∈ KsphC S ∅ → om (g, 1) f = f ∧ om (g, 1) f₀ = f₀) :
    f ∈ Submodule.span ℂ (vacGen ψ om e f) := by
  classical
  have hψ := hW.std
  obtain ⟨v, τ, c1, c2, c3, c4, c5⟩ := exists_coord S T he
  haveI : Finite (IsLocalRing.ResidueField (Ov D v)) := Formalism.UG.P.glint_finite_residueField v
  let M : {ℓ // InvForm ψ S T e ℓ} → (WO S T → ℂ) →ₗ[ℂ] (Matrix (Fin S.rank) (Fin T.rank) (Fv D.host.F v) → ℂ) :=
    fun ℓ => LinearMap.pi fun m => ℓ.1 ∘ₗ heisL ψ S T (τ m)
  have hM : ∀ ℓ φ m, M ℓ φ m = ℓ.1 (heisO ψ S T (τ m) φ) := fun _ _ _ => rfl
  obtain ⟨k, hk, hfix⟩ := lat_level hψ hf
  have hk0 : (k : Ov D v) ≠ 0 := fun h => by
    have h1 := congrArg (algebraMap (Ov D v) (Fv D.host.F v)) h
    rw [map_natCast, map_zero, ← map_natCast (algebraMap D.host.F (Fv D.host.F v)),
      map_eq_zero_iff _ (algebraMap D.host.F (Fv D.host.F v)).injective] at h1
    exact hk.ne' (Nat.cast_eq_zero.1 h1)
  obtain ⟨ℓ₀, hℓ₀, hne⟩ := exists_invForm hψ he hf₀ h0
  suffices key : ∃ F ∈ Submodule.span ℂ (vacGen ψ om e f), ∀ ℓ, M ℓ F = M ℓ f by
    obtain ⟨F, hF, hMF⟩ := key
    have hFθ : IsThetaFunO ψ S T F := by
      clear hMF
      induction hF using Submodule.span_induction with
      | mem x hx => obtain ⟨h, φ, -, hφ, rfl⟩ := hx; exact hW.om_pres _ _ hφ.1
      | zero => simpa using theta_smul (0 : ℂ) hf
      | add x y _ _ hx hy => exact theta_add hx hy
      | smul c x _ hx => exact theta_smul c hx
    have : F - f = 0 := eq_zero_of_invForm hψ he (theta_sub hFθ hf) fun ℓ hℓ x hx => by
      obtain ⟨m, rfl⟩ := c2 x hx
      rw [← hM ⟨ℓ, hℓ⟩, map_sub, hMF, sub_self, Pi.zero_apply]
    exact (sub_eq_zero.1 this).subst (motive := fun x => x ∈ Submodule.span ℂ (vacGen ψ om e f)) hF
  refine exists_same_images_matrix hr hk0 M f (Submodule.span ℂ (vacGen ψ om e f))
    (fun ℓ => ⟨fun x z => ?_, fun x hx => ?_, fun κ x => ?_⟩) fun z γ => ?_
  · have e1 : ((k : Ov D v) • z).map (algebraMap (Ov D v) (Fv D.host.F v)) =
        k • z.map (algebraMap (Ov D v) (Fv D.host.F v)) := by
      ext i j
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_natCast, nsmul_eq_mul]
    rw [hM, hM, e1, map_add, map_nsmul, heisO_add_of_orth ψ S T (half_orth he (c1 _) (isHalf_nsmul (c1 _) k)),
      hfix _ ((c3 _).2 ⟨z, rfl⟩)]
  · rw [map_natCast, Nat.cast_smul_eq_nsmul, ← c3, map_nsmul]
    refine (lat_facts hψ S T he).2.2.2.1 _ (isHalf_nsmul (c1 x) k) fun y hy hy' => ?_
    have h2 := ℓ.2 _ (isHalf_nsmul hy' k) _ (theta_heis hψ hf (half_fin he (c1 x)))
    rw [heisO_comm, hfix y hy, map_smul, smul_eq_mul] at h2
    have h3 := psi_flip (mul_right_cancel₀ hx (h2.trans (one_mul _).symm))
    rwa [← invNat_nsmul hk (τ x), ← sympl_down_up hk] at h3
  · obtain ⟨g, g1, g2, g3⟩ := c4 κ
    obtain ⟨c, -, hc⟩ := invForm_om hW he g1 (GlobalTheory.SplitLinear.suppAt_one e T)
    have h1 := hc ℓ₀ hℓ₀ f₀ hf₀.1 (τ 0) (c1 0)
    rw [g3, Matrix.mul_zero, map_zero, (hK g g1 g2).2, heisO_zero] at h1
    have h2 := hc ℓ.1 ℓ.2 f hf (τ x) (c1 x)
    rw [g3, (hK g g1 g2).1, ← mul_right_cancel₀ hne ((one_mul _).trans h1), one_mul] at h2
    exact h2.symm
  · obtain ⟨h, h1, h2⟩ := c5 γ
    obtain ⟨c, hc0, hc⟩ := invForm_om hW he (GlobalTheory.SplitLinear.suppAt_one e S) h1
    obtain ⟨φ, p1, p2, p3⟩ := exists_vac hψ he (theta_heis hψ hf (half_fin he (c1 z)))
    refine ⟨c⁻¹ • om (1, h) φ, Submodule.smul_mem _ _ (Submodule.subset_span ⟨h, φ, locSpan_trans
      (heis_mem_locSpan (self_mem_locSpan f) (isHalf_place_left he (c1 z))) p1, p2, rfl⟩), fun ℓ => funext fun m => ?_⟩
    rw [map_smul, Pi.smul_apply, hM, hc ℓ.1 ℓ.2 φ p2.1 _ (c1 m), h2, smul_eq_mul, inv_mul_cancel_left₀ hc0, Pi.smul_apply,
      hM, smul_eq_mul]
    by_cases hm : τ (m * (γ : Matrix (Fin T.rank) (Fin T.rank) (Fv D.host.F v)) :
        Matrix (Fin S.rank) (Fin T.rank) (Fv D.host.F v)) ∈ lat0 S T
    · rw [Set.indicator_of_mem (by exact (c3 _).1 hm), mul_one, p2.2 _ hm (Or.inl (c1 _)), p3 ℓ.1 ℓ.2]
    · rw [Set.indicator_of_notMem (by exact fun h' => hm ((c3 _).2 h')), mul_zero, invForm_heis_vac hψ he ℓ.2 p2 (c1 _) hm]
