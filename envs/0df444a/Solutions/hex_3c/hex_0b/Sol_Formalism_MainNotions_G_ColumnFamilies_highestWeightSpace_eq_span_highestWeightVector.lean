-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.highestWeightSpace_eq_span_highestWeightVector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:04:47.698167+00:00
-- url     : https://prove2.me/submissions/25cc2b75-145d-4a53-9ed4-800a51f9d48d

import Definitions.hex_de.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_DualWeightVectorApplyEqZeroOfNeNeg
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_12.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightConditionFromIntegralForm
import Definitions.hex_82.hex_48.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_HighestWeightSpaceEqSpanHighestWeightVector
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_9e.hex_cf.Thm_Formalism_MainNotions_G_ColumnFamilies_Oval_add
import Theorems.hex_1f.hex_9b.Thm_Formalism_MainNotions_G_ColumnFamilies_Oval_zero
import Theorems.hex_e4.hex_cf.Thm_Formalism_MainNotions_G_Joints_HomD_add
import Theorems.hex_99.hex_90.Thm_Formalism_MainNotions_G_Joints_HomD_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.Joints
variable {n : ℕ} {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {V : Type*} [AddCommGroup V] [Module (KK O) V] [Module O V] [IsScalarTower O (KK O) V]
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution [CharZero (KK O)] {E : GLOps n (KK O) V} {lam : Fin n → ℤ} {v : V} (hI : IsIrrHW E lam v) {x : V}
    (hx : x ∈ weightSp E lam) : ∃ c : KK O, x = c • v := by
  obtain ⟨hR, -, ⟨hv0, hvl, hraise⟩, hspan⟩ := hI
  have rel := hR.1
  have hwt : ∀ (ν : Fin n → ℤ) (y : V), y ∈ weightSp E ν ↔ ∀ a, E a a y = ((ν a : ℤ) : KK O) • y := by
    intro ν y
    unfold Formalism.MainNotions.G.weightSp
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply, sub_eq_zero]
  have hshift : ∀ (a b : Fin n) (ν : Fin n → ℤ) (y : V), y ∈ weightSp E ν →
      E a b y ∈ weightSp E (ν + Pi.single a 1 - Pi.single b 1) := by
    intro a b ν y hy
    rw [hwt] at hy ⊢
    intro c
    have h := congrArg (fun T : Module.End (KK O) V => T y) (rel c c a b)
    simp only [LinearMap.sub_apply, Module.End.mul_apply, hy c, map_smul] at h
    rw [sub_eq_iff_eq_add] at h
    rw [h]
    rcases eq_or_ne c a with rfl | hca <;> rcases eq_or_ne b c with rfl | hbc
    · simp [Pi.single_apply]
    · simp only [eq_self_iff_true, if_true, if_neg hbc, LinearMap.zero_apply, sub_zero, Pi.add_apply,
        Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hbc.symm, Int.cast_add, Int.cast_one, add_smul,
        one_smul]
      abel
    · simp only [eq_self_iff_true, if_true, if_neg hca, LinearMap.zero_apply, zero_sub, Pi.add_apply,
        Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hca, add_zero, Int.cast_sub, Int.cast_one, sub_smul,
        one_smul]
      abel
    · simp [Pi.single_apply, hca, hbc, hbc.symm]
  let L : Submonoid (Module.End (KK O) V) := Submonoid.closure {T | ∃ a b, b < a ∧ T = E a b}
  let U : Submodule (KK O) V := Submodule.span (KK O) {y | ∃ u ∈ L, y = u v}
  have hLU : ∀ u ∈ L, ∀ y ∈ U, u y ∈ U := by
    intro u hu y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨w, hw, rfl⟩ := hz
      exact Submodule.subset_span ⟨u * w, L.mul_mem hu hw, rfl⟩
    | zero => simp
    | add y z _ _ hy hz =>
      rw [map_add]
      exact U.add_mem hy hz
    | smul c y _ hy =>
      rw [map_smul]
      exact U.smul_mem c hy
  have hv : v ∈ U := Submodule.subset_span ⟨1, L.one_mem, rfl⟩
  have base : ∀ c d, E c d v ∈ U := by
    intro c d
    rcases lt_trichotomy c d with h | rfl | h
    · rw [hraise c d h]
      exact U.zero_mem
    · rw [(hwt lam v).1 hvl c]
      exact U.smul_mem _ hv
    · exact Submodule.subset_span ⟨E c d, Submonoid.subset_closure ⟨c, d, h, rfl⟩, rfl⟩
  have key : ∀ u ∈ L, ∀ c d, E c d (u v) ∈ U := by
    intro u hu
    induction hu using Submonoid.closure_induction_left with
    | one =>
      intro c d
      exact base c d
    | mul_left x hx y hy ih =>
      intro c d
      obtain ⟨a, b, hab, rfl⟩ := hx
      rw [Module.End.mul_apply]
      have h := congrArg (fun T : Module.End (KK O) V => T (y v)) (rel c d a b)
      simp only [LinearMap.sub_apply, Module.End.mul_apply] at h
      rw [sub_eq_iff_eq_add] at h
      rw [h]
      refine U.add_mem (U.sub_mem ?_ ?_) (hLU _ (Submonoid.subset_closure ⟨a, b, hab, rfl⟩) _ (ih c d))
      · split_ifs
        · exact ih c b
        · simp
      · split_ifs
        · exact ih a d
        · simp
  have hEU : ∀ c d, ∀ y ∈ U, E c d y ∈ U := by
    intro c d y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨u, hu, rfl⟩ := hz
      exact key u hu c d
    | zero => simp
    | add y z _ _ hy hz =>
      rw [map_add]
      exact U.add_mem hy hz
    | smul t y _ hy =>
      rw [map_smul]
      exact U.smul_mem t hy
  have hUtop : U = ⊤ := by
    rw [eq_top_iff, ← hspan]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨u, hu, rfl⟩
    induction hu using Submonoid.closure_induction_left with
    | one => exact hv
    | mul_left x hx y _ ih =>
      obtain ⟨⟨a, b⟩, rfl⟩ := hx
      rw [Module.End.mul_apply]
      exact hEU a b _ ih
  have hLw : ∀ u ∈ L, (∃ t : KK O, u v = t • v) ∨ ∃ ν : Fin n → ℤ,
      ∑ c : Fin n, ((c : ℕ) : ℤ) * lam c < ∑ c : Fin n, ((c : ℕ) : ℤ) * ν c ∧ u v ∈ weightSp E ν := by
    intro u hu
    induction hu using Submonoid.closure_induction_left with
    | one => exact Or.inl ⟨1, by simp⟩
    | mul_left x hx y _ ih =>
      obtain ⟨a, b, hab, rfl⟩ := hx
      rw [Module.End.mul_apply]
      right
      have hsum : ∀ ν : Fin n → ℤ, ∑ c : Fin n, ((c : ℕ) : ℤ) * (ν + Pi.single a 1 - Pi.single b 1 : Fin n → ℤ) c =
          ∑ c : Fin n, ((c : ℕ) : ℤ) * ν c + ((a : ℕ) : ℤ) - ((b : ℕ) : ℤ) := by
        intro ν
        simp only [Pi.add_apply, Pi.sub_apply, mul_sub, mul_add, Finset.sum_add_distrib,
          Finset.sum_sub_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, if_true]
      have hpos : ((b : ℕ) : ℤ) < ((a : ℕ) : ℤ) := by
        have := Fin.lt_def.1 hab
        omega
      rcases ih with ⟨t, ht⟩ | ⟨ν, hν, hyν⟩
      · refine ⟨lam + Pi.single a 1 - Pi.single b 1, ?_, ?_⟩
        · rw [hsum]
          linarith
        · rw [ht, map_smul]
          exact Submodule.smul_mem _ _ (hshift a b lam v hvl)
      · refine ⟨ν + Pi.single a 1 - Pi.single b 1, ?_, hshift a b ν _ hyν⟩
        rw [hsum]
        linarith
  obtain ⟨H, hHdef⟩ : ∃ H : Module.End (KK O) V, H = ∑ c : Fin n, ((c : ℕ) : KK O) • E c c := ⟨_, rfl⟩
  have hH : ∀ (ν : Fin n → ℤ) (y : V), y ∈ weightSp E ν →
      H y = ((∑ c : Fin n, ((c : ℕ) : ℤ) * ν c : ℤ) : KK O) • y := by
    intro ν y hy
    rw [hwt] at hy
    rw [hHdef, LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, hy, smul_smul]
    rw [← Finset.sum_smul]
    congr 1
    norm_cast
  obtain ⟨μ0, hμ0⟩ : ∃ μ0 : KK O, μ0 = ((∑ c : Fin n, ((c : ℕ) : ℤ) * lam c : ℤ) : KK O) := ⟨_, rfl⟩
  have hUle : U ≤ Submodule.span (KK O) {v} ⊔ ⨆ (j : KK O) (_ : j ≠ μ0), H.eigenspace j := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨u, hu, rfl⟩
    rcases hLw u hu with ⟨t, ht⟩ | ⟨ν, hν, hyν⟩
    · rw [ht]
      exact Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))
    · apply Submodule.mem_sup_right
      have hne : ((∑ c : Fin n, ((c : ℕ) : ℤ) * ν c : ℤ) : KK O) ≠ μ0 := by
        intro heq
        rw [hμ0] at heq
        have := Int.cast_injective heq
        linarith
      exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem hne
        ((Module.End.mem_eigenspace_iff).2 (hH ν _ hyν)))
  have hx' : x ∈ Submodule.span (KK O) {v} ⊔ ⨆ (j : KK O) (_ : j ≠ μ0), H.eigenspace j :=
    hUle (hUtop ▸ Submodule.mem_top)
  obtain ⟨y, hy, w, hw, hyw⟩ := Submodule.mem_sup.1 hx'
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
  refine ⟨c, ?_⟩
  have hw' : w = x - c • v := by
    rw [← hyw]
    abel
  have hin1 : w ∈ H.eigenspace μ0 := by
    rw [hw', Module.End.mem_eigenspace_iff, map_sub, map_smul, hH lam x hx, hH lam v hvl, ← hμ0, smul_sub, smul_comm c μ0 v]
  have h0 : w = 0 := (Submodule.disjoint_def.1 ((Module.End.eigenspaces_iSupIndep H) μ0)) w hin1 hw
  rw [h0] at hw'
  exact (sub_eq_zero.1 hw'.symm)
end Formalism.MainNotions.G.ColumnFamilies
