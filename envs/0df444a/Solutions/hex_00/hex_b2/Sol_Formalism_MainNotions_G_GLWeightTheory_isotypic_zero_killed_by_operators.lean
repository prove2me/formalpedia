-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.isotypic_zero_killed_by_operators
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:04:09.343394+00:00
-- url     : https://prove2.me/submissions/405ea095-4794-4ff4-a14b-6026f278b042

import Definitions.hex_6f.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_HomLatticeDividedPowerStable
import Definitions.hex_73.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_InvariantProjectionRangeTrivial
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c0.hex_47.Thm_Formalism_MainNotions_G_GLWeightTheory_homRepresentation_apply
import Theorems.hex_95.hex_3d.Thm_Formalism_MainNotions_G_GLWeightTheory_mem_weightSp_iff_diagonal_apply
import Theorems.hex_43.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_restrictRepresentation_coe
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
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.homRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restrictRepresentation_coe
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


section
noncomputable section
open Finset
namespace Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
section
variable {n : ℕ} {K V V' : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
end
private theorem E_apply_eq_zero_of_isHWV_zero {n : ℕ} {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (E : GLOps n K V) (hE : IsGLRep E) (v : V) (hv : IsHWV E 0 v) (a b : Fin n) :
    E a b v = 0 := by
  obtain ⟨hv0, hvw, hvh⟩ := hv
  have hvw' : ∀ c, E c c v = 0 := fun c => by rw [(mem_weightSp_iff_diagonal_apply E 0 v).mp hvw c]; simp
  rcases lt_trichotomy a b with hab | rfl | hab
  · exact hvh a b hab
  · exact hvw' a
  have hne : a ≠ b := ne_of_gt hab
  have r1 : ∀ y, E b a (E a b y) = E a b (E b a y) + (E b b y - E a a y) := by
    intro y
    have h1 := congrArg (fun F : Module.End K V => F y) (hE.1 b a a b)
    simp only [LinearMap.sub_apply, Module.End.mul_apply, if_true] at h1
    rw [← h1]
    abel
  have r2 : ∀ y, E b b (E a b y) = E a b (E b b y) - E a b y := by
    intro y
    have h1 := congrArg (fun F : Module.End K V => F y) (hE.1 b b a b)
    simp only [LinearMap.sub_apply, Module.End.mul_apply, if_true, if_neg hne.symm, zero_sub,
      LinearMap.neg_apply] at h1
    rw [sub_eq_iff_eq_add] at h1
    rw [h1]
    abel
  have r3 : ∀ y, E a a (E a b y) = E a b (E a a y) + E a b y := by
    intro y
    have h1 := congrArg (fun F : Module.End K V => F y) (hE.1 a a a b)
    simp only [LinearMap.sub_apply, Module.End.mul_apply, if_true, if_neg hne.symm, sub_zero] at h1
    rw [sub_eq_iff_eq_add] at h1
    rw [h1]
    abel
  have hpow : ∀ (k : ℕ) (y : V), (E a b ^ (k + 1)) y = E a b ((E a b ^ k) y) := fun k y => by
    rw [pow_succ']
    rfl
  have H : ∀ k : ℕ, E b b ((E a b ^ k) v) - E a a ((E a b ^ k) v) = (-(2 * (k : K))) • (E a b ^ k) v := by
    intro k
    induction k with
    | zero => simp [hvw']
    | succ k ih =>
      rw [hpow, r2, r3]
      have e1 : E a b (E b b ((E a b ^ k) v)) - E a b ((E a b ^ k) v) -
          (E a b (E a a ((E a b ^ k) v)) + E a b ((E a b ^ k) v)) =
          E a b (E b b ((E a b ^ k) v) - E a a ((E a b ^ k) v)) - (2 : K) • E a b ((E a b ^ k) v) := by
        rw [map_sub, two_smul]
        abel
      rw [e1, ih, map_smul, ← sub_smul]
      congr 1
      push_cast
      ring
  have Ek : ∀ k : ℕ, E b a ((E a b ^ (k + 1)) v) = (-(((k : K) + 1) * k)) • (E a b ^ k) v := by
    intro k
    induction k with
    | zero =>
      rw [hpow, r1]
      simp [hvh b a hab, hvw']
    | succ k ih =>
      rw [hpow (k + 1), r1, ih, H (k + 1), map_smul, ← hpow k, ← add_smul]
      congr 1
      push_cast
      ring
  by_contra hfv
  have hall : ∀ k, (E a b ^ k) v ≠ 0 := by
    intro k
    induction k with
    | zero => simpa using hv0
    | succ k ih =>
      intro h0
      cases k with
      | zero =>
        apply hfv
        simpa using h0
      | succ m =>
        have h1 := Ek (m + 1)
        rw [h0, map_zero] at h1
        have hc : (-((((m + 1 : ℕ) : K) + 1) * ((m + 1 : ℕ) : K))) ≠ 0 := by
          have h2 : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
          have h3 : ((m + 1 : ℕ) : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m + 1)
          exact neg_ne_zero.mpr (mul_ne_zero h3 h2)
        exact ih ((smul_eq_zero.mp h1.symm).resolve_left hc)
  have heig : ∀ k : ℕ, (E b b - E a a).HasEigenvector (-(2 * (k : K))) ((E a b ^ k) v) := by
    intro k
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff, LinearMap.sub_apply]
    exact ⟨H k, hall k⟩
  have hinj : Function.Injective (fun k : ℕ => -(2 * (k : K))) := by
    intro k j hkj
    simpa using hkj
  have hli := Module.End.eigenvectors_linearIndependent' (E b b - E a a) (fun k : ℕ => -(2 * (k : K))) hinj
    (fun k => (E a b ^ k) v) heig
  have := hli.finite
  exact not_finite ℕ
end Formalism.MainNotions.G.GLWeightTheory
end
end

set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution {n : ℕ} {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (E : GLOps n K V) (hE : IsGLRep E) (x : V) (hx : x ∈ isoSub E 0) (a b : Fin n) : E a b x = 0 :=  by
  have hle : isoSub E 0 ≤ LinearMap.ker (E a b) := by
    unfold isoSub
    rw [Submodule.span_le]
    rintro y ⟨u, hu, v, hv, rfl⟩
    have hP : u v = v ∨ u v = 0 := by
      have hu' : u ∈ Submonoid.closure (Set.range fun ab : Fin n × Fin n => E ab.1 ab.2) := hu
      clear hu
      induction hu' using Submonoid.closure_induction with
      | mem y hy =>
        obtain ⟨⟨c, d⟩, rfl⟩ := hy
        exact Or.inr (E_apply_eq_zero_of_isHWV_zero E hE v hv c d)
      | one => exact Or.inl rfl
      | mul y z _ _ hy hz =>
        rcases hz with hz | hz
        · show y (z v) = v ∨ y (z v) = 0
          rw [hz]
          exact hy
        · right
          show y (z v) = 0
          rw [hz, map_zero]
    simp only [SetLike.mem_coe, LinearMap.mem_ker]
    rcases hP with h | h <;> rw [h]
    · exact E_apply_eq_zero_of_isHWV_zero E hE v hv a b
    · exact map_zero _
  exact hle hx
end Formalism.MainNotions.G.GLWeightTheory
