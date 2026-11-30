-- Prove2me | Definitions.hex_0e.hex_12.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_Tensor
-- name    : Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_Tensor
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T11:52:14.109757+00:00
-- url     : https://prove2.me/theorems/0e128103-27d2-5311-9311-70cee9443efd
-- title:
--   Tensor
-- statement:
--   Definitions and structural lemmas for Tensor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/Tensor.lean

import Definitions.hex_fc.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FactorsLEOfIndex
import Definitions.hex_e3.hex_0e.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FinrankTensor
import Definitions.hex_dc.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_InvariantSectionsTransportGL
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
namespace Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems Formalism.GradedWeylDivisibility MvPolynomial
theorem tn_const {A : Type} [CommRing A] (r n : ℕ) (f : MvPolynomial (Fin r × Fin n) A)
    (hf : f ∈ dualWeyl A r n 0) : f = C (coeff 0 f) := by
  have hf' := (Submodule.mem_inf.mp hf).1
  rw [mem_weightedHomogeneousSubmodule] at hf'
  have hw : ∀ v : Fin r × Fin n, colW r n v ≠ 0 := by
    intro v h
    have := congrFun h v.2
    simp [colW] at this
  simpa using (weightedHomogeneousComponent_eq_self hf').symm.trans
    (weightedHomogeneousComponent_zero f hw)
theorem tn_C_mem {A : Type} [CommRing A] (r n : ℕ) (c : A) : (C c : MvPolynomial (Fin r × Fin n) A) ∈ dualWeyl A r n 0 := by
  refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
  · rw [mem_weightedHomogeneousSubmodule]
    exact isWeightedHomogeneous_C _ _
  · simp only [Submodule.mem_iInf]
    intro l j _
    simp [colAddGen, LinearMap.mem_ker]
theorem tn_nuOf_zero (m : ℕ) : nuOf (0 : Fin (m + 1) → ℤ) = 0 := by
  funext t
  simp [nuOf]
theorem tn_mul {A Kf : Type} [CommRing A] [Field Kf] [Algebra A Kf] {S : Type} [Fintype S] {k n : ℕ}
    (M M1 M2 : S → Submodule A (MvPolynomial (Fin k × Fin n) Kf))
    (ha : ∀ s, ∀ F ∈ M1 s, ∀ r ∈ M2 s, F * r ∈ M s)
    (hb : ∀ s, ∀ G ∈ M s, ∃ F ∈ M1 s, ∃ r ∈ M2 s, G = F * r) :
    tensorLat A Kf M = tensorLat A Kf M1 * tensorLat A Kf M2 := by
  unfold tensorLat
  rw [Submodule.span_mul_span]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro P ⟨G, hG, rfl⟩
    choose F hF r hr hGe using fun s => hb s (G s) (hG s)
    apply Submodule.subset_span
    refine ⟨∏ s, blockEmb Kf s (F s), ⟨F, hF, rfl⟩, ∏ s, blockEmb Kf s (r s), ⟨r, hr, rfl⟩, ?_⟩
    simp only [hGe, map_mul, Finset.prod_mul_distrib]
  · rw [Submodule.span_le]
    rintro P ⟨a, ⟨F, hF, rfl⟩, b, ⟨r, hr, rfl⟩, rfl⟩
    apply Submodule.subset_span
    exact ⟨fun s => F s * r s, fun s => ha s _ (hF s) _ (hr s), by simp only [map_mul, Finset.prod_mul_distrib]⟩
theorem tn_top {n' m : ℕ} (TT : Finset (Fin n')) (lam0 : Fin n' → Fin (m + 1) → ℤ) (s : Fin n') :
    (s ∈ TT → lamAt (topW TT lam0) s = lamAt lam0 s ∧ lamAt (othW TT lam0) s = 0) ∧
    (s ∉ TT → lamAt (topW TT lam0) s = 0 ∧ lamAt (othW TT lam0) s = lamAt lam0 s) := by
  by_cases hs : s ∈ TT
  · simp [lamAt, topW, othW, hs, Pi.zero_def]
  · simp [lamAt, topW, othW, hs, Pi.zero_def]
theorem tn_smulC {A Kf : Type} [CommRing A] [Field Kf] [Algebra A Kf] {σ : Type} (c : A) (F : MvPolynomial σ Kf) :
    C (algebraMap A Kf c) * F = c • F := by
  rw [Algebra.smul_def, MvPolynomial.algebraMap_apply]
theorem tn_family {A Kf : Type} [CommRing A] [Field Kf] [Algebra A Kf] {n' m : ℕ} (TT : Finset (Fin n'))
    (lam0 : Fin n' → Fin (m + 1) → ℤ)
    (H : Fin n' → (Fin (m + 1) → ℤ) → Submodule A (MvPolynomial (Fin (m + 1) × Fin (m + 1)) Kf))
    (hZ : ∀ s F, F ∈ H s 0 ↔ ∃ c : A, F = C (algebraMap A Kf c)) :
    tensorLat A Kf (fun s => H s (lamAt lam0 s)) =
      tensorLat A Kf (fun s => H s (lamAt (topW TT lam0) s)) * tensorLat A Kf (fun s => H s (lamAt (othW TT lam0) s)) := by
  apply tn_mul
  · intro s F hF r hr
    by_cases hs : s ∈ TT
    · rw [((tn_top TT lam0 s).1 hs).1] at hF
      rw [((tn_top TT lam0 s).1 hs).2, hZ] at hr
      obtain ⟨c, rfl⟩ := hr
      rw [mul_comm, tn_smulC]
      exact Submodule.smul_mem _ c hF
    · rw [((tn_top TT lam0 s).2 hs).1, hZ] at hF
      rw [((tn_top TT lam0 s).2 hs).2] at hr
      obtain ⟨c, rfl⟩ := hF
      rw [tn_smulC]
      exact Submodule.smul_mem _ c hr
  · intro s G hG
    by_cases hs : s ∈ TT
    · refine ⟨G, ?_, C (algebraMap A Kf 1), ?_, ?_⟩
      · rw [((tn_top TT lam0 s).1 hs).1]
        exact hG
      · rw [((tn_top TT lam0 s).1 hs).2, hZ]
        exact ⟨1, rfl⟩
      · simp
    · refine ⟨C (algebraMap A Kf 1), ?_, G, ?_, ?_⟩
      · rw [((tn_top TT lam0 s).2 hs).1, hZ]
        exact ⟨1, rfl⟩
      · rw [((tn_top TT lam0 s).2 hs).2]
        exact hG
      · simp
theorem tn_Vsp {Kf : Type} [Field Kf] {n' m : ℕ} (TT : Finset (Fin n')) (lam0 : Fin n' → Fin (m + 1) → ℤ) :
    Vsp Kf lam0 = Vsp Kf (topW TT lam0) * Vsp Kf (othW TT lam0) := by
  refine tn_family TT lam0 (fun _ lam => if Antitone lam then dualWeyl Kf (m + 1) (m + 1) (nuOf lam) else ⊥)
    fun s F => ?_
  have hanti : Antitone (0 : Fin (m + 1) → ℤ) := fun _ _ _ => le_rfl
  simp only [if_pos hanti, tn_nuOf_zero]
  constructor
  · intro hF
    exact ⟨_, tn_const _ _ F hF⟩
  · rintro ⟨c, rfl⟩
    exact tn_C_mem _ _ _
section Mu
variable {Kf : Type} [Field Kf] {n' m : ℕ} (TT : Finset (Fin n')) (lam0 : Fin n' → Fin (m + 1) → ℤ)
def tnMu : Vsp Kf (topW TT lam0) →ₗ[Kf] Vsp Kf (othW TT lam0) →ₗ[Kf] Vsp Kf lam0 :=
  LinearMap.mk₂ Kf (fun F r => ⟨F.1 * r.1, by rw [tn_Vsp TT lam0]; exact Submodule.mul_mem_mul F.2 r.2⟩)
    (fun F F' r => Subtype.ext (add_mul _ _ _))
    (fun c F r => Subtype.ext (smul_mul_assoc _ _ _))
    (fun F r r' => Subtype.ext (mul_add _ _ _))
    (fun c F r => Subtype.ext (mul_smul_comm _ _ _))
variable {O : Type} [CommRing O] [Algebra O Kf]
end Mu
section Nu
open TensorProduct
variable {Kf : Type} [Field Kf] {n' m : ℕ} (TT : Finset (Fin n'))
open Classical in

def tnDelta : MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf →ₐ[Kf]
    MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf ⊗[Kf] MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf :=
  aeval fun v => if v.1 ∈ TT then (X v) ⊗ₜ 1 else 1 ⊗ₜ (X v)
end Nu
def RestLeLat : Prop :=
  ∀ (p n' : ℕ) (R : RS p n') (m : ℕ) (e : Edge R.W R.Qq (m + 1)), IsEdge p n' 1 e →
    ∀ s : ℕ, IsLattice R.O (LeAt p R.ι R.σ R.w s e)
end Formalism.MainNotions.flipOneThree.Pf
end


