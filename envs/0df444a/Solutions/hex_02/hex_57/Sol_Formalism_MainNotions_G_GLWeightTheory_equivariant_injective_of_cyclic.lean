-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.equivariant_injective_of_cyclic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:16:37.04587+00:00
-- url     : https://prove2.me/submissions/c1c26572-d829-4e0e-aa60-35522d9fd3cd

import Definitions.hex_25.hex_0d.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_EquivariantKillsCyclicOfZero
import Definitions.hex_d8.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_EquivariantInjectiveOfCyclic
import Theorems.hex_8a.hex_2d.Thm_Formalism_MainNotions_G_GLWeightTheory_prodRepresentation_apply
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c0.hex_47.Thm_Formalism_MainNotions_G_GLWeightTheory_homRepresentation_apply
import Theorems.hex_43.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_restrictRepresentation_coe
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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


attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.prodRepresentation_apply

set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h2 : adm2 D) {n : ℕ} {K G V : Type} [Field K] [CharZero K]
    [AddCommGroup G] [Module K G] [FiniteDimensional K G] [AddCommGroup V] [Module K V]
    (EG : GLOps n K G) (hEG : IsGLRep EG) (E : GLOps n K V) (lam : Fin n → ℤ) (g0 : G) (hg0 : IsHWV EG lam g0)
    (hcyc : cyclicSubmodule EG g0 = ⊤) (F : G →ₗ[K] V) (hF : IsEquivariantMap EG E F) (hne : F g0 ≠ 0) :
    LinearMap.ker F = ⊥ := by
  classical
  have hEG0 := hEG
  obtain ⟨hcomm, -, -⟩ := hEG0
  obtain ⟨-, hg0w, hg0r⟩ := hg0
  have wt : ∀ (μ : Fin n → ℤ) (x : G), x ∈ weightSp EG μ ↔ ∀ a, EG a a x = ((μ a : ℤ) : K) • x := by
    intro μ x
    simp [weightSp, sub_eq_zero]
  have hlam := (wt lam g0).mp hg0w
  have comm : ∀ a b c d (y : G), EG c d (EG a b y) =
      EG a b (EG c d y) + ((if d = a then EG c b y else 0) - (if b = c then EG a d y else 0)) := by
    intro a b c d y
    have h' : EG c d (EG a b y) - EG a b (EG c d y) =
        (if d = a then EG c b y else 0) - (if b = c then EG a d y else 0) := by
      have h := LinearMap.congr_fun (hcomm c d a b) y
      split_ifs at h ⊢ <;> simpa using h
    exact sub_eq_iff_eq_add'.mp h'
  obtain ⟨L, hL⟩ : ∃ L : Submonoid (Module.End K G),
      L = Submonoid.closure {x | ∃ a b : Fin n, b < a ∧ x = EG a b} := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : Submodule K G, N = Submodule.span K {x | ∃ l ∈ L, x = l g0} := ⟨_, rfl⟩
  have lowL : ∀ a b : Fin n, b < a → EG a b ∈ L := fun a b h => by
    rw [hL]; exact Submonoid.subset_closure ⟨a, b, h, rfl⟩
  have gen_mem : ∀ l ∈ L, l g0 ∈ N := fun l hl => by
    rw [hN]; exact Submodule.subset_span ⟨l, hl, rfl⟩
  have g0N : g0 ∈ N := by simpa using gen_mem 1 L.one_mem
  have low_mem : ∀ a b : Fin n, b < a → N ≤ N.comap (EG a b) := by
    intro a b hab
    refine (le_of_eq hN).trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨l, hl, rfl⟩
    exact gen_mem _ (L.mul_mem (lowL a b hab) hl)
  have all_gen : ∀ l ∈ L, ∀ c d, EG c d (l g0) ∈ N := by
    intro l hl
    rw [hL] at hl
    induction hl using Submonoid.closure_induction_left with
    | one =>
      intro c d
      show EG c d g0 ∈ N
      rcases lt_trichotomy c d with h | h | h
      · rw [hg0r c d h]; exact N.zero_mem
      · rw [h, hlam d]; exact N.smul_mem _ g0N
      · exact gen_mem _ (lowL c d h)
    | mul_left s hs l _ ih =>
      obtain ⟨a, b, hab, rfl⟩ := hs
      intro c d
      show EG c d (EG a b (l g0)) ∈ N
      rw [comm a b c d (l g0)]
      refine N.add_mem (low_mem a b hab (ih c d)) (N.sub_mem ?_ ?_) <;>
        split_ifs <;> first | exact ih _ _ | exact N.zero_mem
  have all_mem : ∀ c d, ∀ x ∈ N, EG c d x ∈ N := by
    intro c d
    have hle : N ≤ N.comap (EG c d) := by
      refine (le_of_eq hN).trans (Submodule.span_le.mpr ?_)
      rintro _ ⟨l, hl, rfl⟩
      exact all_gen l hl c d
    exact fun x hx => hle hx
  have umonS : ∀ S : Submodule K G, (∀ a b, ∀ x ∈ S, EG a b x ∈ S) →
      ∀ u ∈ Umon EG, ∀ x ∈ S, u x ∈ S := by
    intro S hS u hu
    have hu' : u ∈ Submonoid.closure (Set.range fun ab : Fin n × Fin n => EG ab.1 ab.2) := hu
    clear hu
    induction hu' using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨⟨a, b⟩, rfl⟩ := hx
      exact fun y hy => hS a b y hy
    | one => exact fun y hy => hy
    | mul x y _ _ ihx ihy => exact fun z hz => ihx _ (ihy z hz)
  have cycle : ∀ S : Submodule K G, (∀ a b, ∀ x ∈ S, EG a b x ∈ S) → g0 ∈ S → S = ⊤ := by
    intro S hS hg
    rw [eq_top_iff, ← hcyc]
    unfold cyclicSubmodule
    rw [Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    exact umonS S hS u hu g0 hg
  have Ntop : N = ⊤ := cycle N all_mem g0N
  obtain ⟨H, hH⟩ : ∃ H : Module.End K G, H = ∑ c : Fin n, ((c : ℕ) : K) • EG c c := ⟨_, rfl⟩
  have hHapp : ∀ y, H y = ∑ c : Fin n, ((c : ℕ) : K) • EG c c y := by
    intro y
    rw [hH]
    simp
  obtain ⟨h0, hh0⟩ : ∃ h0 : K, h0 = ∑ c : Fin n, ((c : ℕ) : K) * ((lam c : ℤ) : K) := ⟨_, rfl⟩
  have Hg0 : H g0 = h0 • g0 := by
    rw [hHapp, hh0, Finset.sum_smul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hlam c, smul_smul]
  have Hstep : ∀ (a b : Fin n) (y : G) (t : K), H y = t • y →
      H (EG a b y) = (t + (((a : ℕ) : K) - ((b : ℕ) : K))) • EG a b y := by
    intro a b y t hy
    have e1 : ∑ c : Fin n, ((c : ℕ) : K) • EG a b (EG c c y) = EG a b (H y) := by
      rw [hHapp, map_sum]
      simp only [map_smul]
    have e2 : ∑ c : Fin n, ((c : ℕ) : K) • (if c = a then EG c b y else 0) =
        ((a : ℕ) : K) • EG a b y := by
      simp [smul_ite]
    have e3 : ∑ c : Fin n, ((c : ℕ) : K) • (if b = c then EG a c y else 0) =
        ((b : ℕ) : K) • EG a b y := by
      simp [smul_ite]
    rw [hHapp]
    simp only [comm a b, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, e1, e2, e3,
      hy, map_smul]
    rw [add_smul, sub_smul]
  have alt : ∀ l ∈ L, (∃ r : K, l g0 = r • g0) ∨
      ∃ k : ℕ, 0 < k ∧ H (l g0) = (h0 + (k : K)) • l g0 := by
    intro l hl
    rw [hL] at hl
    induction hl using Submonoid.closure_induction_left with
    | one => exact Or.inl ⟨1, by simp⟩
    | mul_left s hs l _ ih =>
      obtain ⟨a, b, hab, rfl⟩ := hs
      have hab' : (b : ℕ) < (a : ℕ) := hab
      have hcast : ((a : ℕ) : K) - ((b : ℕ) : K) = (((a : ℕ) - (b : ℕ) : ℕ) : K) := by
        rw [Nat.cast_sub hab'.le]
      right
      rcases ih with ⟨r, hr⟩ | ⟨k, hk0, hHk⟩
      · refine ⟨(a : ℕ) - (b : ℕ), by omega, ?_⟩
        show H (EG a b (l g0)) = _ • EG a b (l g0)
        rw [hr, map_smul, map_smul, Hstep a b g0 h0 Hg0, hcast]
        exact smul_comm _ _ _
      · refine ⟨k + ((a : ℕ) - (b : ℕ)), by omega, ?_⟩
        show H (EG a b (l g0)) = _ • EG a b (l g0)
        rw [Hstep a b _ _ hHk, hcast, Nat.cast_add, add_assoc]
  have key : ∀ w : G, H w = h0 • w → ∃ r : K, w = r • g0 := by
    intro w hw
    have hle : N ≤ Submodule.span K {g0} ⊔ ⨆ (μ : K) (_ : μ ≠ h0), Module.End.eigenspace H μ := by
      refine (le_of_eq hN).trans (Submodule.span_le.mpr ?_)
      rintro _ ⟨l, hl, rfl⟩
      rcases alt l hl with ⟨r, hr⟩ | ⟨k, hk, hHk⟩
      · rw [hr]
        exact Submodule.mem_sup_left (Submodule.smul_mem _ r (Submodule.mem_span_singleton_self g0))
      · refine Submodule.mem_sup_right (Submodule.mem_iSup_of_mem (h0 + (k : K))
          (Submodule.mem_iSup_of_mem ?_ ?_))
        · intro h
          have : k = 0 := by simpa using h
          omega
        · exact Module.End.mem_eigenspace_iff.mpr hHk
    have hwN : w ∈ N := by rw [Ntop]; exact Submodule.mem_top
    obtain ⟨x, hx, z, hz, rfl⟩ := Submodule.mem_sup.mp (hle hwN)
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
    have hz0 : z ∈ Module.End.eigenspace H h0 := by
      rw [Module.End.mem_eigenspace_iff]
      rw [map_add, map_smul, Hg0, smul_add, smul_comm h0 r g0] at hw
      exact add_left_cancel hw
    have hz' : z = 0 := (Submodule.mem_bot K).mp
      ((Module.End.eigenspaces_iSupIndep H h0).le_bot (Submodule.mem_inf.mpr ⟨hz0, hz⟩))
    exact ⟨r, by rw [hz', add_zero]⟩
  have hWs : ∀ a b, ∀ x ∈ LinearMap.ker F, EG a b x ∈ LinearMap.ker F := by
    intro a b x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [hF a b x, hx, map_zero]
  obtain ⟨W', hC, hW's⟩ := h2 K G n EG hEG (LinearMap.ker F) hWs
  have Hmem : ∀ S : Submodule K G, (∀ a b, ∀ x ∈ S, EG a b x ∈ S) → ∀ x ∈ S, H x ∈ S := by
    intro S hS x hx
    rw [hHapp]
    exact S.sum_mem fun c _ => S.smul_mem _ (hS c c x hx)
  have hg : g0 ∈ LinearMap.ker F ⊔ W' := by rw [hC.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨w, hw, w', hw', hsum⟩ := Submodule.mem_sup.mp hg
  have hHw : H w = h0 • w := by
    have e : H w - h0 • w = h0 • w' - H w' := by
      have h := congrArg H hsum
      rw [map_add, Hg0, ← hsum, smul_add] at h
      rw [sub_eq_sub_iff_add_eq_add, h, add_comm]
    have h1 : H w - h0 • w ∈ LinearMap.ker F := sub_mem (Hmem _ hWs w hw) (Submodule.smul_mem _ _ hw)
    have h2' : H w - h0 • w ∈ W' := by
      rw [e]
      exact sub_mem (Submodule.smul_mem _ _ hw') (Hmem _ hW's w' hw')
    exact sub_eq_zero.mp ((Submodule.mem_bot K).mp (hC.disjoint.le_bot (Submodule.mem_inf.mpr ⟨h1, h2'⟩)))
  obtain ⟨r, hr⟩ := key w hHw
  have hr0 : r = 0 := by
    have hFw : F w = 0 := LinearMap.mem_ker.mp hw
    rw [hr, map_smul] at hFw
    exact (smul_eq_zero.mp hFw).resolve_right hne
  have hg0W' : g0 ∈ W' := by
    rw [← hsum, hr, hr0, zero_smul, zero_add]
    exact hw'
  have hbot := hC.inf_eq_bot
  rwa [cycle W' hW's hg0W', inf_top_eq] at hbot
end Formalism.MainNotions.G.GLWeightTheory
