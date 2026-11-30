-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.LemK.exists_kIrreducible_highestWeight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:14:18.925127+00:00
-- url     : https://prove2.me/submissions/af7220e2-3723-43a7-9629-65ab4ce8f172

import Definitions.hex_b0.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_QuotientHighestWeightTensorStandard
import Definitions.hex_04.hex_da.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_SchPhiOneApply
import Mathlib
import Definitions.hex_c9.hex_ec.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_PartialSumRootNonneg
import Theorems.hex_d0.hex_96.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_exists_minimal_kStable
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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


section
noncomputable section
open Finset
namespace ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
section Wt
end Wt
section Dom
end Dom
section Irr
private theorem k3a_joint_lemma {N : Type*} [AddCommGroup N] [Module ℂ N] (T : Fin n → Module.End ℂ N)
    (hc : ∀ i j x, T i (T j x) = T j (T i x)) (s : Finset (Fin n)) :
    ∀ U : Submodule ℂ N, FiniteDimensional ℂ U → (∀ i, ∀ u ∈ U, T i u ∈ U) → U ≠ ⊥ →
      ∃ u ∈ U, u ≠ 0 ∧ ∀ i ∈ s, ∃ l : ℂ, T i u = l • u := by
  classical
  refine Finset.induction_on s ?_ ?_
  · intro U _ _ hne
    obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨u, hu, hu0, fun i hi => by simp at hi⟩
  · intro j s _ ih U hfd hst hne
    haveI := hfd
    haveI : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hne
    obtain ⟨l, hl⟩ := Module.End.exists_eigenvalue ((T j).restrict (hst j))
    obtain ⟨v, hv⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hl
    obtain ⟨hvm, hvne⟩ := Module.End.hasEigenvector_iff.mp hv
    have hv1 := Module.End.mem_eigenspace_iff.mp hvm
    have hTv : T j (v : N) = l • (v : N) := by
      have h := congrArg Subtype.val hv1
      simpa [LinearMap.restrict_apply] using h
    have hv0 : (v : N) ≠ 0 := fun h => hvne (Subtype.ext h)
    have memU : ∀ x, x ∈ U ⊓ LinearMap.ker (T j - l • (1 : Module.End ℂ N)) ↔ x ∈ U ∧ T j x = l • x := by
      intro x
      simp [Submodule.mem_inf, LinearMap.mem_ker, sub_eq_zero]
    have hUne : U ⊓ LinearMap.ker (T j - l • (1 : Module.End ℂ N)) ≠ ⊥ := by
      intro h
      have hm : (v : N) ∈ U ⊓ LinearMap.ker (T j - l • (1 : Module.End ℂ N)) := (memU _).mpr ⟨v.2, hTv⟩
      rw [h, Submodule.mem_bot] at hm
      exact hv0 hm
    have hUst : ∀ i, ∀ u ∈ U ⊓ LinearMap.ker (T j - l • (1 : Module.End ℂ N)),
        T i u ∈ U ⊓ LinearMap.ker (T j - l • (1 : Module.End ℂ N)) := by
      intro i u hu
      rw [memU] at hu ⊢
      refine ⟨hst i u hu.1, ?_⟩
      rw [hc j i, hu.2, map_smul]
    haveI : FiniteDimensional ℂ (U ⊓ LinearMap.ker (T j - l • (1 : Module.End ℂ N)) : Submodule ℂ N) :=
      Submodule.finiteDimensional_of_le inf_le_left
    obtain ⟨u, hu, hu0, hall⟩ := ih _ inferInstance hUst hUne
    rw [memU] at hu
    refine ⟨u, hu.1, hu0, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ⟨l, hu.2⟩
    · exact hall i hi
end Irr
section Lift
variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] {ε : Fin n → Bool}
  {E : Fin n → Fin n → Module.End ℂ D}
end Lift
section Lift2
variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] {ε : Fin n → Bool}
  {E : Fin n → Fin n → Module.End ℂ D}
end Lift2
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK
end
end

set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.LemK
theorem _root_.solution {N : Type*} [NormedAddCommGroup N] [InnerProductSpace ℂ N]
    {ε : Fin n → Bool} {A : Fin n → Fin n → Module.End ℂ N} (hA : IsGlRep A) (hU : IsKUnitary ε A)
    {S : Submodule ℂ N} (hfd : FiniteDimensional ℂ S) (hS : IsKStableSub ε A S) (hne : S ≠ ⊥) :
    ∃ W ≤ S, ∃ ν : Fin n → ℝ, IsKIrrHW ε A ν W := by
  classical
  obtain ⟨W, hWS, hW0, hWst, hWmin⟩ := exists_minimal_kStable hfd hS hne
  haveI hWfd : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le hWS
  haveI : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW0
  obtain ⟨H, hH⟩ : ∃ H : Module.End ℂ N, ∀ x, H x = ∑ c : Fin n, ((n : ℂ) - ((c : ℕ) : ℂ)) • A c c x :=
    ⟨∑ c : Fin n, ((n : ℂ) - ((c : ℕ) : ℂ)) • A c c, fun x => by simp⟩
  have hcomm1 : ∀ a b c x, A c c (A a b x) - A a b (A c c x) =
      (if c = a then A a b x else 0) - (if c = b then A a b x else 0) := by
    intro a b c x
    have h := LinearMap.congr_fun (hA c c a b) x
    simp only [LinearMap.sub_apply, Module.End.mul_apply] at h
    rw [h]
    by_cases h1 : c = a <;> by_cases h2 : c = b
    · subst h1; subst h2; simp
    · subst h1; simp [h2, Ne.symm h2]
    · subst h2; simp [h1, Ne.symm h1]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]
  have hHr : ∀ a b x, H (A a b x) = A a b (H x) + (((b : ℕ) : ℂ) - ((a : ℕ) : ℂ)) • A a b x := by
    intro a b x
    rw [← sub_eq_iff_eq_add', hH, hH, map_sum, ← Finset.sum_sub_distrib]
    simp only [map_smul, ← smul_sub, hcomm1]
    simp only [smul_sub, smul_ite, smul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← sub_smul]
    congr 1
    ring
  have hcomm : ∀ i j x, A i i (A j j x) = A j j (A i i x) := by
    intro i j x
    have h := hcomm1 j j i x
    rw [sub_eq_iff_eq_add] at h
    rw [h]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hHW : ∀ x ∈ W, H x ∈ W := by
    intro x hx
    rw [hH]
    exact W.sum_mem fun c _ => W.smul_mem _ (hWst c c rfl x hx)
  have hfin := Module.End.finite_hasEigenvalue (H.restrict hHW)
  obtain ⟨μ0, hμ0⟩ := Module.End.exists_eigenvalue (H.restrict hHW)
  obtain ⟨μ, hμ, hmax⟩ := Set.exists_max_image _ (fun z : ℂ => z.re) hfin ⟨μ0, hμ0⟩
  have hbound : ∀ y ∈ W, y ≠ 0 → ∀ z : ℂ, H y = z • y → z.re ≤ μ.re := by
    intro y hy hy0 z hz
    refine hmax z ?_
    show Module.End.HasEigenvalue (H.restrict hHW) z
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := ⟨y, hy⟩) ?_
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
    refine ⟨?_, ?_⟩
    · ext
      simp [LinearMap.restrict_apply, hz]
    · intro h
      apply hy0
      simpa using congrArg Subtype.val h
  have hkill : ∀ u, u ∈ W → H u = μ • u → ∀ a b, a < b → ε a = ε b → A a b u = 0 := by
    intro u huW hHu a b hab he
    by_contra hne'
    have h1 : H (A a b u) = (μ + (((b : ℕ) : ℂ) - ((a : ℕ) : ℂ))) • A a b u := by
      rw [hHr a b u, hHu, map_smul, add_smul]
    have h2 := hbound _ (hWst a b he u huW) hne' _ h1
    have h3 : ((a : ℕ) : ℝ) < ((b : ℕ) : ℝ) := by exact_mod_cast (show (a : ℕ) < b from hab)
    simp only [Complex.add_re, Complex.sub_re, Complex.natCast_re] at h2
    linarith
  obtain ⟨v, hv⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hμ
  obtain ⟨hvm, hvne⟩ := Module.End.hasEigenvector_iff.mp hv
  have hv1 := Module.End.mem_eigenspace_iff.mp hvm
  have hHv : H (v : N) = μ • (v : N) := by
    have h := congrArg Subtype.val hv1
    simpa [LinearMap.restrict_apply] using h
  have hv0 : (v : N) ≠ 0 := fun h => hvne (Subtype.ext h)
  have memU : ∀ x, x ∈ W ⊓ LinearMap.ker (H - μ • (1 : Module.End ℂ N)) ↔ x ∈ W ∧ H x = μ • x := by
    intro x
    simp [Submodule.mem_inf, LinearMap.mem_ker, sub_eq_zero]
  have hUne : W ⊓ LinearMap.ker (H - μ • (1 : Module.End ℂ N)) ≠ ⊥ := by
    intro h
    have hm : (v : N) ∈ W ⊓ LinearMap.ker (H - μ • (1 : Module.End ℂ N)) := (memU _).mpr ⟨v.2, hHv⟩
    rw [h, Submodule.mem_bot] at hm
    exact hv0 hm
  have hUst : ∀ c, ∀ u ∈ W ⊓ LinearMap.ker (H - μ • (1 : Module.End ℂ N)),
      A c c u ∈ W ⊓ LinearMap.ker (H - μ • (1 : Module.End ℂ N)) := by
    intro c u hu
    rw [memU] at hu ⊢
    refine ⟨hWst c c rfl u hu.1, ?_⟩
    rw [hHr c c u, hu.2, map_smul, sub_self, zero_smul, add_zero]
  haveI : FiniteDimensional ℂ (W ⊓ LinearMap.ker (H - μ • (1 : Module.End ℂ N)) : Submodule ℂ N) :=
    Submodule.finiteDimensional_of_le inf_le_left
  obtain ⟨u, hu, hu0, hall⟩ := k3a_joint_lemma (fun c => A c c) hcomm univ _ inferInstance hUst hUne
  rw [memU] at hu
  choose l hl using fun c => hall c (Finset.mem_univ c)
  have hl' : ∀ c, A c c u = l c • u := fun c => hl c
  have hreal : ∀ c, (((l c).re : ℝ) : ℂ) = l c := by
    intro c
    have h1 := hU c c rfl u u
    rw [hl' c, inner_smul_left, inner_smul_right] at h1
    have hne2 : inner ℂ u u ≠ 0 := inner_self_ne_zero.mpr hu0
    exact Complex.conj_eq_iff_re.mp (mul_right_cancel₀ hne2 h1)
  refine ⟨W, hWS, fun c => (l c).re, hWfd, hWst, hWmin, u, hu.1, hu0, fun a => ?_,
    fun a b hab he => hkill u hu.1 hu.2 a b hab he⟩
  rw [hreal a]
  exact hl' a
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK
