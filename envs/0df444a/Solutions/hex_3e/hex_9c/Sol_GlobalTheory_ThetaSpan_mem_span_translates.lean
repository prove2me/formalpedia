-- Prove2me | solution 1 for GlobalTheory.ThetaSpan.mem_span_translates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:44:27.117703+00:00
-- url     : https://prove2.me/submissions/6458fdd7-6f0a-41bf-b128-c6771fee5bfd

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_93.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslationIntertwinerUnitary
import Definitions.hex_06.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AdmissibleCharactersExist
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_c6.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpanRationalTranslatesVacuum
import Theorems.hex_8c.hex_61.Thm_GlobalTheory_ThetaSpan_sum_translate
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_3c.hex_d6.Thm_GlobalTheory_TripleIntertwiner_rep_mem
import Theorems.hex_58.hex_2e.Thm_GlobalTheory_TripleIntertwiner_rep_mk
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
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
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.ThetaSpan
open GlobalTheory.TripleIntertwiner
variable {V : Type*} [AddCommGroup V] {F : Type} [AddCommGroup F] [Module ℂ F]
variable {W : V → F →ₗ[ℂ] F} {c : V → V → ℂ}
namespace GlobalTheory.ThetaSpan
theorem _root_.solution (H : (∀ x y f, W x (W y f) = c x y • W (x + y) f) ∧
      (∀ x x' y, c (x + x') y = c x y * c x' y) ∧ (∀ x y y', c x (y + y') = c x y * c x y') ∧
      ∀ x y, c x y ≠ 0) (W0 : ∀ f, W 0 f = f)
    {A : AddSubgroup V} (m : ℕ) (s : V →+ V) (hs : ∀ v, m • s v = v) (hs' : ∀ v, s (m • v) = v)
    [Fintype (A ⧸ (subLa m A).addSubgroupOf A)] (cA : ∀ x ∈ A, ∀ y ∈ A, c x y = 1)
    (hsd : ∀ v, (∀ x ∈ A, c x v = c v x) → v ∈ A)
    (P : Submodule ℂ F) (hP : ∀ x, ∀ f ∈ P, W x f ∈ P) (e : F)
    (line : ∀ g ∈ P, (∀ x ∈ A, W x g = g) → ∃ t : ℂ, g = t • e)
    (f : F) (hfP : f ∈ P) (hf : ∀ x ∈ A, W (m • x) f = f) :
    f ∈ Submodule.span ℂ {g | ∃ a ∈ A, g = W (s a) e} := by
  obtain ⟨H1, H2, H3, H4⟩ := H
  have c0 : ∀ y, c 0 y = 1 := fun y => by
    have := H2 0 0 y
    rw [add_zero] at this
    exact (mul_eq_left₀ (H4 0 y)).1 this.symm
  have c0' : ∀ y, c y 0 = 1 := fun y => by
    have := H3 y 0 0
    rw [add_zero] at this
    exact (mul_eq_left₀ (H4 y 0)).1 this.symm
  have cm : ∀ (k : ℕ) x y, c (k • x) y = c x (k • y) := by
    intro k x y
    induction k with
    | zero => rw [zero_smul, zero_smul, c0, c0']
    | succ k ih => rw [succ_nsmul, succ_nsmul, H2, H3, ih]
  have cs : ∀ x y, c (s x) y = c x (s y) := fun x y => by
    conv_lhs => rw [← hs y, ← cm, hs]
  have comm : ∀ x y g, W x (W y g) = (c x y / c y x) • W y (W x g) := by
    intro x y g
    rw [H1, H1, smul_smul, div_mul_cancel₀ _ (H4 _ _), add_comm]
  have hA0 : ∀ l ∈ subLa m A, ∃ x ∈ A, l = m • x := by
    rintro l ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
  let G : V → F := fun a => ∑ q : A ⧸ (subLa m A).addSubgroupOf A, W (rep q) (W (s (-a)) f)
  have hG : ∀ a ∈ A, ∃ t : ℂ, G a = t • e := by
    intro a ha
    refine line _ (P.sum_mem fun q _ => hP _ _ (hP _ _ hfP)) fun x hx => ?_
    have := sum_translate (A₀ := subLa m A) (fun y => W y (W (s (-a)) f)) (fun y hy l hl hl' => by
      obtain ⟨b, hb, rfl⟩ := hA0 l hl'
      have h1 : W (m • b) (W (s (-a)) f) = W (s (-a)) f := by
        rw [comm, hf b hb, cm, ← cm m (s _), hs, cA _ hb _ (neg_mem ha), cA _ (neg_mem ha) _ hb]; simp
      have h2 := H1 y (m • b) (W (s (-a)) f)
      rw [h1, cA _ hy _ hl, one_smul] at h2
      exact h2.symm) hx
    simp only [G, map_sum]
    rw [← this]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [H1, cA _ hx _ (rep_mem q), one_smul]
  have hWG : ∀ a, (c (s a) (s (-a)))⁻¹ • W (s a) (G a) =
      ∑ q : A ⧸ (subLa m A).addSubgroupOf A, (c a (s (rep q)) / c (s (rep q)) a) • W (rep q) f := by
    intro a
    simp only [G, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [comm, H1 (s a), ← map_add, add_neg_cancel, map_zero, W0, map_smul, smul_smul, smul_smul, cs a (rep q),
      ← cs (rep q) a]
    congr 1
    have := H4 (s a) (s (-a))
    field_simp
  have hχ : ∀ q : A ⧸ (subLa m A).addSubgroupOf A,
      (∑ u : A ⧸ (subLa m A).addSubgroupOf A, c (rep u) (s (rep q)) / c (s (rep q)) (rep u)) • W (rep q) f =
        if q = 0 then (Fintype.card (A ⧸ (subLa m A).addSubgroupOf A) : ℂ) • f else 0 := by
    intro q
    split_ifs with h
    · obtain ⟨l, -, hl, h3⟩ := rep_mk (B := subLa m A) (0 : A)
      obtain ⟨b, hb, rfl⟩ := hA0 l hl
      have h4 : rep q = m • b := by rw [h]; simpa using h3
      have h5 : s (rep q) = b := by rw [h4, hs']
      rw [h5, h4, hf b hb, Finset.sum_congr rfl (g := fun _ => (1 : ℂ)) fun u _ => by
        rw [cA _ hb _ (rep_mem u), cA _ (rep_mem u) _ hb, div_one]]
      simp
    · have hv : s (rep q) ∉ A := by
        intro hv
        apply h
        rw [← QuotientAddGroup.out_eq' q, QuotientAddGroup.eq_zero_iff]
        exact ⟨_, hv, hs _⟩
      obtain ⟨x₀, hx₀, hne⟩ : ∃ x ∈ A, c x (s (rep q)) ≠ c (s (rep q)) x := by
        by_contra hh
        push_neg at hh
        exact hv (hsd _ hh)
      have := sum_translate (A₀ := subLa m A) (fun y => c y (s (rep q)) / c (s (rep q)) y) (fun y hy l hl hl' => by
        obtain ⟨b, hb, rfl⟩ := hA0 l hl'
        simp only [H2, H3]
        rw [cm, ← cm m (s _), hs, cA _ hb _ (rep_mem q), cA _ (rep_mem q) _ hb, mul_one, mul_one]) hx₀
      simp only [H2, H3, mul_div_mul_comm, ← Finset.mul_sum] at this
      have h1 : c x₀ (s (rep q)) / c (s (rep q)) x₀ ≠ 1 := by
        rw [Ne, div_eq_one_iff_eq (H4 _ _)]; exact hne
      have h2 : ∑ u : A ⧸ (subLa m A).addSubgroupOf A, c (rep u) (s (rep q)) / c (s (rep q)) (rep u) = 0 := by
        by_contra h0
        exact h1 ((mul_eq_right₀ h0).1 this)
      rw [h2, zero_smul]
  have hsum : ∑ u : A ⧸ (subLa m A).addSubgroupOf A, (c (s (rep u)) (s (-rep u)))⁻¹ • W (s (rep u)) (G (rep u)) =
      (Fintype.card (A ⧸ (subLa m A).addSubgroupOf A) : ℂ) • f := by
    simp only [hWG]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, hχ]
    simp
  have hc : (Fintype.card (A ⧸ (subLa m A).addSubgroupOf A) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [← Submodule.smul_mem_iff _ hc, ← hsum]
  refine Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ ?_
  obtain ⟨t, ht⟩ := hG _ (rep_mem u)
  rw [ht, map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rep_mem u, rfl⟩)
end GlobalTheory.ThetaSpan
