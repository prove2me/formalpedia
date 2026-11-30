-- Prove2me | solution 1 for GlobalTheory.TypeDim.IwahoriBruhat.step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:06:37.115287+00:00
-- url     : https://prove2.me/submissions/a18a851f-d77e-4cae-b7e4-4763cbccb906

import Mathlib
import Definitions.hex_68.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EvAtParabNeZero
import Definitions.hex_11.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MonomialOfClean
import Theorems.hex_3e.hex_c4.Thm_GlobalTheory_TypeDim_IwahoriBruhat_exists_unipLevel
import Theorems.hex_05.hex_5a.Thm_GlobalTheory_TypeDim_IwahoriBruhat_exists_ne_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.IndefiniteRowSideFullHecke.CuspidalSupportClasses GlobalTheory.TypeDim ValuativeRel
open scoped TensorProduct
namespace GlobalTheory.TypeDim.IwahoriBruhat
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
private lemma one_add_col_mul_apply (G : Matrix (Fin n) (Fin n) k) (x : Fin n → k) (i₀ a c : Fin n) :
    ((1 + Matrix.of fun a b => if b = i₀ then x a else 0) * G) a c = G a c + x a * G i₀ c := by
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply]
  congr 1
  rw [Finset.sum_eq_single i₀]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ i₀) h
private lemma mul_one_add_row_apply (H : Matrix (Fin n) (Fin n) k) (y : Fin n → k) (j₀ a c : Fin n) :
    (H * (1 + Matrix.of fun a b => if a = j₀ then y b else 0)) a c = H a c + H a j₀ * y c := by
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply]
  congr 1
  rw [Finset.sum_eq_single j₀]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ j₀) h
end GlobalTheory.TypeDim.IwahoriBruhat
end

set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.IndefiniteRowSideFullHecke.CuspidalSupportClasses GlobalTheory.TypeDim ValuativeRel
open scoped TensorProduct
open GlobalTheory GlobalTheory.TypeDim GlobalTheory.TypeDim.IwahoriBruhat
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
namespace GlobalTheory.TypeDim.IwahoriBruhat
theorem _root_.solution (g : GL (Fin n) k) (S : Finset (Fin n)) (hS : ∀ i ∈ S, Clean g.val i) (hne : (Sᶜ).Nonempty) :
    ∃ (u u' : unipLevel k n) (i₀ : Fin n), i₀ ∉ S ∧
      ∀ i ∈ insert i₀ S, Clean (incl k n u * g * incl k n u').val i := by
  classical
  set G : Matrix (Fin n) (Fin n) k := g.val with hG
  set D : Finset (Fin n) := Finset.univ.filter (fun j => ∀ i ∈ S, G i j = 0) with hD
  have memD : ∀ j, j ∈ D ↔ ∀ i ∈ S, G i j = 0 := by
    intro j
    simp only [hD, Finset.mem_filter, Finset.mem_univ, true_and]

  have hout : ∀ i, i ∉ S → ∀ j, j ∉ D → G i j = 0 := by
    intro i hi j hj
    rw [memD] at hj
    push Not at hj
    obtain ⟨i', hi', hne'⟩ := hj
    obtain ⟨c, hrow, hcol⟩ := hS i' hi'
    have hjc : j = c := by
      by_contra hh
      exact hne' (hrow j hh)
    rw [hjc]
    exact hcol i (fun h => hi (h ▸ hi'))
  obtain ⟨i1, hi1⟩ := hne
  rw [Finset.mem_compl] at hi1
  obtain ⟨j1, hj1⟩ := exists_ne_zero g i1
  have hj1D : j1 ∈ D := by
    by_contra hh
    exact hj1 (hout i1 hi1 j1 hh)
  have hT : (Sᶜ ×ˢ D).Nonempty := ⟨(i1, j1), Finset.mem_product.2 ⟨Finset.mem_compl.2 hi1, hj1D⟩⟩

  obtain ⟨q, hqT, hqmax⟩ := (Sᶜ ×ˢ D).exists_max_image (fun q => valuation k (G q.1 q.2)) hT
  set M := valuation k (G q.1 q.2) with hM
  have hmax : ∀ i, i ∉ S → ∀ j ∈ D, valuation k (G i j) ≤ M := fun i hi j hj =>
    hqmax (i, j) (Finset.mem_product.2 ⟨Finset.mem_compl.2 hi, hj⟩)
  have hM0 : M ≠ 0 := by
    intro h0
    have h1 := hmax i1 hi1 j1 hj1D
    rw [h0] at h1
    exact hj1 ((valuation k).zero_iff.1 (le_antisymm h1 zero_le))
  have hMpos : 0 < M := zero_lt_iff.2 hM0
  have hT' : ((Sᶜ ×ˢ D).filter (fun q => valuation k (G q.1 q.2) = M)).Nonempty :=
    ⟨q, Finset.mem_filter.2 ⟨hqT, rfl⟩⟩
  obtain ⟨⟨i₀, j'⟩, hq'T, hq'max⟩ :=
    ((Sᶜ ×ˢ D).filter (fun q => valuation k (G q.1 q.2) = M)).exists_max_image Prod.fst hT'
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hq'T
  obtain ⟨⟨hi₀, hj'D⟩, hj'M⟩ := hq'T
  have hD' : (D.filter (fun j => valuation k (G i₀ j) = M)).Nonempty :=
    ⟨j', Finset.mem_filter.2 ⟨hj'D, hj'M⟩⟩
  obtain ⟨j₀, hj₀', hj₀min⟩ := (D.filter (fun j => valuation k (G i₀ j) = M)).exists_min_image id hD'
  rw [Finset.mem_filter] at hj₀'
  obtain ⟨hj₀, hpiv⟩ := hj₀'
  have hlow : ∀ i, i ∉ S → i₀ < i → valuation k (G i j₀) < M := by
    intro i hi hlt
    refine lt_of_le_of_ne (hmax i hi j₀ hj₀) (fun heq => ?_)
    have h1 := hq'max (i, j₀)
      (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_compl.2 hi, hj₀⟩, heq⟩)
    exact absurd hlt (not_lt.2 h1)
  have hleft : ∀ j ∈ D, j < j₀ → valuation k (G i₀ j) < M := by
    intro j hj hlt
    refine lt_of_le_of_ne (hmax i₀ hi₀ j hj) (fun heq => ?_)
    have h1 := hj₀min j (Finset.mem_filter.2 ⟨hj, heq⟩)
    exact absurd hlt (not_lt.2 h1)
  have hp0 : G i₀ j₀ ≠ 0 := by
    intro h0
    apply hM0
    rw [← hpiv, h0, Valuation.map_zero]
  have hq1 : ∀ a, valuation k a ≤ M → valuation k (-(a / G i₀ j₀)) ≤ 1 := by
    intro a ha
    rw [Valuation.map_neg, Valuation.map_div, hpiv]
    exact (div_le_one₀ hMpos).2 ha
  have hq2 : ∀ a, valuation k a < M → valuation k (-(a / G i₀ j₀)) < 1 := by
    intro a ha
    rw [Valuation.map_neg, Valuation.map_div, hpiv]
    exact (div_lt_one₀ hMpos).2 ha

  let x : Fin n → k := fun a => if a ∉ S ∧ a ≠ i₀ then -(G a j₀ / G i₀ j₀) else 0
  let y : Fin n → k := fun b => if b ∈ D ∧ b ≠ j₀ then -(G i₀ b / G i₀ j₀) else 0
  let U : Matrix (Fin n) (Fin n) k := 1 + Matrix.of (fun a b => if b = i₀ then x a else 0)
  let U' : Matrix (Fin n) (Fin n) k := 1 + Matrix.of (fun a b => if a = j₀ then y b else 0)
  have hx0 : ∀ a, a ∈ S ∨ a = i₀ → x a = 0 := by
    intro a h
    simp only [x]
    rw [if_neg]
    tauto
  have hy0 : ∀ b, b ∉ D ∨ b = j₀ → y b = 0 := by
    intro b h
    simp only [y]
    rw [if_neg]
    tauto
  have hx1 : ∀ a, valuation k (x a) ≤ 1 := by
    intro a
    by_cases h : a ∉ S ∧ a ≠ i₀
    · simp only [x, if_pos h]
      exact hq1 _ (hmax a h.1 j₀ hj₀)
    · simp only [x, if_neg h, Valuation.map_zero]
      exact zero_le
  have hx2 : ∀ a, i₀ < a → valuation k (x a) < 1 := by
    intro a hlt
    by_cases h : a ∉ S ∧ a ≠ i₀
    · simp only [x, if_pos h]
      exact hq2 _ (hlow a h.1 hlt)
    · simp only [x, if_neg h, Valuation.map_zero]
      exact zero_lt_one
  have hy1 : ∀ b, valuation k (y b) ≤ 1 := by
    intro b
    by_cases h : b ∈ D ∧ b ≠ j₀
    · simp only [y, if_pos h]
      exact hq1 _ (hmax i₀ hi₀ b h.1)
    · simp only [y, if_neg h, Valuation.map_zero]
      exact zero_le
  have hy2 : ∀ b, b < j₀ → valuation k (y b) < 1 := by
    intro b hlt
    by_cases h : b ∈ D ∧ b ≠ j₀
    · simp only [y, if_pos h]
      exact hq2 _ (hleft b h.1 hlt)
    · simp only [y, if_neg h, Valuation.map_zero]
      exact zero_lt_one
  have hU : ∀ a b, U a b = (if a = b then 1 else 0) + (if b = i₀ then x a else 0) := by
    intro a b
    simp only [U, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply]
  have hU' : ∀ a b, U' a b = (if a = b then 1 else 0) + (if a = j₀ then y b else 0) := by
    intro a b
    simp only [U', Matrix.add_apply, Matrix.one_apply, Matrix.of_apply]
  have hUd : ∀ a, U a a = 1 := by
    intro a
    rw [hU, if_pos rfl]
    by_cases h : a = i₀
    · rw [if_pos h, hx0 a (Or.inr h), add_zero]
    · rw [if_neg h, add_zero]
  have hU'd : ∀ a, U' a a = 1 := by
    intro a
    rw [hU', if_pos rfl]
    by_cases h : a = j₀
    · rw [if_pos h, hy0 a (Or.inr h), add_zero]
    · rw [if_neg h, add_zero]
  have hU1 : ∀ a b, valuation k (U a b) ≤ 1 := by
    intro a b
    by_cases hab : a = b
    · rw [hab, hUd, Valuation.map_one]
    · rw [hU, if_neg hab, zero_add]
      split_ifs
      · exact hx1 a
      · rw [Valuation.map_zero]
        exact zero_le
  have hU'1 : ∀ a b, valuation k (U' a b) ≤ 1 := by
    intro a b
    by_cases hab : a = b
    · rw [hab, hU'd, Valuation.map_one]
    · rw [hU', if_neg hab, zero_add]
      split_ifs
      · exact hy1 b
      · rw [Valuation.map_zero]
        exact zero_le
  have hU2 : ∀ a b, b < a → valuation k (U a b) < 1 := by
    intro a b hlt
    rw [hU, if_neg hlt.ne', zero_add]
    by_cases hb : b = i₀
    · rw [if_pos hb]
      exact hx2 a (by rw [← hb]; exact hlt)
    · rw [if_neg hb, Valuation.map_zero]
      exact zero_lt_one
  have hU'2 : ∀ a b, b < a → valuation k (U' a b) < 1 := by
    intro a b hlt
    rw [hU', if_neg hlt.ne', zero_add]
    by_cases ha : a = j₀
    · rw [if_pos ha]
      exact hy2 b (by rw [← ha]; exact hlt)
    · rw [if_neg ha, Valuation.map_zero]
      exact zero_lt_one
  obtain ⟨u, hu⟩ := exists_unipLevel U hU1 hU2 hUd
  obtain ⟨u', hu'⟩ := exists_unipLevel U' hU'1 hU'2 hU'd
  refine ⟨u, u', i₀, hi₀, ?_⟩
  have hprod : (incl k n u * g * incl k n u').val = U * G * U' := by
    rw [Units.val_mul, Units.val_mul, hu, hu']
  have hH : ∀ a c, (U * G) a c = G a c + x a * G i₀ c := by
    intro a c
    exact one_add_col_mul_apply G x i₀ a c
  have hF : ∀ a c, (U * G * U') a c = (U * G) a c + (U * G) a j₀ * y c := by
    intro a c
    exact mul_one_add_row_apply (U * G) y j₀ a c
  have hHi₀ : ∀ c, (U * G) i₀ c = G i₀ c := by
    intro c
    rw [hH, hx0 i₀ (Or.inr rfl), zero_mul, add_zero]
  have hHj₀ : ∀ a, a ≠ i₀ → (U * G) a j₀ = 0 := by
    intro a ha
    rw [hH]
    by_cases haS : a ∈ S
    · rw [hx0 a (Or.inl haS), zero_mul, add_zero]
      exact (memD j₀).1 hj₀ a haS
    · simp only [x, if_pos (⟨haS, ha⟩ : a ∉ S ∧ a ≠ i₀)]
      field_simp
      try ring
  intro i hi
  rw [hprod]
  rcases Finset.mem_insert.1 hi with hii | hiS
  · rw [hii]
    refine ⟨j₀, fun c hc => ?_, fun i' hi' => ?_⟩
    · rw [hF, hHi₀, hHi₀]
      by_cases hcD : c ∈ D
      · simp only [y, if_pos (⟨hcD, hc⟩ : c ∈ D ∧ c ≠ j₀)]
        field_simp
        try ring
      · rw [hy0 c (Or.inl hcD), hout i₀ hi₀ c hcD, mul_zero, add_zero]
    · rw [hF, hHj₀ i' hi', zero_mul, add_zero]
  · obtain ⟨c, hrow, hcol⟩ := hS i hiS
    have hii₀ : i ≠ i₀ := fun h => hi₀ (h ▸ hiS)
    have hc0 : G i c ≠ 0 := by
      obtain ⟨j, hj⟩ := exists_ne_zero g i
      by_cases hjc : j = c
      · rw [hjc] at hj
        exact hj
      · exact absurd (hrow j hjc) hj
    have hcD : c ∉ D := fun h => hc0 ((memD c).1 h i hiS)
    refine ⟨c, fun c' hc' => ?_, fun i' hi' => ?_⟩
    · rw [hF, hHj₀ i hii₀, zero_mul, add_zero, hH, hx0 i (Or.inl hiS), zero_mul, add_zero]
      exact hrow c' hc'
    · rw [hF, hy0 c (Or.inl hcD), mul_zero, add_zero, hH, hcol i' hi', hcol i₀ (Ne.symm hii₀),
        mul_zero, add_zero]
end GlobalTheory.TypeDim.IwahoriBruhat
