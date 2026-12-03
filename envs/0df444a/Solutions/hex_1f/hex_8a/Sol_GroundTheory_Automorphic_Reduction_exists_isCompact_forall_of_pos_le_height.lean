-- Prove2me | solution 1 for GroundTheory.Automorphic.Reduction.exists_isCompact_forall_of_pos_le_height
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T07:06:44.111008+00:00
-- url     : https://prove2.me/submissions/1c1c461e-3851-4340-a71d-5ce0a776ef76

import Mathlib
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_0b.hex_1b.Def_GroundTheory_AutomorphicForms_QuotientMeasure
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Theorems.hex_a0.hex_0e.Thm_GroundTheory_Automorphic_Reduction_exists_adelicNorm_vecMul_le_mul
import Theorems.hex_d9.hex_7d.Thm_GroundTheory_Automorphic_Reduction_mem_normOneGL
import Theorems.hex_74.hex_96.Thm_GroundTheory_Automorphic_Reduction_rationalGL_le_normOneGL
import Theorems.hex_71.hex_28.Thm_GroundTheory_Automorphic_Reduction_maxCompact_le_normOneGL
import Theorems.hex_b5.hex_8a.Thm_GroundTheory_Automorphic_Reduction_ratVec_single_one
import Theorems.hex_23.hex_12.Thm_GroundTheory_Automorphic_Reduction_pow_mul_le_of_chain
import Theorems.hex_ff.hex_54.Thm_GroundTheory_Automorphic_Reduction_isCompact_torusBox
import Theorems.hex_66.hex_43.Thm_GroundTheory_Automorphic_Reduction_det_diagUnits
import Theorems.hex_cf.hex_8b.Thm_GroundTheory_Automorphic_Reduction_coe_finset_prod_pos
import Theorems.hex_ef.hex_6f.Thm_GroundTheory_Automorphic_AdelicGLn_continuous_det
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_4d.hex_6e.Thm_GroundTheory_Automorphic_Reduction_adelicNorm_single_one
import Theorems.hex_4c.hex_9f.Thm_GroundTheory_Automorphic_Reduction_adelicNorm_single_units
import Theorems.hex_14.hex_cc.Thm_GroundTheory_Automorphic_Reduction_coe_blockOneHom
import Theorems.hex_2d.hex_d9.Thm_GroundTheory_Automorphic_Reduction_coe_diagUnits
import Theorems.hex_59.hex_33.Thm_GroundTheory_Automorphic_Reduction_exists_siegelSet
import Theorems.hex_74.hex_aa.Thm_GroundTheory_Automorphic_Reduction_finAt_apply
import Theorems.hex_a0.hex_32.Thm_GroundTheory_Automorphic_Reduction_finEval_apply
import Theorems.hex_04.hex_82.Thm_GroundTheory_Automorphic_Reduction_hasFiniteContent_single_one
import Theorems.hex_fa.hex_4e.Thm_GroundTheory_Automorphic_Reduction_height_diagonal_mul
import Theorems.hex_04.hex_dd.Thm_GroundTheory_Automorphic_Reduction_height_mul_maxCompact
import Theorems.hex_9b.hex_81.Thm_GroundTheory_Automorphic_Reduction_ideleModule_posIdele
import Theorems.hex_44.hex_41.Thm_GroundTheory_Automorphic_Reduction_infAt_apply
import Theorems.hex_d1.hex_45.Thm_GroundTheory_Automorphic_Reduction_infEval_apply
import Theorems.hex_54.hex_e1.Thm_GroundTheory_Automorphic_Reduction_isCompact_maxCompact
import Theorems.hex_5a.hex_81.Thm_GroundTheory_Automorphic_Reduction_isUnit_apply_self_of_mem_adelicBorel
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_e4.hex_d2.Thm_GroundTheory_Global_IdeleClassGroup_continuous_ideleModule
import Theorems.hex_b7.hex_a6.Thm_GroundTheory_Global_IdeleClassGroup_ideleModule_mk
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_c7.hex_30.Thm_GroundTheory_Global_IdeleGroup_coe_standardOpenSubgroupEquiv_symm_apply
import Theorems.hex_f7.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_unitsToUnits
import Theorems.hex_90.hex_56.Thm_GroundTheory_Global_IdeleGroup_continuous_ideleModule
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_32.hex_dd.Thm_GroundTheory_Global_IdeleGroup_finiteProj_infiniteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_7d.hex_23.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_finiteEmbedding
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_f4.hex_50.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_fst
import Theorems.hex_00.hex_61.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_17.hex_07.Thm_GroundTheory_Global_coe_integerEquivAdicCompletionIntegers
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_blockOneHom
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_diagUnits
attribute [local simp] GroundTheory.Automorphic.Reduction.finAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.finEval_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infEval_apply
attribute [local simp] GroundTheory.Automorphic.RestrictedProduct.matrixUnitsEquiv_apply
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Global.IdeleClassGroup.ideleModule_mk
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_standardOpenSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_unitsToUnits
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.coe_integerEquivAdicCompletionIntegers
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk



set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set Matrix
open scoped NumberField.AdeleRing RestrictedProduct
open GroundTheory.Global GroundTheory.Global.IdeleGroup
open scoped Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.Reduction
theorem _root_.solution {ε : ℝ} (hε : 0 < ε) :
    ∃ C : Set (AdelicGLn.AdelicGL K n), IsCompact C ∧ ∀ g ∈ normOneGL K n,
      (∀ x : Fin n → K, x ≠ 0 → ε ≤ height g x) →
        g ∈ (AdelicGLn.rationalGL K n : Set (AdelicGLn.AdelicGL K n)) * C := by
  classical
  cases n with
  | zero =>
    refine ⟨{1}, isCompact_singleton, fun g _ _ => ⟨1, one_mem _, 1, rfl, ?_⟩⟩
    exact Units.ext (Subsingleton.elim _ _)
  | succ m =>
    obtain ⟨ω, hω, hωB, t, ht, hsieg⟩ := exists_siegelSet (K := K) (m + 1)
    obtain ⟨P, hP, hPle⟩ := exists_adelicNorm_vecMul_le_mul hω
    obtain ⟨m₀, hm₀, hm₀le⟩ : ∃ m₀ : ℝ, 0 < m₀ ∧
        ∀ b ∈ ω, m₀ ≤ (ideleModule K (AdelicGLn.det K _ b) : ℝ) := by
      rcases ω.eq_empty_or_nonempty with he | hne
      · exact ⟨1, one_pos, fun b hb => by rw [he] at hb; exact hb.elim⟩
      · obtain ⟨b₀, -, hmin⟩ := hω.exists_isMinOn hne (continuous_subtype_val.comp
          (continuous_ideleModule.comp (AdelicGLn.continuous_det K _))).continuousOn
        exact ⟨_, (ideleModule K (AdelicGLn.det K _ b₀)).2, fun b hb => hmin hb⟩
    set d : ℕ := Module.finrank ℚ K with hd
    have hd0 : 0 < d := Module.finrank_pos
    set s : ℝ := min t 1 with hs
    have hs0 : 0 < s := lt_min ht one_pos
    set Lρ : ℝ := (s ^ m) ^ d * (ε / P) with hLρ
    have hLρ0 : 0 < Lρ := by positivity
    set Uρ : ℝ := m₀⁻¹ / Lρ ^ m with hUρ
    set Lb : ℝ := min 1 Lρ with hLb
    set Ub : ℝ := max 1 Uρ with hUb
    set box : Set (AdelicGLn.AdelicGL K (m + 1)) := (fun r : Fin (m + 1) → {r : ℝ // 0 < r} =>
        diagUnits (m + 1) (fun i => posIdele (K := K) (r i).1 (r i).2)) ''
        (Set.pi univ fun _ => {r : {r : ℝ // 0 < r} | r.1 ∈ Icc Lb Ub}) with hbox
    have hboxc : IsCompact box := isCompact_torusBox (lt_min one_pos hLρ0)
    have hC : IsCompact ((ω * box) * (maxCompact (K := K) (n := m + 1) :
        Set (AdelicGLn.AdelicGL K (m + 1)))) :=
      (hω.mul hboxc).mul (isCompact_maxCompact (K := K) (n := m + 1))
    refine ⟨(ω * box) * (maxCompact (K := K) (n := m + 1) : Set (AdelicGLn.AdelicGL K (m + 1))),
      hC, fun g hg hgε => ?_⟩
    obtain ⟨γ, b, hbω, a, ⟨r, hr, hratio, rfl⟩, k, hk, heq⟩ := hsieg g
    have hb : b ∈ adelicBorel := hωB hbω
    set l : Fin (m + 1) := Fin.last m with hl
    have hbl : IsUnit ((b : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝔸[K]) l l) :=
      isUnit_apply_self_of_mem_adelicBorel hb l
    have hrow : (Pi.single l (1 : 𝔸[K]) : Fin (m + 1) → 𝔸[K]) ᵥ*
        (b : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝔸[K]) =
        Pi.single l ((b : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝔸[K]) l l) := by
      rw [single_one_vecMul]
      ext j
      by_cases hj : j = l
      · subst hj; simp [Matrix.row]
      · have hjl : j < l := lt_of_le_of_ne (Fin.le_last j) hj
        have h0 : (b : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝔸[K]) l j = 0 := hb hjl
        simp [Matrix.row, Pi.single_eq_of_ne hj, h0]

    have hbP : (ideleModule K hbl.unit : ℝ) ≤ P := by
      have h1 := hPle b hbω _ (hasFiniteContent_single_one (K := K) l)
      rw [hrow, adelicNorm_single_one, mul_one, ← IsUnit.unit_spec hbl,
        adelicNorm_single_units] at h1
      exact h1

    set x₀ : Fin (m + 1) → K := Pi.single l 1 ᵥ* (γ : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
      with hx₀
    have hx₀0 : x₀ ≠ 0 := by
      intro h0
      have h1 : (Pi.single l (1 : K) : Fin (m + 1) → K) = 0 := by
        have h3 : x₀ ᵥ* ((γ⁻¹ : GL (Fin (m + 1)) K) : Matrix (Fin (m + 1)) (Fin (m + 1)) K) =
            Pi.single l 1 := by
          rw [hx₀, vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one, vecMul_one]
        rw [← h3, h0, zero_vecMul]
      have h2 := congrFun h1 l
      simp at h2
    have hh := hgε x₀ hx₀0
    rw [hx₀, ← height_diagonal_mul, heq, height_mul_maxCompact _ hk, height, Units.val_mul,
      ← vecMul_vecMul, ratVec_single_one, hrow, coe_diagUnits, single_vecMul_diagonal,
      ← IsUnit.unit_spec hbl, ← Units.val_mul, adelicNorm_single_units, map_mul, Positive.val_mul,
      ideleModule_posIdele] at hh
    have hrl : ε / P ≤ r l ^ d := by
      rw [div_le_iff₀ hP]
      calc ε ≤ (ideleModule K hbl.unit : ℝ) * r l ^ d := hh
        _ ≤ P * r l ^ d := mul_le_mul_of_nonneg_right hbP (pow_nonneg (hr l).le _)
        _ = r l ^ d * P := mul_comm _ _

    have hlow : ∀ i, Lρ ≤ r i ^ d := fun i => by
      have h1 := pow_mul_le_of_chain hs0.le (min_le_right _ _) (min_le_left _ _) hr hratio i
      calc Lρ = (s ^ m) ^ d * (ε / P) := rfl
        _ ≤ (s ^ m) ^ d * r l ^ d :=
          mul_le_mul_of_nonneg_left hrl (pow_nonneg (pow_nonneg hs0.le _) _)
        _ = (s ^ m * r l) ^ d := (mul_pow _ _ _).symm
        _ ≤ r i ^ d := pow_le_pow_left₀ (mul_nonneg (pow_nonneg hs0.le _) (hr l).le) h1 _

    have hba : b * diagUnits (m + 1) (fun i => posIdele (r i) (hr i)) ∈ normOneGL K (m + 1) := by
      have : b * diagUnits (m + 1) (fun i => posIdele (r i) (hr i)) =
          AdelicGLn.diagonal K _ γ * g * k⁻¹ := by rw [heq]; group
      rw [this]
      exact mul_mem (mul_mem (rationalGL_le_normOneGL ⟨γ, rfl⟩) hg)
        (inv_mem (maxCompact_le_normOneGL hk))
    rw [mem_normOneGL, map_mul, det_diagUnits, map_mul, map_prod, Positive.val_mul,
      coe_finset_prod_pos] at hba
    simp only [ideleModule_posIdele] at hba
    have hprod : ∏ i, r i ^ d ≤ m₀⁻¹ := by
      rw [← hd] at hba
      have h1 := hm₀le b hbω
      rw [le_inv_comm₀ (Finset.prod_pos fun i _ => pow_pos (hr i) _) hm₀]
      calc m₀ ≤ (ideleModule K (AdelicGLn.det K _ b) : ℝ) := h1
        _ = (∏ i, r i ^ d)⁻¹ := by
          exact eq_inv_of_mul_eq_one_left hba
    have hup : ∀ i, r i ^ d ≤ Uρ := fun i => by
      rw [hUρ, le_div_iff₀ (pow_pos hLρ0 _)]
      calc r i ^ d * Lρ ^ m ≤ r i ^ d * ∏ j ∈ Finset.univ.erase i, r j ^ d := by
            refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (hr i).le _)
            calc Lρ ^ m = ∏ _j ∈ Finset.univ.erase i, Lρ := by
                  rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
                    Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
              _ ≤ ∏ j ∈ Finset.univ.erase i, r j ^ d :=
                  Finset.prod_le_prod (fun _ _ => hLρ0.le) fun j _ => hlow j
        _ = ∏ j, r j ^ d := Finset.mul_prod_erase _ (fun j => r j ^ d) (Finset.mem_univ i)
        _ ≤ m₀⁻¹ := hprod
    have hbox : ∀ i, r i ∈ Icc Lb Ub := fun i => by
      constructor
      · rcases le_or_gt 1 (r i) with h | h
        · exact (min_le_left _ _).trans h
        · exact (min_le_right _ _).trans ((hlow i).trans (pow_le_of_le_one (hr i).le h.le hd0.ne'))
      · rcases le_or_gt (r i) 1 with h | h
        · exact h.trans (le_max_left _ _)
        · exact (le_self_pow₀ h.le hd0.ne').trans ((hup i).trans (le_max_right _ _))
    refine ⟨(AdelicGLn.diagonal K _ γ)⁻¹, ⟨γ⁻¹, map_inv _ _⟩, _, ⟨_, ⟨b, hbω, _,
      ⟨fun i => ⟨r i, hr i⟩, fun i _ => hbox i, rfl⟩, rfl⟩, k, hk, rfl⟩, ?_⟩
    dsimp only
    rw [← heq, inv_mul_cancel_left]
end GroundTheory.Automorphic.Reduction
