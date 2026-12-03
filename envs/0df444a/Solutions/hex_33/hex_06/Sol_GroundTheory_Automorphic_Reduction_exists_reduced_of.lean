-- Prove2me | solution 1 for GroundTheory.Automorphic.Reduction.exists_reduced_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:30:10.685153+00:00
-- url     : https://prove2.me/submissions/91b83d08-6542-4ccc-b15d-cd9ae5e85057

import Mathlib
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_cd.hex_c1.Def_GroundTheory_AutomorphicForms_ReductionIwasawa
import Definitions.hex_25.hex_a4.Def_GroundTheory_AutomorphicForms_ReductionBlock
import Definitions.hex_2b.hex_ad.Def_GroundTheory_AutomorphicForms_ReductionDirichlet
import Definitions.hex_f7.hex_f1.Def_GroundTheory_AutomorphicForms_ReductionCore
import Theorems.hex_75.hex_2b.Thm_GroundTheory_Automorphic_Reduction_adeleAbs_units
import Theorems.hex_0b.hex_c3.Thm_GroundTheory_Automorphic_Reduction_adelicNorm_single_add_single
import Theorems.hex_38.hex_60.Thm_GroundTheory_Automorphic_Reduction_diagonal_blockOneHom
import Theorems.hex_ca.hex_b5.Thm_GroundTheory_Automorphic_Reduction_blockOneHom_mem_maxCompact
import Theorems.hex_4c.hex_9f.Thm_GroundTheory_Automorphic_Reduction_adelicNorm_single_units
import Theorems.hex_b0.hex_05.Thm_GroundTheory_Automorphic_Reduction_ratVec_vecMul_two
import Theorems.hex_f6.hex_62.Thm_GroundTheory_Automorphic_Reduction_ratVec_single_add_single
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_14.hex_cc.Thm_GroundTheory_Automorphic_Reduction_coe_blockOneHom
import Theorems.hex_7f.hex_90.Thm_GroundTheory_Automorphic_Reduction_exists_adelicBorel_mul_maxCompact
import Theorems.hex_e3.hex_0d.Thm_GroundTheory_Automorphic_Reduction_exists_height_min
import Theorems.hex_54.hex_5d.Thm_GroundTheory_Automorphic_Reduction_exists_lastRow_eq
import Theorems.hex_74.hex_aa.Thm_GroundTheory_Automorphic_Reduction_finAt_apply
import Theorems.hex_a0.hex_32.Thm_GroundTheory_Automorphic_Reduction_finEval_apply
import Theorems.hex_fa.hex_4e.Thm_GroundTheory_Automorphic_Reduction_height_diagonal_mul
import Theorems.hex_04.hex_dd.Thm_GroundTheory_Automorphic_Reduction_height_mul_maxCompact
import Theorems.hex_44.hex_41.Thm_GroundTheory_Automorphic_Reduction_infAt_apply
import Theorems.hex_d1.hex_45.Thm_GroundTheory_Automorphic_Reduction_infEval_apply
import Theorems.hex_5a.hex_81.Thm_GroundTheory_Automorphic_Reduction_isUnit_apply_self_of_mem_adelicBorel
import Theorems.hex_d6.hex_e3.Thm_GroundTheory_Automorphic_Reduction_mem_adelicBorel
import Theorems.hex_99.hex_85.Thm_GroundTheory_Automorphic_Reduction_single_last_vecMul_blockOne
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_b7.hex_a6.Thm_GroundTheory_Global_IdeleClassGroup_ideleModule_mk
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_c7.hex_30.Thm_GroundTheory_Global_IdeleGroup_coe_standardOpenSubgroupEquiv_symm_apply
import Theorems.hex_f7.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_unitsToUnits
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
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Reduction
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Automorphic.Reduction
theorem _root_.solution {C : ℝ} (hC : 0 < C)
    (hD : ∀ (α δ : IdeleGroup K) (u : 𝔸[K]), ∃ x : Fin 2 → K, x ≠ 0 ∧
      adelicNorm (ratVec x ᵥ* !![(α : 𝔸[K]), u; 0, (δ : 𝔸[K])]) ≤
        C * √(ideleModule K (α * δ) : ℝ)) :
    ∀ (n : ℕ) (g : AdelicGLn.AdelicGL K n), ∃ γ : GL (Fin n) K, ∃ b ∈ adelicBorel, ∃ k ∈ maxCompact,
      AdelicGLn.diagonal K n γ * g = b * k ∧ ∀ i j : Fin n, (j : ℕ) = i + 1 →
        adeleAbs ((b : Matrix (Fin n) (Fin n) 𝔸[K]) j j) ≤
          C ^ 2 * adeleAbs ((b : Matrix (Fin n) (Fin n) 𝔸[K]) i i) := by
  classical
  intro n
  induction n with
  | zero =>
    intro g
    obtain ⟨b, hb, k, hk, hbk⟩ := exists_adelicBorel_mul_maxCompact g
    exact ⟨1, b, hb, k, hk, by rw [map_one, one_mul, hbk], fun i => i.elim0⟩
  | succ m ih =>
    intro g
    obtain ⟨x₀, hx₀, hmin⟩ := exists_height_min (Nat.succ_pos m) g
    obtain ⟨γ₁, hγ₁⟩ := exists_lastRow_eq hx₀
    obtain ⟨b, hb, k, hk, hbk⟩ :=
      exists_adelicBorel_mul_maxCompact (AdelicGLn.diagonal K _ γ₁ * g)
    set B : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝔸[K] := (b : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝔸[K])
      with hB
    have hBup : ∀ i j : Fin (m + 1), j < i → B i j = 0 := fun i j hij => hb hij

    set b' : Matrix (Fin m) (Fin m) 𝔸[K] := Matrix.of fun i j => B i.castSucc j.castSucc with hb'
    have hb'up : b'.IsUpperTriangular := fun i j hij =>
      hBup _ _ (Fin.castSucc_lt_castSucc_iff.2 hij)
    have hb'det : IsUnit b'.det := by
      rw [Matrix.det_of_isUpperTriangular hb'up]
      exact Finset.prod_induction _ IsUnit (fun a c ha hc => ha.mul hc) isUnit_one
        (fun i _ => isUnit_apply_self_of_mem_adelicBorel hb i.castSucc)
    set b'GL : AdelicGLn.AdelicGL K m := ((Matrix.isUnit_iff_isUnit_det b').2 hb'det).unit
      with hb'GL
    obtain ⟨γ', bb, hbb, k', hk', hγ'eq, hratio⟩ := ih b'GL
    set G' : Matrix (Fin m) (Fin m) 𝔸[K] :=
      ((AdelicGLn.diagonal K m γ' : AdelicGLn.AdelicGL K m) : Matrix (Fin m) (Fin m) 𝔸[K]) with hG'
    set BB : Matrix (Fin m) (Fin m) 𝔸[K] := (bb : Matrix (Fin m) (Fin m) 𝔸[K]) with hBB
    set K' : Matrix (Fin m) (Fin m) 𝔸[K] := (k' : Matrix (Fin m) (Fin m) 𝔸[K]) with hK'
    have hIH : G' * b' = BB * K' := by
      have := congrArg (fun x : AdelicGLn.AdelicGL K m => (x : Matrix (Fin m) (Fin m) 𝔸[K])) hγ'eq
      simpa [hb'GL] using this
    set u : Fin m → 𝔸[K] := fun i => B i.castSucc (Fin.last m) with hu
    set β : 𝔸[K] := B (Fin.last m) (Fin.last m) with hβ
    set Bn : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝔸[K] := Matrix.of fun i j =>
      Fin.lastCases (Fin.lastCases β (fun _ => 0) j)
        (fun i' => Fin.lastCases ((G' *ᵥ u) i') (fun j' => BB i' j') j) i with hBn
    have hBn_ll : Bn (Fin.last m) (Fin.last m) = β := by simp [hBn]
    have hBn_lc : ∀ j : Fin m, Bn (Fin.last m) j.castSucc = 0 := fun j => by simp [hBn]
    have hBn_cl : ∀ i : Fin m, Bn i.castSucc (Fin.last m) = (G' *ᵥ u) i := fun i => by simp [hBn]
    have hBn_cc : ∀ i j : Fin m, Bn i.castSucc j.castSucc = BB i j := fun i j => by simp [hBn]
    have hblock : blockOne G' * B = Bn * blockOne K' := by
      ext i j
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => simp [Matrix.mul_apply, Fin.sum_univ_castSucc, hBn_ll, hBn_lc, hβ]
        | cast j =>
          simp [Matrix.mul_apply, Fin.sum_univ_castSucc, hBn_ll, hBn_lc,
            hBup _ _ (Fin.castSucc_lt_last j)]
      | cast i =>
        induction j using Fin.lastCases with
        | last => simp [Matrix.mul_apply, Fin.sum_univ_castSucc, hBn_cl, hBn_cc, mulVec, dotProduct, hu]
        | cast j =>
          have := congrArg (fun N : Matrix (Fin m) (Fin m) 𝔸[K] => N i j) hIH
          simp only [Matrix.mul_apply] at this
          simp [Matrix.mul_apply, Fin.sum_univ_castSucc, hBn_cl, hBn_cc]
          exact this
    set γ : GL (Fin (m + 1)) K := blockOneHom γ' * γ₁ with hγ
    set kn : AdelicGLn.AdelicGL K (m + 1) := blockOneHom k' * k with hkn
    have hkn_mem : kn ∈ maxCompact := mul_mem (blockOneHom_mem_maxCompact hk') hk
    set bn : AdelicGLn.AdelicGL K (m + 1) := AdelicGLn.diagonal K _ γ * g * kn⁻¹ with hbn
    have hdg : AdelicGLn.diagonal K _ γ * g = bn * kn := by rw [hbn, inv_mul_cancel_right]
    have hbnmat : (bn : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝔸[K]) = Bn := by
      have h1 : ((AdelicGLn.diagonal K _ γ * g : AdelicGLn.AdelicGL K (m + 1)) :
          Matrix (Fin (m + 1)) (Fin (m + 1)) 𝔸[K]) = Bn * (kn : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝔸[K]) := by
        rw [hγ, map_mul, mul_assoc, hbk, diagonal_blockOneHom, hkn]
        simp only [Units.val_mul, coe_blockOneHom]
        rw [← mul_assoc, hblock, mul_assoc]
      rw [hbn, Units.val_mul, h1, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
    have hbn_mem : bn ∈ adelicBorel := by
      rw [mem_adelicBorel, hbnmat]
      intro i j hij
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => exact absurd hij (lt_irrefl _)
        | cast j => exact hBn_lc j
      | cast i =>
        induction j using Fin.lastCases with
        | last => exact absurd hij (not_lt.2 (Fin.castSucc_lt_last i).le)
        | cast j =>
          rw [hBn_cc]
          exact hbb (Fin.castSucc_lt_castSucc_iff.1 hij)
    refine ⟨γ, bn, hbn_mem, kn, hkn_mem, hdg, ?_⟩
    rw [hbnmat]
    intro i j hij
    induction j using Fin.lastCases with
    | cast j =>
      induction i using Fin.lastCases with
      | last =>
        exfalso
        have := j.isLt
        simp only [Fin.coe_castSucc, Fin.val_last] at hij
        omega
      | cast i =>
        rw [hBn_cc, hBn_cc]
        exact hratio i j (by simpa using hij)
    | last =>
      induction i using Fin.lastCases with
      | last =>
        exfalso
        simp only [Fin.val_last] at hij
        omega
      | cast i =>
        have hi : (i : ℕ) + 1 = m := by simpa using hij.symm
        rw [hBn_ll, hBn_cc]
        have hα : IsUnit (BB i i) := isUnit_apply_self_of_mem_adelicBorel hbb i
        have hβu : IsUnit β := isUnit_apply_self_of_mem_adelicBorel hb (Fin.last m)
        obtain ⟨x, hx0, hxle⟩ := hD hα.unit hβu.unit ((G' *ᵥ u) i)
        rw [IsUnit.unit_spec, IsUnit.unit_spec] at hxle
        have hil : i.castSucc ≠ Fin.last m := Fin.castSucc_ne_last i
        set z : Fin (m + 1) → K := Pi.single i.castSucc (x 0) + Pi.single (Fin.last m) (x 1) with hz
        have hz0 : z ≠ 0 := by
          intro h
          apply hx0
          ext l
          fin_cases l
          · have := congrFun h i.castSucc
            simpa [hz, Pi.single_apply, hil] using this
          · have := congrFun h (Fin.last m)
            simpa [hz, Pi.single_apply, hil.symm] using this
        have hrow : ratVec z ᵥ* Bn = Pi.single i.castSucc (algebraMap K 𝔸[K] (x 0) * BB i i) +
            Pi.single (Fin.last m) (algebraMap K 𝔸[K] (x 0) * (G' *ᵥ u) i +
              algebraMap K 𝔸[K] (x 1) * β) := by
          rw [hz, ratVec_single_add_single, add_vecMul, single_vecMul, single_vecMul]
          ext l
          induction l using Fin.lastCases with
          | last => simp [Matrix.row, hBn_cl, hBn_ll, hil, Algebra.smul_def]
          | cast l =>
            by_cases hl : l = i
            · subst hl
              simp [Matrix.row, hBn_cc, hBn_lc, Fin.castSucc_ne_last, Algebra.smul_def]
            · have hli : l < i := lt_of_le_of_ne (Fin.le_iff_val_le_val.2 (by omega)) hl
              have hBB0 : BB i l = 0 := hbb hli
              simp [Matrix.row, hBn_cc, hBn_lc, hBB0, Fin.castSucc_ne_last, hl, Algebra.smul_def]
        have hlast : ratVec (Pi.single (Fin.last m) (1 : K)) ᵥ* Bn = Pi.single (Fin.last m) β := by
          have : ratVec (Pi.single (Fin.last m) (1 : K)) = Pi.single (Fin.last m) (1 : 𝔸[K]) := by
            ext l
            by_cases hl : l = Fin.last m
            · subst hl; simp [ratVec]
            · simp [ratVec, Pi.single_eq_of_ne hl]
          rw [this, single_one_vecMul]
          ext l
          induction l using Fin.lastCases with
          | last => simp [Matrix.row, hBn_ll]
          | cast l => simp [Matrix.row, hBn_lc, Fin.castSucc_ne_last]
        have hzγ : z ᵥ* (γ : Matrix (Fin (m + 1)) (Fin (m + 1)) K) ≠ 0 := by
          intro h
          apply hz0
          have := congrArg (fun y => y ᵥ* ((γ⁻¹ : GL (Fin (m + 1)) K) : Matrix (Fin (m + 1)) (Fin (m + 1)) K)) h
          simpa [vecMul_vecMul, ← Units.val_mul] using this
        have hx₀γ : x₀ = Pi.single (Fin.last m) 1 ᵥ* (γ : Matrix (Fin (m + 1)) (Fin (m + 1)) K) := by
          rw [hγ, Units.val_mul, coe_blockOneHom, ← vecMul_vecMul, single_last_vecMul_blockOne, hγ₁]
        have h1 := hmin _ hzγ
        rw [hx₀γ, ← height_diagonal_mul, ← height_diagonal_mul, hdg, height_mul_maxCompact _ hkn_mem,
          height_mul_maxCompact _ hkn_mem, height, height, hbnmat, hlast, hrow,
          adelicNorm_single_add_single hil] at h1
        have h2 : adelicNorm (Pi.single (Fin.last m) β : Fin (m + 1) → 𝔸[K]) =
            ideleModule K hβu.unit := by
          rw [← adelicNorm_single_units (Fin.last m) hβu.unit, IsUnit.unit_spec]
        rw [h2, ← ratVec_vecMul_two] at h1
        have h3 := h1.trans hxle
        rw [map_mul, Positive.val_mul] at h3
        rw [← IsUnit.unit_spec hβu, ← IsUnit.unit_spec hα, adeleAbs_units, adeleAbs_units]
        set a : ℝ := (ideleModule K hα.unit : ℝ)
        set c : ℝ := (ideleModule K hβu.unit : ℝ)
        have ha : 0 < a := (ideleModule K hα.unit).2
        have hc : 0 < c := (ideleModule K hβu.unit).2
        have h4 : c ^ 2 ≤ C ^ 2 * (a * c) := by
          calc c ^ 2 ≤ (C * √(a * c)) ^ 2 := pow_le_pow_left₀ hc.le h3 2
            _ = C ^ 2 * (a * c) := by rw [mul_pow, Real.sq_sqrt (mul_nonneg ha.le hc.le)]
        nlinarith
end GroundTheory.Automorphic.Reduction
