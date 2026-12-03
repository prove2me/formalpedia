-- Prove2me | solution 1 for PositivityTheory.Xgp.W.image_snd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T23:18:54.953148+00:00
-- url     : https://prove2.me/submissions/a5ff869e-8640-435d-9d3d-2353174e2c48

import Mathlib
import Definitions.hex_43.hex_15.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_IsBlockMapInitialVertex
import Definitions.hex_ef.hex_69.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ElementaryFactorCommutation
import Definitions.hex_2b.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishing
import Definitions.hex_d5.hex_72.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorElementaryColumnOp
import Theorems.hex_22.hex_b4.Thm_PositivityTheory_Xgp_W_elem_lowerUni
import Theorems.hex_ff.hex_39.Thm_PositivityTheory_Xgp_W_same_blk
import Theorems.hex_86.hex_a7.Thm_PositivityTheory_Xgp_W_elem_block
import Theorems.hex_66.hex_60.Thm_PositivityTheory_Xgp_W_lowerUni_mul
import Theorems.hex_fe.hex_1f.Thm_PositivityTheory_Xgp_W_minor_other
import Theorems.hex_7a.hex_99.Thm_PositivityTheory_Xgp_W_wCo_eq
import Theorems.hex_90.hex_38.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_minorIJ_map
import Theorems.hex_22.hex_80.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovGraph_GenIdeal_exists_scale
import Theorems.hex_84.hex_86.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovGraph_GenIdeal_mConeMap_eq
import Theorems.hex_8f.hex_45.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovGraph_GenIdeal_mCoordIdeal_eq
import Theorems.hex_a3.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_mul
import Theorems.hex_19.hex_f7.Thm_GlobalTheory_CompanionTheory_Ar_PB_MinorAny_minorIJ_map
import Theorems.hex_74.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_PB_MoveTransvection_exists_conj
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul
import Theorems.hex_3a.hex_d8.Thm_GroundTheory_Automorphic_HermitianForm_equivOfIsometry_apply
import Theorems.hex_52.hex_ac.Thm_GroundTheory_Automorphic_HermitianForm_restrict_apply
import Theorems.hex_bc.hex_05.Thm_GroundTheory_Automorphic_conj_conj
import Theorems.hex_a0.hex_42.Thm_GroundTheory_Automorphic_finiteAdeleUnitaryEquiv_apply
import Theorems.hex_76.hex_44.Thm_GroundTheory_Automorphic_matrixCoords_zero
import Theorems.hex_78.hex_8f.Thm_GroundTheory_Automorphic_unitaryPiEquiv_apply
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_1e.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_LatticeModel_algebraMap_C_06ff1ad36227
import Theorems.hex_93.hex_5b.Thm_PositivityTheory_Xgp_W_IsPt_comp
import Theorems.hex_ff.hex_87.Thm_PositivityTheory_Xgp_W_imageZ_eq
import Theorems.hex_a5.hex_ac.Thm_PositivityTheory_Xgp_W_pen_le_zero
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] GroundTheory.Automorphic.HermitianForm.equivOfIsometry_apply
attribute [local simp] GroundTheory.Automorphic.HermitianForm.restrict_apply
attribute [local simp] GroundTheory.Automorphic.conj_conj
attribute [local simp] GroundTheory.Automorphic.finiteAdeleUnitaryEquiv_apply
attribute [local simp] GroundTheory.Automorphic.matrixCoords_zero
attribute [local simp] GroundTheory.Automorphic.unitaryPiEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial Matrix ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.W
attribute [local instance 2000] PositivityTheory.Xgp.W.intAlg3
open GlobalTheory.CompanionTheory.Ar.PB.CovGraph.GenIdeal GlobalTheory.CompanionTheory.Ar.PB.WSq
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {L : Type} [Field L]
variable {y : (Σ k, ι k) → Φ} {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ} (M : FlagModel y Ψ N j)
  {τ : Ψ} {a b ca cb : Fin N} {k₀ : K}
namespace PositivityTheory.Xgp.W
theorem _root_.solution (hb : (b : ℕ) = a + 1) (hab : (b : ℕ) < j ∨ j ≤ (a : ℕ)) (hk : M.blk (τ, a) = some k₀)
    (hca : (ca : ℕ) = lastCol N j a) (hcb : (cb : ℕ) = ca + 1)
    (v₁ : (Σ k, ι k) → (Σ o : Option K, ι (o.getD k₀))) (h1 : ∀ p : (Σ k, ι k), p.1 ≠ k₀ → v₁ p = ⟨some p.1, p.2⟩)
    (h2 : ∀ m : ι k₀, v₁ ⟨k₀, m⟩ = ⟨none, m⟩) :
    imageZ v₁ (mCoordIdeal (M.wCo (τ, a) k₀ ca cb RatFunc.X)) = mCoordIdeal y := by
  have hbm : IsBlockMap (ι := ι) (ι' := iW ι k₀) (fun k => if k = k₀ then none else some k) v₁ := by
    have hfst : ∀ p, (v₁ p).1 = if p.1 = k₀ then none else some p.1 := by
      rintro ⟨k, m⟩
      by_cases e : k = k₀
      · subst e; rw [h2]; simp
      · rw [h1 _ e]; simp [e]
    have hinj : Function.Injective fun k => if k = k₀ then none else some k := by
      intro k k' e
      dsimp only at e
      split_ifs at e with a b
      · rw [a, b]
      · exact Option.some.inj e
    refine ⟨hinj, ?_, hfst, ?_⟩
    · rintro ⟨k, m⟩ ⟨k', m'⟩ e
      obtain rfl : k = k' := hinj (by have := congrArg Sigma.fst e; rwa [hfst, hfst] at this)
      by_cases e' : k = k₀
      · subst e'
        rw [h2, h2] at e
        cases e; rfl
      · rw [h1 _ e', h1 _ e'] at e
        cases e; rfl
    · rintro ⟨_ | k, m⟩ ⟨k', e⟩
      · exact ⟨⟨k₀, m⟩, h2 m⟩
      · dsimp only at e
        split_ifs at e with a
        obtain rfl := Option.some.inj e
        exact ⟨⟨k', m⟩, h1 _ a⟩
  rw [imageZ_eq hbm]
  apply le_antisymm
  · rw [← imageZ_eq hbm, wCo_eq M hb hab hk hca hcb]
    intro f hf
    have h3 : f ∈ imageZ v₁ (mCoordIdeal (ext2 y k₀ fun m => y ⟨k₀, m⟩)) := pen_le_zero _ _ _ _ hf
    rw [imageZ_eq hbm] at h3
    convert h3 using 2
    funext ⟨k, m⟩
    by_cases e : k = k₀
    · subst e; simp only [Function.comp, h2]; rfl
    · simp only [Function.comp, h1 ⟨k, m⟩ e]; rfl
  · obtain ⟨B, hB, hind⟩ := M.g_indep
    let ev : MvPolynomial (LowIdx Ψ N j) M.Ω →ₐ[M.Ω] Φ := aeval fun q => (M.g q.1.1 * B q.1.1) q.1.2.1 q.1.2.2
    obtain ⟨c, hc, hz⟩ := exists_scale M ev.toRingHom (algebraMap M.Ω Φ) (fun a => aeval_C _ a) M.g B M.g_block hB
      (fun q => aeval_X _ q) y M.y_base M.y_step
    rw [mCoordIdeal_eq ev.toRingHom hind _ _ c hc hz]
    let φ := algebraMap Φ (RatFunc Φ)
    have hS := same_blk M.j_le hb hab hca hcb
    have hdiag : ∀ c, B τ c c ≠ 0 := fun c h0 => by
      have h1 : (M.g τ).det * (B τ).det = 1 := by rw [← det_mul, (hB τ).2.2.det]
      have h2 : ∏ i, B τ i i = 0 := Finset.prod_eq_zero (Finset.mem_univ c) h0
      rw [det_of_upperTriangular (hB τ).2.1, h2, mul_zero] at h1
      exact zero_ne_one h1
    have hden : φ (B τ cb cb) - RatFunc.X * φ (B τ ca cb) ≠ 0 := fun h0 => by
      have h3 : algebraMap (Polynomial Φ) (RatFunc Φ)
          (Polynomial.C (B τ cb cb) - Polynomial.X * Polynomial.C (B τ ca cb)) = 0 := by
        rw [map_sub, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
          ← RatFunc.algebraMap_eq_C]
        exact h0
      have h4 := congrArg (Polynomial.eval 0) ((map_eq_zero_iff _ (IsFractionRing.injective _ _)).1 h3)
      exact hdiag cb (by simpa [φ, RatFunc.algebraMap_eq_C] using h4)
    have haa : φ (B τ ca ca) ≠ 0 := (map_ne_zero φ).2 (hdiag ca)
    have hbb : φ (B τ cb cb) ≠ 0 := (map_ne_zero φ).2 (hdiag cb)
    let s : RatFunc Φ := RatFunc.X * φ (B τ ca ca) / (φ (B τ cb cb) - RatFunc.X * φ (B τ ca cb))
    have hs : φ (B τ ca ca) + s * φ (B τ ca cb) =
        φ (B τ ca ca) * φ (B τ cb cb) / (φ (B τ cb cb) - RatFunc.X * φ (B τ ca cb)) := by
      simp only [s]; field_simp; ring
    obtain ⟨V, hV1, hV2, -, hV⟩ := GlobalTheory.CompanionTheory.Ar.PB.MoveTransvection.exists_conj (RatFunc Φ) N j ca cb ((B τ).map φ) RatFunc.X s hcb hS
      ((hB τ).1.map φ) ((hB τ).2.1.map φ) (fun c => (map_ne_zero φ).2 (hdiag c))
      (by show φ _ + s * φ _ ≠ 0; rw [hs]; exact div_ne_zero (mul_ne_zero haa hbb) hden)
      (by show _ * (φ _ + s * φ _) = s * φ _; rw [hs]; simp only [s]; field_simp)
    let G : Ψ → Matrix (Fin N) (Fin N) (RatFunc Φ) := fun τ' =>
      if τ' = τ then (M.g τ).map φ * (1 + Matrix.single cb ca RatFunc.X) else (M.g τ').map φ
    let B' : Ψ → Matrix (Fin N) (Fin N) (RatFunc Φ) := fun τ' => if τ' = τ then V else (B τ').map φ
    let ψ : M.Ω →+* RatFunc Φ := φ.comp (algebraMap M.Ω Φ)
    let f : MvPolynomial (LowIdx Ψ N j) M.Ω →+* RatFunc Φ := eval₂Hom ψ fun q => (G q.1.1 * B' q.1.1) q.1.2.1 q.1.2.2
    have hG1 : ∀ τ', IsBlockDiag j (G τ') := fun τ' => by
      simp only [G]
      split_ifs
      · exact ((M.g_block τ).map φ).mul (elem_block hS _)
      · exact (M.g_block τ').map φ
    have hG2 : ∀ τ', IsBlockDiag j (B' τ') ∧ (B' τ').BlockTriangular id ∧ IsLowerUni (G τ' * B' τ') := fun τ' => by
      simp only [G, B']
      split_ifs
      · refine ⟨hV1, hV2, ?_⟩
        rw [Matrix.mul_assoc, hV, ← Matrix.mul_assoc, ← Matrix.map_mul]
        exact lowerUni_mul ((hB τ).2.2.map φ) (elem_lowerUni hcb s)
      · refine ⟨(hB τ').1.map φ, (hB τ').2.1.map φ, ?_⟩
        rw [← Matrix.map_mul]
        exact (hB τ').2.2.map φ
    have hG3 : ∀ q : Σ k, baseIdx ι M.blk k, (M.wCo (τ, a) k₀ ca cb RatFunc.X ∘ v₁) ⟨q.1.1, q.2⟩ = ψ (M.x q) := by
      intro q
      have hne : q.1.1 ≠ k₀ := fun e => q.1.2 _ (e ▸ hk)
      simp only [Function.comp, h1 ⟨q.1.1, q.2⟩ hne]
      exact congrArg φ (M.y_base q)
    have hG4 : ∀ p k, M.blk p = some k → ∀ m : ι k, (M.wCo (τ, a) k₀ ca cb RatFunc.X ∘ v₁) ⟨k, m⟩ =
        ∑ I, ψ (M.coef ⟨k, m⟩ I) * minorIJ (G p.1) I (stepCols N j p.2) := by
      intro p k hp m
      by_cases e : k = k₀
      · subst e
        obtain rfl := M.blk_inj _ _ _ hp hk
        simp only [Function.comp, h2, G, if_true]
        rfl
      · simp only [Function.comp, h1 ⟨k, m⟩ e]
        show φ (y ⟨k, m⟩) = _
        rw [M.y_step p k hp m, map_sum]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [map_mul]
        congr 1
        simp only [G]
        split_ifs with e'
        · rw [minor_other M.j_le hb hab hca hcb, CPts.minorIJ_map, e']
          rintro e''
          apply e
          have : p = (τ, a) := Prod.ext e' e''
          rw [this, hk] at hp
          exact (Option.some.inj hp).symm
        · rw [CPts.minorIJ_map]
    obtain ⟨c', -, hz'⟩ := exists_scale M f ψ (fun a => eval₂Hom_C _ _ a) G B' hG1 hG2
      (fun q => eval₂Hom_X' _ _ q) (M.wCo (τ, a) k₀ ca cb RatFunc.X ∘ v₁) hG3 hG4
    intro g hg
    have hg' : coneOver (polyPt M) g = 0 := hg
    show mConeMap _ g = 0
    rw [mConeMap_eq f _ _ c' hz', hg', map_zero, map_zero]
end PositivityTheory.Xgp.W
