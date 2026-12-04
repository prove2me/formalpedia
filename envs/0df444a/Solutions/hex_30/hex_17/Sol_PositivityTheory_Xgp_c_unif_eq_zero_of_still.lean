-- Prove2me | solution 1 for PositivityTheory.Xgp.c_unif.eq_zero_of_still
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T14:32:26.120472+00:00
-- url     : https://prove2.me/submissions/d0d6d3a2-f546-44d7-a3a0-566f1e80828d

import Mathlib
import Definitions.hex_90.hex_7b.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_AnalyticAtFlagPt
import Definitions.hex_bc.hex_0b.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_NotMemOfEqTop
import Theorems.hex_ab.hex_fd.Thm_PositivityTheory_Xgp_c_unif_not_mem_of_eq_top
import Theorems.hex_6b.hex_10.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_An_LocAn_mul
import Theorems.hex_e6.hex_54.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibreCount_mCoordIdeal_eq_of_orbit
import Theorems.hex_a3.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_mul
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
import Theorems.hex_d9.hex_34.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbEventuallyPoly_isMultiHomog_X_410350c0267f
import Theorems.hex_9f.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_key_d10b44fcabab
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_a5.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_isMultiHomog_X_ea0bbc06efc1
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_07.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_mem_mCoordIdeal_of_aeval_eq_zero_09693c41a4b2
import Theorems.hex_5b.hex_1f.Thm_PositivityTheory_Xgp_W_HasVal_div
import Theorems.hex_93.hex_5b.Thm_PositivityTheory_Xgp_W_IsPt_comp
import Theorems.hex_91.hex_e8.Thm_PositivityTheory_Xgp_W_isMultiHomog_X
import Theorems.hex_19.hex_74.Thm_PositivityTheory_Xgp_c_unif_analyticAt_flagPt
import Theorems.hex_c8.hex_b0.Thm_PositivityTheory_Xgp_c_unif_bvec_holo
import Theorems.hex_0a.hex_a0.Thm_PositivityTheory_Xgp_c_unif_holoOn_at
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_c0.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isMultiHomog_X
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


section
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WMan
noncomputable section
namespace PositivityTheory.Xgp.c_unif
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ} {M : FlagModel y Ψ N j} {n d : ℕ} {BM : BaseMetric M n}
private theorem regAt_u_bvec (l : Fin BM.q) (q : (k : K) × ι k) (I : Finset (Fin N)) (b : BM.Rb.X)
    (hb : b ∈ BM.O l) : RegAt M.x (mCoordIdeal (FC.bvec BM l b)) ((BM.F l).u q I) := by
  have hg := BM.good l b hb
  have hne : ∀ k, BM.Rb.lift b b ⟨k, (BM.F l).c k⟩ ≠ 0 := fun k h =>
    hg.1 k (mem_mCoordIdeal_of_aeval_eq_zero _ (PositivityTheory.Xgp.W.isMultiHomog_X _) (by simpa using h))
  have horb : SameOrbit (FC.bvec BM l b) (BM.Rb.lift b b) :=
    ⟨fun k => (BM.Rb.lift b b ⟨k, (BM.F l).c k⟩)⁻¹, fun k => inv_ne_zero (hne k), by
      funext p; simp [FC.bvec, div_eq_inv_mul]⟩
  rw [GlobalTheory.CompanionTheory.Ar.PB.FibreCount.mCoordIdeal_eq_of_orbit horb]
  exact (hg.2.1 q I).1
end PositivityTheory.Xgp.c_unif
end
end

set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WMan
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_unif
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ} {M : FlagModel y Ψ N j} {n d : ℕ} {BM : BaseMetric M n}
namespace PositivityTheory.Xgp.c_unif
theorem _root_.solution (FA : FlagAn BM d) {σ : FA.S.X → FA.Re.R.X} (hσ : HoloMap FA.S.A FA.Re.R.A σ)
    (hinj : ∀ x k m, x ∈ (FA.S.A.chart k).source → σ x ∈ (FA.Re.R.A.chart m).source →
      Function.Injective (fderiv ℂ (FA.Re.R.A.chart m ∘ σ ∘ (FA.S.A.chart k).symm) (FA.S.A.chart k x)))
    {l : Fin BM.q} {W : Set FA.S.X} (hW : IsOpen W) {x : FA.S.X} (hx : x ∈ W) (hl : FA.pr x ∈ BM.O l)
    {h₀ : Ψ → Matrix (Fin N) (Fin N) ℂ} {L : Ψ → FA.S.X → Matrix (Fin N) (Fin N) ℂ}
    (hL : ∀ τ a b, FA.S.A.HoloOn W fun x' => L τ x' a b)
    (ho : ∀ x' ∈ W, SameOrbit (FA.Re.R.lift (σ x) (σ x'))
      (FC.flagPt M (BM.F l) (FC.bvec BM l (FA.pr x')) fun τ => h₀ τ * L τ x'))
    {k : Fin FA.S.A.n} (hk : x ∈ (FA.S.A.chart k).source) {kb : Fin BM.Rb.A.n}
    (hkb : FA.pr x ∈ (BM.Rb.A.chart kb).source) {v : Fin (d + 1) → ℂ}
    (hβ : fderiv ℂ (BM.Rb.A.chart kb ∘ FA.pr ∘ (FA.S.A.chart k).symm) (FA.S.A.chart k x) v = 0)
    (hD : ∀ τ a b, fderiv ℂ (fun u => L τ ((FA.S.A.chart k).symm u) a b) (FA.S.A.chart k x) v = 0) : v = 0 := by
  classical
  obtain ⟨m, hm⟩ := FA.Re.R.A.cover (σ x)
  choose p hp using (FA.Re.R.mem (σ x) (σ x) (FA.Re.R.mem_U (σ x))).1
  have hJ : FA.Re.R.lift (σ x) (σ x) ∉ mcPts FA.Re.J := not_mem_of_eq_top FA.J_top _
  have hker := FA.Re.R.immersion (σ x) hJ p hp m hm
  have hu0 : FA.S.A.chart k x ∈ (FA.S.A.chart k).target := (FA.S.A.chart k).map_source hk
  have hcx : (FA.S.A.chart k).symm (FA.S.A.chart k x) = x := (FA.S.A.chart k).left_inv hk
  set φ := (FA.Re.R.A.chart m) ∘ σ ∘ (FA.S.A.chart k).symm with hφ
  have hφd : DifferentiableAt ℂ φ (FA.S.A.chart k x) :=
    (hσ.2 k m (FA.S.A.chart k x) ⟨hu0, by simpa [hcx] using hm⟩).differentiableAt
  have hφu0 : φ (FA.S.A.chart k x) = FA.Re.R.A.chart m (σ x) := by simp [φ, hcx]
  set F : (Fin (d + 1) → ℂ) → ((k : K) × ι k → ℂ) :=
    fun w => affCoord p (FA.Re.R.lift (σ x) ((FA.Re.R.A.chart m).symm w)) with hF
  have hFd : DifferentiableAt ℂ F (φ (FA.S.A.chart k x)) := by
    rw [hφu0, differentiableAt_pi]
    intro q
    have h1 := holoOn_at (FA.Re.R.holo (σ x) q) (FA.Re.R.mem_U (σ x)) hm
    have h2 := holoOn_at (FA.Re.R.holo (σ x) ⟨q.1, p q.1⟩) (FA.Re.R.mem_U (σ x)) hm
    simp only [F, affCoord]
    refine (h1.div h2 ?_).differentiableAt
    simpa [(FA.Re.R.A.chart m).left_inv hm] using hp q.1
  set β := (BM.Rb.A.chart kb) ∘ FA.pr ∘ (FA.S.A.chart k).symm with hβdef
  set Λ : (Fin (d + 1) → ℂ) → (Ψ → Fin N → Fin N → ℂ) :=
    fun u τ a b => L τ ((FA.S.A.chart k).symm u) a b with hΛdef
  set ψ : (Fin (d + 1) → ℂ) → (Fin n → ℂ) × (Ψ → Fin N → Fin N → ℂ) := fun u => (β u, Λ u) with hψdef
  set H : (Fin n → ℂ) × (Ψ → Fin N → Fin N → ℂ) → ((k : K) × ι k → ℂ) := fun e =>
    affCoord p (FC.flagPt M (BM.F l) (FC.bvec BM l ((BM.Rb.A.chart kb).symm e.1))
      fun τ => h₀ τ * Matrix.of (e.2 τ)) with hH
  have hcont : ContinuousAt (FA.S.A.chart k).symm (FA.S.A.chart k x) :=
    (FA.S.A.chart k).continuousAt_symm hu0
  have hev : F ∘ φ =ᶠ[𝓝 (FA.S.A.chart k x)] H ∘ ψ := by
    have h1 : (FA.S.A.chart k).symm ⁻¹' W ∈ 𝓝 (FA.S.A.chart k x) :=
      hcont.preimage_mem_nhds (by rw [hcx]; exact hW.mem_nhds hx)
    have h2 : (FA.S.A.chart k).symm ⁻¹' (σ ⁻¹' (FA.Re.R.A.chart m).source) ∈ 𝓝 (FA.S.A.chart k x) :=
      hcont.preimage_mem_nhds (by
        rw [hcx]; exact hσ.1.continuousAt.preimage_mem_nhds ((FA.Re.R.A.chart m).open_source.mem_nhds hm))
    have h3 : (FA.S.A.chart k).symm ⁻¹' (FA.pr ⁻¹' (BM.Rb.A.chart kb).source) ∈ 𝓝 (FA.S.A.chart k x) :=
      hcont.preimage_mem_nhds (by
        rw [hcx]
        exact FA.pr_holo.1.continuousAt.preimage_mem_nhds ((BM.Rb.A.chart kb).open_source.mem_nhds hkb))
    filter_upwards [h1, h2, h3] with u hu1 hu2 hu3
    simp only [Set.mem_preimage] at hu1 hu2 hu3
    simp only [Function.comp, F, H, ψ, β, Λ, φ]
    rw [(FA.Re.R.A.chart m).left_inv hu2, (BM.Rb.A.chart kb).left_inv hu3]
    obtain ⟨cc, hcc, heq⟩ := ho _ hu1
    rw [heq]
    funext q
    simp only [affCoord]
    rw [mul_div_mul_left _ _ (hcc q.1)]
    rfl
  have hβd : DifferentiableAt ℂ β (FA.S.A.chart k x) :=
    (FA.pr_holo.2 k kb (FA.S.A.chart k x) ⟨hu0, by simpa [hcx] using hkb⟩).differentiableAt
  have hLd : ∀ τ a b, DifferentiableAt ℂ (fun u => L τ ((FA.S.A.chart k).symm u) a b)
      (FA.S.A.chart k x) := fun τ a b =>
    (holoOn_at (hL τ a b) hx hk).differentiableAt
  have hΛ : HasFDerivAt Λ (ContinuousLinearMap.pi fun τ => ContinuousLinearMap.pi fun a =>
      ContinuousLinearMap.pi fun b => fderiv ℂ (fun u => L τ ((FA.S.A.chart k).symm u) a b)
        (FA.S.A.chart k x)) (FA.S.A.chart k x) := by
    rw [hasFDerivAt_pi]
    intro τ
    rw [hasFDerivAt_pi]
    intro a
    rw [hasFDerivAt_pi]
    intro b
    simpa using (hLd τ a b).hasFDerivAt
  have hψ := hβd.hasFDerivAt.prodMk hΛ
  have hψv : fderiv ℂ ψ (FA.S.A.chart k x) v = 0 := by
    rw [hψ.fderiv]
    ext <;> simp [β, hβ, hD]
  have hψu0 : ψ (FA.S.A.chart k x) = (BM.Rb.A.chart kb (FA.pr x), fun τ a b => L τ x a b) := by
    simp [ψ, β, Λ, hcx]
  have hbv := bvec_holo BM (A := BM.Rb.A) (pr := id) ⟨continuous_id, fun j k' => BM.Rb.A.holo j k'⟩
    (BM.O_open l) (fun _ h => h)
  obtain ⟨cc0, hcc0, heq0⟩ := ho x hx
  have hHd : DifferentiableAt ℂ H (ψ (FA.S.A.chart k x)) := by
    rw [hψu0]
    have hb : ∀ q, AnalyticAt ℂ (fun e : (Fin n → ℂ) × (Ψ → Fin N → Fin N → ℂ) =>
        FC.bvec BM l ((BM.Rb.A.chart kb).symm e.1) q)
        (BM.Rb.A.chart kb (FA.pr x), fun τ a b => L τ x a b) := fun q => by
      have h := holoOn_at (hbv.1 q) hl hkb
      exact AnalyticAt.comp (f := Prod.fst)
        (g := fun w => FC.bvec BM l ((BM.Rb.A.chart kb).symm w) q) h analyticAt_fst
    have hval : ∀ (q : (k : K) × ι k) (I : Finset (Fin N)), AnalyticAt ℂ
        (fun e : (Fin n → ℂ) × (Ψ → Fin N → Fin N → ℂ) =>
          valAt M.x ((BM.F l).u q I) (FC.bvec BM l ((BM.Rb.A.chart kb).symm e.1)))
        (BM.Rb.A.chart kb (FA.pr x), fun τ a b => L τ x a b) := fun q I => by
      have h := holoOn_at (hbv.2 _ (fun b hb => regAt_u_bvec l q I b hb)) hl hkb
      exact AnalyticAt.comp (f := Prod.fst)
        (g := fun w => valAt M.x ((BM.F l).u q I) (FC.bvec BM l ((BM.Rb.A.chart kb).symm w))) h analyticAt_fst
    have hh : ∀ (τ : Ψ) (r s : Fin N), AnalyticAt ℂ
        (fun e : (Fin n → ℂ) × (Ψ → Fin N → Fin N → ℂ) => (h₀ τ * Matrix.of (e.2 τ)) r s)
        (BM.Rb.A.chart kb (FA.pr x), fun τ a b => L τ x a b) := by
      intro τ r s
      simp only [Matrix.mul_apply, Matrix.of_apply]
      have hp2 : ∀ t : Fin N, AnalyticAt ℂ (fun e : (Fin n → ℂ) × (Ψ → Fin N → Fin N → ℂ) => e.2 τ t s)
          (BM.Rb.A.chart kb (FA.pr x), fun τ a b => L τ x a b) := by
        intro t
        have e : (fun e : (Fin n → ℂ) × (Ψ → Fin N → Fin N → ℂ) => e.2 τ t s) =
            ⇑((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) s).comp
              ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => Fin N → ℂ) t).comp
                ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Ψ => Fin N → Fin N → ℂ) τ).comp
                  (ContinuousLinearMap.snd ℂ (Fin n → ℂ) (Ψ → Fin N → Fin N → ℂ))))) := rfl
        rw [e]
        exact ContinuousLinearMap.analyticAt _ _
      have hs := Finset.analyticAt_sum Finset.univ (fun t _ => (analyticAt_const (v := h₀ τ r t)).mul (hp2 t))
      exact hs.congr (Filter.Eventually.of_forall fun e => by simp)
    have hZ := analyticAt_flagPt (BM.F l) hb hval hh
    rw [differentiableAt_pi]
    intro q
    simp only [H, affCoord]
    refine ((hZ q).div (hZ ⟨q.1, p q.1⟩) ?_).differentiableAt
    have h1 := hp q.1
    rw [heq0] at h1
    have h2 : FC.flagPt M (BM.F l) (FC.bvec BM l (FA.pr x)) (fun τ => h₀ τ * L τ x) ⟨q.1, p q.1⟩ ≠ 0 :=
      right_ne_zero_of_mul h1
    simp only [(BM.Rb.A.chart kb).left_inv hkb]
    exact h2
  have hψd : DifferentiableAt ℂ ψ (FA.S.A.chart k x) := hψ.differentiableAt
  have key : fderiv ℂ F (φ (FA.S.A.chart k x)) (fderiv ℂ φ (FA.S.A.chart k x) v) = 0 := by
    have e1 := fderiv_comp (FA.S.A.chart k x) hFd hφd
    have e2 := fderiv_comp (FA.S.A.chart k x) hHd hψd
    calc fderiv ℂ F (φ (FA.S.A.chart k x)) (fderiv ℂ φ (FA.S.A.chart k x) v)
        = fderiv ℂ (F ∘ φ) (FA.S.A.chart k x) v := by rw [e1]; rfl
      _ = fderiv ℂ (H ∘ ψ) (FA.S.A.chart k x) v := by rw [hev.fderiv_eq]
      _ = fderiv ℂ H (ψ (FA.S.A.chart k x)) (fderiv ℂ ψ (FA.S.A.chart k x) v) := by rw [e2]; rfl
      _ = 0 := by rw [hψv, map_zero]
  have hz : fderiv ℂ φ (FA.S.A.chart k x) v = 0 := by
    rw [hφu0] at key
    have hinjF := LinearMap.ker_eq_bot.mp hker
    exact hinjF (by rw [map_zero]; exact key)
  exact hinj x k m hk hm (by rw [hz, map_zero])
end PositivityTheory.Xgp.c_unif
