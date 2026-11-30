-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_OmNPoly_proof_1e400cd392cd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:44:33.115442+00:00
-- url     : https://prove2.me/submissions/59b327c2-ba78-432b-8ce8-78f61f4f1d6f

import Mathlib
import Definitions.hex_4b.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsOmNPoly
import Definitions.hex_43.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsOmNVbInt
import Definitions.hex_a8.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_POmNPolyPencil
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_64.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_POmNPoly
import Theorems.hex_8d.hex_f3.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_OmNPoly_rescale_inv_pow_mul_71583afe2813
import Theorems.hex_3f.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_OmNPoly_rescale_mul_div_pow_e6af00ffb7da
import Theorems.hex_11.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_OmNPoly_log_NbarQ_eq_07927eea917a
import Theorems.hex_8b.hex_44.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_OmNPoly_log_muReg_eq_414b1e948757
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_09.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_PtsPencil_IsC2AlongSheets_lin_31a9438bed01
import Theorems.hex_1c.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_PtsPencil_fibreSum_pencil_4d4e1a40f275
import Theorems.hex_d5.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_PtsPencil_integrable_of_nodes_0446c0762c83
import Theorems.hex_5b.hex_83.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_PtsPencil_isC2AlongSheets_log_metric_bb867c2f4829
import Theorems.hex_9a.hex_da.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_PtsPencil_mixW_zero_bc12b03b984f
import Theorems.hex_2d.hex_17.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_PtsPencil_ptsIntegral_congr_d63e9243fe82
import Theorems.hex_5a.hex_46.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_PtsPencil_ptsIntegral_pencil_5ef12320a81f
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_04.hex_fa.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isSectionOn_one
import Theorems.hex_56.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isSmoothHerm_oneLine
import Theorems.hex_e2.hex_7f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_logNorm_oneLine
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
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo Filter Topology PtsPencil
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
namespace OmNPoly
theorem _root_.solution (h₁ : NbarSemipos.Statement) (h₂ : OmNVbInt.Statement) (h₃ : PtsIntegrableStatement) :
    OmNPoly.Statement := by
  intro II Ψ _ _ K _ ι _ Ω _ _ E _ _ D O Lt _ _ _ X B _ _
  have hQ : IsArithVar (mCoordIdeal D.y) (D.n + 1) := D.arith
  let α : ℝ → ((Σ k, ι k) → ℂ) → ℝ := fun t z =>
    1 * Real.log ((X.NbarQ B 1 2 t).h z) + (-1) * Real.log ((X.NbarQ B 1 1 t).h z)
  let β : ℝ → ((Σ k, ι k) → ℂ) → ℝ := fun t z =>
    (-1) * Real.log ((X.NbarQ B 1 2 t).h z) + 2 * Real.log ((X.NbarQ B 1 1 t).h z)
  have hsm : ∀ q : ℕ, 1 ≤ q → ∀ᶠ t in 𝓝[>] (0 : ℝ), IsSmoothHerm (X.NbarQ B 1 q t) := by
    intro q hq
    obtain ⟨t₁, ht₁, h⟩ := h₁ II Ψ K ι Ω E D O Lt X B 1 q le_rfl hq
    filter_upwards [Ioc_mem_nhdsGT ht₁] with t ht
    exact (show IsSmoothHerm _ ∧ _ from h t ht.1 ht.2).1
  have hall : ∀ᶠ t in 𝓝[>] (0 : ℝ), IsSmoothHerm (X.NbarQ B 1 1 t) ∧ IsSmoothHerm (X.NbarQ B 1 2 t) ∧
      ∀ j : Fin (D.n + 1), IsSmoothHerm (X.NbarQ B 1 ((j : ℕ) + 1) t) ∧
        IsPtsIntegrable (mCoordIdeal D.y) (X.omN B 1 ((j : ℕ) + 1) t) (fun z => X.Cd.cuspWeight z / 2) :=
    (hsm 1 le_rfl).and ((hsm 2 (by norm_num)).and (eventually_all.2 fun j =>
      (hsm ((j : ℕ) + 1) (by omega)).and (h₂ II Ψ K ι Ω E D O Lt X B 1 ((j : ℕ) + 1) le_rfl (by omega))))
  refine ⟨fun i t => if i = 0 then
      ptsIntegral (e := D.n) (mCoordIdeal D.y) (fun _ z => Real.log ((muReg X.H X.S B t).h z))
        (fun z => X.Cd.cuspWeight z / 2)
    else (D.n.choose i : ℝ) * ptsIntegral (mCoordIdeal D.y) (mixW (e := D.n) (α t) (β t) i)
        (fun z => X.Cd.cuspWeight z / 2),
    fun i t => if i = 0 then geomDeg (mCoordIdeal D.y) (muReg X.H X.S B t) D.n
    else (D.n.choose i : ℝ) * ptsIntegral (mCoordIdeal D.y) (mixW (e := D.n) (α t) (β t) i) (fun _ => 1),
    rfl, rfl, fun q hq => ?_⟩
  filter_upwards [hall] with t ht
  obtain ⟨hs1, hs2, hnodes⟩ := ht
  have hα : ∀ Ψp, IsC2AlongSheets (e := D.n) (mCoordIdeal D.y) Ψp (α t) := fun Ψp =>
    (isC2AlongSheets_log_metric _ Ψp hs2).lin (isC2AlongSheets_log_metric _ Ψp hs1) 1 (-1)
  have hβ : ∀ Ψp, IsC2AlongSheets (e := D.n) (mCoordIdeal D.y) Ψp (β t) := fun Ψp =>
    (isC2AlongSheets_log_metric _ Ψp hs2).lin (isC2AlongSheets_log_metric _ Ψp hs1) (-1) 2
  have hom : ∀ r : ℕ, 1 ≤ r → ∀ (j : Fin D.n), ∀ z ∈ mcPts (mCoordIdeal D.y),
      X.omN B 1 r t j z = 1 * α t z + (1 / (r : ℝ)) * β t z := by
    intro r hr j z hz
    have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    simp only [ComponentSetting.omN, α, β]
    rw [OmNPoly.log_NbarQ_eq X B t hz r hr]
    field_simp
    ring
  have hpot : ∀ r : ℕ, 1 ≤ r → ∀ (j : Fin D.n), ∀ z ∈ mcPts (mCoordIdeal D.y),
      Real.log ((X.NbarQ B 1 r t).h z) = (r : ℝ) * α t z + 1 * β t z := by
    intro r hr j z hz
    simp only [α, β]
    rw [OmNPoly.log_NbarQ_eq X B t hz r hr]
    ring
  have hmu : ∀ (j : Fin D.n), ∀ z ∈ mcPts (mCoordIdeal D.y),
      Real.log ((muReg X.H X.S B t).h z) = α t z := by
    intro j z hz
    simp only [α]
    rw [OmNPoly.log_muReg_eq X B t hz]
    ring
  have hmixInt : ∀ g : ((Σ k, ι k) → ℂ) → ℝ,
      (∀ j : Fin (D.n + 1), IsPtsIntegrable (mCoordIdeal D.y) (X.omN B 1 ((j : ℕ) + 1) t) g) →
      ∀ Ψp : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (D.n + 1) → ℂ), IsGoodProj (mCoordIdeal D.y) Ψp →
        ∀ i ∈ Finset.range (D.n + 1), Integrable (fun y => ∑ᶠ w ∈ fibre (mCoordIdeal D.y) Ψp y,
          sheetDensity (mCoordIdeal D.y) Ψp (mixW (α t) (β t) i) g y w) := by
    intro g hg Ψp hΨp i hi
    have hM := integrable_of_nodes (N := D.n + 1) (μ := volume)
      (fun i y => (D.n.choose i : ℝ) * ∑ᶠ w ∈ fibre (mCoordIdeal D.y) Ψp y,
        sheetDensity (mCoordIdeal D.y) Ψp (mixW (α t) (β t) i) g y w)
      (fun j => by
        refine (hg j Ψp hΨp).congr (Eventually.of_forall fun y => ?_)
        dsimp only
        rw [fibreSum_pencil hQ hΨp (hα Ψp) (hβ Ψp) 1 (1 / (((j : ℕ) + 1 : ℕ) : ℝ))
          (hom _ (by omega)) g y]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring) i (Finset.mem_range.1 hi)
    have hc : (D.n.choose i : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.choose_pos (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).ne'
    refine (hM.const_mul (D.n.choose i : ℝ)⁻¹).congr (Eventually.of_forall fun y => ?_)
    beta_reduce
    rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  have hone : ∀ j : Fin (D.n + 1),
      IsPtsIntegrable (mCoordIdeal D.y) (X.omN B 1 ((j : ℕ) + 1) t) (fun _ => 1) := by
    intro j Ψp hΨp
    have hr1 : 1 ≤ (j : ℕ) + 1 := by omega
    have hr0 : (((j : ℕ) + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have h := h₃ K ι (mCoordIdeal D.y) D.n Ψp (fun _ => X.NbarQ B 1 ((j : ℕ) + 1) t) oneLine 1 hQ hΨp
      (fun _ => (hnodes j).1) isSmoothHerm_oneLine (isSectionOn_one hQ.2.1.1 rfl)
    have hln : logNorm (oneLine (ι := ι)) 1 = fun _ => 1 := funext logNorm_oneLine
    rw [hln] at h
    refine (h.const_mul ((((j : ℕ) + 1 : ℕ) : ℝ) ^ D.n)⁻¹).congr (Eventually.of_forall fun y => ?_)
    beta_reduce
    rw [fibreSum_pencil hQ hΨp (hα Ψp) (hβ Ψp) (((j : ℕ) + 1 : ℕ) : ℝ) 1
        (φ := pot fun _ => X.NbarQ B 1 ((j : ℕ) + 1) t) (fun k z hz => hpot _ hr1 k z hz) _ y,
      fibreSum_pencil hQ hΨp (hα Ψp) (hβ Ψp) 1 (1 / (((j : ℕ) + 1 : ℕ) : ℝ)) (hom _ hr1) _ y,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    exact OmNPoly.rescale_inv_pow_mul _ _ _ _ _ hr0 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  have hintU := hmixInt _ fun j => (hnodes j).2
  have hint1 := hmixInt _ hone
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hmix0 : ∀ g : ((Σ k, ι k) → ℂ) → ℝ, ptsIntegral (mCoordIdeal D.y) (mixW (e := D.n) (α t) (β t) 0) g =
      ptsIntegral (e := D.n) (mCoordIdeal D.y) (fun _ z => Real.log ((muReg X.H X.S B t).h z)) g := by
    intro g
    rw [mixW_zero]
    exact ptsIntegral_congr _ (fun j z hz => (hmu j z hz).symm) g
  refine ⟨?_, ?_⟩
  · show ptsIntegral (mCoordIdeal D.y) (X.omN B 1 q t) (fun z => X.Cd.cuspWeight z / 2) = _
    rw [ptsIntegral_pencil hQ hα hβ _ hintU 1 (1 / (q : ℝ)) (hom q hq)]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i = 0
    · subst hi
      simp [hmix0]
    · simp only [hi, ↓reduceIte]
      ring
  · show geomDeg (mCoordIdeal D.y) (X.NbarQ B 1 q t) D.n / (q : ℝ) ^ D.n = _
    unfold geomDeg
    rw [ptsIntegral_pencil hQ hα hβ _ hint1 (q : ℝ) 1 (hpot q hq), Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [OmNPoly.rescale_mul_div_pow _ _ _ _ _ hq0 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
    by_cases hi0 : i = 0
    · subst hi0
      simp only [↓reduceIte, hmix0, Nat.choose_zero_right, Nat.cast_one, one_mul]
    · simp only [hi0, ↓reduceIte]
end OmNPoly
end GroundTheory.Heights₂.Heights.LowerBoundFree
