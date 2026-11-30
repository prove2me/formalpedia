-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TorsOff.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:43:39.495234+00:00
-- url     : https://prove2.me/submissions/037b6a74-e31c-467e-8bb3-6bc2eac8e504

import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_5b.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_KernelsMatrix
import Definitions.hex_8e.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_AssemblyAnalytic
import Definitions.hex_84.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_FactorialBounds_Assembly
import Definitions.hex_72.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HasSumPolyDerivMulProdAddMatrix
import Definitions.hex_90.hex_12.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFundamentalDomainMeanNormSqThetaChar
import Definitions.hex_b7.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsUnitOfLagrangian
import Definitions.hex_1e.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_CoordSiegel
import Definitions.hex_1e.hex_55.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_NullZero
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_8a.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ThetaZeroDivisorJetBound
import Theorems.hex_a9.hex_68.Thm_GlobalTheory_CompanionTheory_TorsOff_proj_surjective
import Theorems.hex_d6.hex_e5.Thm_GlobalTheory_CompanionTheory_TorsOff_proj_eq_iff
import Theorems.hex_ed.hex_bb.Thm_GlobalTheory_CompanionTheory_TorsOff_norm_coe_eq_infDist
import Theorems.hex_fc.hex_78.Thm_GlobalTheory_CompanionTheory_TorsOff_proj_mem_zeroSet
import Theorems.hex_0d.hex_16.Thm_GlobalTheory_CompanionTheory_TorsOff_isClosed_zeroSet
import Theorems.hex_22.hex_88.Thm_GlobalTheory_CompanionTheory_TorsOff_volume_zeroSet
import Theorems.hex_d7.hex_8d.Thm_GlobalTheory_CompanionTheory_TorsOff_natCast_smul_map
import Theorems.hex_ac.hex_7e.Thm_GlobalTheory_CompanionTheory_TorsOff_proj_mem_torsion_iff
import Theorems.hex_7e.hex_f5.Thm_GlobalTheory_CompanionTheory_TorsOff_eventually_exists_off
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_4e.hex_66.Thm_GroundTheory_Global_gaussianSchwartz_apply
import Theorems.hex_35.hex_09.Thm_P2M_GroundTheory_Heights__Heights_BoundedHomogeneousZero_full_ef63a293944f
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_73.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_GaussianSum_full_da70242a602d
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_3f.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_MonomialNormLowerBound_full_cdcb0e9a3e5b
import Theorems.hex_3b.hex_3e.Thm_P2M_GroundTheory_Heights__Heights_PlueckerKernel_full_0e215ab8bdc7
import Theorems.hex_cf.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_PlueckerNormSq_full_625fc931aa02
import Theorems.hex_32.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_PlueckerUnitBound_full_219efb4e39c1
import Theorems.hex_db.hex_56.Thm_P2M_GroundTheory_Heights__Heights_RootsOfUnityDense_full_0509397123d1
import Theorems.hex_fe.hex_e6.Thm_P2M_GroundTheory_Heights__Heights_SlopeParameterChoice_full_e66365b0f0a4
import Theorems.hex_32.hex_69.Thm_P2M_GroundTheory_Heights__Heights_SupOfOrthonormalSum_full_452e380f2703
import Theorems.hex_9b.hex_21.Thm_P2M_GroundTheory_Heights__Heights_ThetaBound_full_73403fc592fe
import Theorems.hex_44.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_ThetaMean_full_421522b84ac5
import Theorems.hex_68.hex_61.Thm_P2M_GroundTheory_Heights__Heights_ThirdDifferenceConstant_full_f6296b5c1fce
import Theorems.hex_21.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_TorsionEquidistribution_full_debeaa3e0da5
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] GroundTheory.Global.gaussianSchwartz_apply
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TorsOff
variable {n g : ℕ} {Λ : Submodule ℤ (Fin g → ℂ)} {θ : (Fin g → ℂ) → ℂ}
  {L : (Fin n → ℝ) ≃ₗ[ℝ] (Fin g → ℂ)}
namespace GlobalTheory.CompanionTheory.TorsOff
theorem _root_.solution (hn : 0 < n) (c₀ : ℝ) (hθ : Differentiable ℂ θ) (hw : ∃ w, θ w ≠ 0)
    (hL : ∀ p, L p ∈ Λ ↔ ∃ k : Fin n → ℤ, p = fun α => (k α : ℝ))
    (hΛ : ∀ l ∈ Λ, ∀ w, θ (w + l) = 0 ↔ θ w = 0) (hc : ∃ k : ℤ, c₀ = k / 2) :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ (Ix : Type) [Fintype Ix] (r : Ix → Fin g → ℂ),
      (∀ i, (m : ℂ) • r i ∈ Λ ∧ θ (r i) ≠ 0) →
      (∀ w : Fin g → ℂ, (m : ℂ) • w ∈ Λ → θ w ≠ 0 → ∃! i, w - r i ∈ Λ) →
      Nonempty Ix ∧ Fintype.card Ix ≤
        3 * {i | (1 / 4 : ℝ) ≤
          Metric.infDist (L.symm (r i) ⟨0, hn⟩ + c₀) (Set.range ((↑) : ℤ → ℝ))}.ncard := by
  obtain ⟨w, hw⟩ := hw
  have hfull := TorsionEquidistribution.full n hn (zeroSet θ L) c₀
    (isClosed_zeroSet hθ.continuous hL hΛ) (volume_zeroSet hθ hw hL hΛ) hc
  filter_upwards [hfull, eventually_exists_off (L := L) hθ.continuous hw]
  rintro m h1 ⟨p, hp1, hp2⟩ Ix _ r hr hu
  have hmp : (m : ℂ) • L p ∈ Λ := by
    rw [natCast_smul_map]
    exact (hL _).2 hp1
  refine ⟨?_, ?_⟩
  · obtain ⟨i, -, -⟩ := hu (L p) hmp hp2
    exact ⟨i⟩
  let f : Ix → Fin n → AddCircle (1 : ℝ) := fun i => proj (L.symm (r i))
  have hinj : Function.Injective f := by
    intro i j hij
    obtain ⟨k, hk⟩ := proj_eq_iff.1 hij
    have hmem : r i - r j ∈ Λ := by
      have h2 := (hL _).2 ⟨k, hk⟩
      simpa using h2
    obtain ⟨i', -, huniq⟩ := hu (r i) (hr i).1 (hr i).2
    rw [huniq i (by simp), huniq j hmem]
  have hrange : Set.range f = torusTorsion n m \ zeroSet θ L := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [proj_mem_torsion_iff hL]
        simpa using (hr i).1
      · rw [proj_mem_zeroSet hL hΛ]
        simpa using (hr i).2
    · rintro ⟨hx1, hx2⟩
      obtain ⟨q, rfl⟩ := proj_surjective x
      rw [proj_mem_torsion_iff hL] at hx1
      rw [proj_mem_zeroSet hL hΛ] at hx2
      obtain ⟨i, hi, -⟩ := hu (L q) hx1 hx2
      refine ⟨i, (proj_eq_iff (p := q) (q := L.symm (r i))).2 ((hL _).1 ?_) |>.symm⟩
      simpa using hi
  have hcard : Fintype.card Ix = (torusTorsion n m \ zeroSet θ L).ncard := by
    rw [← hrange, ← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ,
      Nat.card_eq_fintype_card]
  have hnorm : ∀ i, ‖f i ⟨0, hn⟩ + (c₀ : AddCircle (1 : ℝ))‖ =
      Metric.infDist (L.symm (r i) ⟨0, hn⟩ + c₀) (Set.range ((↑) : ℤ → ℝ)) := by
    intro i
    rw [← norm_coe_eq_infDist, AddCircle.coe_add]
    rfl
  have hgood : {x ∈ torusTorsion n m \ zeroSet θ L |
        (1 / 4 : ℝ) ≤ ‖x ⟨0, hn⟩ + (c₀ : AddCircle (1 : ℝ))‖} =
      f '' {i | (1 / 4 : ℝ) ≤
        Metric.infDist (L.symm (r i) ⟨0, hn⟩ + c₀) (Set.range ((↑) : ℤ → ℝ))} := by
    ext x
    constructor
    · rintro ⟨hx, hx2⟩
      rw [← hrange] at hx
      obtain ⟨i, rfl⟩ := hx
      exact ⟨i, by simpa only [Set.mem_setOf_eq, ← hnorm] using hx2, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨hrange ▸ Set.mem_range_self i, ?_⟩
      rw [hnorm]
      exact hi
  rw [hgood, Set.ncard_image_of_injective _ hinj] at h1
  rw [hcard]
  exact h1
end GlobalTheory.CompanionTheory.TorsOff
