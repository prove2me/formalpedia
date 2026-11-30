-- Prove2me | solution 1 for PositivityTheory.Xgn.JetKernelRank.loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:13:06.140589+00:00
-- url     : https://prove2.me/submissions/dfbf1ca3-68dd-42f9-b636-b3e6f8892a41

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_e1.hex_ec.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdAd
import Definitions.hex_b5.hex_70.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBGen
import Definitions.hex_29.hex_cd.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBSer
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FibreRankCompOfSurjective
import Definitions.hex_72.hex_df.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CubeDescendsAlongEtaleIsogeny
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_41.hex_61.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatAndSurjectiveOfIsFiniteAbelianEnd
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_e3.hex_54.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LocallyQuasiFiniteOfFiniteGeometricPoints
import Definitions.hex_5a.hex_98.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FormalGermDimensionUnique
import Definitions.hex_74.hex_fe.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GermCompOneAssocOfConstantCoeffZero
import Definitions.hex_6e.hex_70.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_KernelRankMultiplicationCharP
import Theorems.hex_69.hex_9e.Thm_PositivityTheory_Xgn_JetKernelRank_finrank_eq_mul_ker
import Theorems.hex_0f.hex_a0.Thm_PositivityTheory_Xgn_JetKernelRank_finrank_quot_add
import Theorems.hex_09.hex_92.Thm_PositivityTheory_Xgn_JetKernelRank_exists_quot
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.JetKernelRank
open Module
variable {k C : Type} [Field k] [CommRing C] [Algebra k C]
namespace PositivityTheory.Xgn.JetKernelRank
theorem _root_.solution (p : ℕ) [CharP k p] (χ : C →ₐ[k] k) (s : ℕ) : ∀ (V : Type) [AddCommGroup V] [Module k V] [Module C V]
    [IsScalarTower k C V] [FiniteDimensional k V], (∀ c, χ c = 0 → ∀ v : V, c ^ p • v = 0) →
    ∀ (T : Fin s → V →ₗ[k] V) (δ : Fin s → C → C), (∀ i c v, T i (c • v) = c • T i v + δ i c • v) →
    ∀ x : Fin s → C, (∀ i, χ (x i) = 0) → (∀ i j, χ (δ i (x j)) = if i = j then 1 else 0) →
    p ^ s ∣ finrank k V := by
  induction s with
  | zero => intros; simp
  | succ s ih =>
    intro V _ _ _ _ _ hV T δ hT x hx hδ
    let w : C := ∑ i ∈ Finset.range p, (1 - δ 0 (x 0)) ^ i
    have hw : ∀ v : V, (w * δ 0 (x 0)) • v = v := fun v => by
      have h1 := geom_sum_mul_neg (1 - δ 0 (x 0)) p
      rw [sub_sub_cancel] at h1
      have h2 := hV (1 - δ 0 (x 0)) (by rw [map_sub, hδ]; simp) v
      rw [h1, sub_smul, h2, one_smul, sub_zero]
    let X : V →ₗ[C] V := LinearMap.lsmul C V (x 0)
    let N := LinearMap.range X
    have a1 := finrank_eq_mul_ker p (X.restrictScalars k) (w • T 0) (fun v => by
      simp only [X, LinearMap.smul_apply, LinearMap.restrictScalars_apply, LinearMap.lsmul_apply, hT, smul_add,
        ← mul_smul, hw, mul_comm w]
      rw [mul_comm (δ 0 (x 0)), hw]) (by
      have : ∀ n (v : V), ((X.restrictScalars k) ^ n) v = x 0 ^ n • v := fun n => by
        induction n with
        | zero => simp
        | succ n ih => intro v; rw [pow_succ, Module.End.mul_apply, ih, pow_succ, mul_smul]; rfl
      ext v; rw [this, hV _ (hx 0)]; rfl)
    have a2 := (X.restrictScalars k).finrank_range_add_finrank_ker
    have a3 := finrank_quot_add (k := k) N
    have a4 : finrank k (LinearMap.range (X.restrictScalars k)) = finrank k N := by
      rw [LinearMap.range_restrictScalars]; rfl
    have a5 : finrank k V = p * finrank k (V ⧸ N) := by rw [a1]; congr 1; omega
    have b : ∀ j : Fin s, ∃ T' : (V ⧸ N) →ₗ[k] (V ⧸ N), ∀ v, T' (N.mkQ v) =
        N.mkQ ((T j.succ - (δ j.succ (x 0) * w) • T 0) v) := fun j => exists_quot N _ (by
      rintro _ ⟨v, rfl⟩
      refine ⟨(T j.succ - (δ j.succ (x 0) * w) • T 0) v, ?_⟩
      simp only [X, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.lsmul_apply, hT, smul_add, smul_sub,
        ← mul_smul]
      rw [mul_assoc _ w (δ 0 (x 0)), mul_smul _ (w * _), hw, mul_comm (x 0)]
      abel)
    choose T' hT' using b
    have : FiniteDimensional k (V ⧸ N) := Module.Finite.of_surjective (N.mkQ.restrictScalars k) N.mkQ_surjective
    have := ih (V ⧸ N) (fun c hc v => by
        obtain ⟨v, rfl⟩ := N.mkQ_surjective v
        rw [← map_smul, hV c hc, map_zero]) T' (fun j c => δ j.succ c - δ j.succ (x 0) * w * δ 0 c)
      (fun j c v => by
        obtain ⟨v, rfl⟩ := N.mkQ_surjective v
        rw [← map_smul N.mkQ, hT', hT', ← map_smul N.mkQ, ← map_smul N.mkQ, ← map_add]
        congr 1
        simp only [LinearMap.smul_apply, LinearMap.sub_apply, hT, smul_add, smul_sub, ← mul_smul, sub_smul]
        rw [mul_comm c]
        abel) (fun j => x j.succ) (fun j => hx _) (fun i j => by
        simp [hδ])
    rw [a5, pow_succ']
    exact mul_dvd_mul_left _ this
end PositivityTheory.Xgn.JetKernelRank
