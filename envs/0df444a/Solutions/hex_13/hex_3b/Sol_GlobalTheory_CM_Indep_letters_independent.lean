-- Prove2me | solution 1 for GlobalTheory.CM.Indep.letters_independent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:54:03.954002+00:00
-- url     : https://prove2.me/submissions/1841f0ce-d635-46da-83cc-242e91b383f3

import Mathlib
import Definitions.hex_fb.hex_eb.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_ConclusionsAtIdentity
import Definitions.hex_fc.hex_56.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IntegralTangentVectorCoordinates
import Definitions.hex_30.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieAlgebraEigenDecompositionCMSignatureStatement
import Definitions.hex_15.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ISupRangeDifferentialEqTopOfJointlyOntoStatement
import Definitions.hex_67.hex_74.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_InjectiveOfSumEq
import Theorems.hex_5e.hex_18.Thm_GlobalTheory_CM_Indep_iSupIndep_of_sum_le
import Theorems.hex_9c.hex_75.Thm_GlobalTheory_CM_Indep_sum_finrank_eq
import Theorems.hex_cf.hex_bb.Thm_GlobalTheory_CM_Indep_injective_of_sum_eq
import Theorems.hex_1e.hex_1d.Thm_GlobalTheory_CM_Indep_map_eigLat_le
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_49.hex_69.Thm_GlobalTheory_IsSymplecticBasisOfType_finrank_eq
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_3d.hex_b6.Thm_GlobalTheory_T_iSup_range_differential_eq_top_of_jointly_onto
import Theorems.hex_f3.hex_a4.Thm_GlobalTheory_T_lieAlgebra_eigenDecomposition_CM_signature
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
noncomputable section
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.Indep
namespace GlobalTheory.CM.Indep
theorem _root_.solution : ThetaUnifAV → Out.Laws → IndSt := by
  intro hU hL E _ _ _ H K _ _ ρ σ₁ p q X FA FB M hM N
  classical
  haveI : Finite (𝓞 E →+* 𝓞 K) := (Nat.card_pos_iff.1 (X.split ▸ Module.finrank_pos)).2
  haveI := Fintype.ofFinite (𝓞 E →+* 𝓞 K)
  have hρ : ρ ≠ 0 := fun h => by
    have := X.ρ_sq
    rw [h] at this
    exact H.d_prime.ne_zero (by simpa using this)
  have hsq : ∀ τ : 𝓞 E →+* 𝓞 K, τ H.rt = -ρ ↔ ¬ τ H.rt = ρ := fun τ => by
    have e : τ H.rt ^ 2 = ρ ^ 2 := by rw [← map_pow, H.rt_sq, X.ρ_sq]; simp
    refine ⟨fun h h' => hρ ?_, fun h => (sq_eq_sq_iff_eq_or_eq_neg.1 e).resolve_left h⟩
    have : (2 : 𝓞 K) * ρ = 0 := by linear_combination h - h'
    exact (mul_eq_zero.1 this).resolve_left two_ne_zero
  have hA : ∀ b : Bool, (∀ τ : 𝓞 E →+* 𝓞 K, latRank K ((FA b).eigLat (X.A b).t.act τ) =
        if τ H.rt = (if b then ρ else -ρ) then 1 else 0) ∧
      iSupIndep (fun τ : 𝓞 E →+* 𝓞 K =>
        Submodule.span K ((FA b).eigLat (X.A b).t.act τ : Set (Fin (FA b).P₀.g → K))) ∧
      ⨆ τ : 𝓞 E →+* 𝓞 K, Submodule.span K ((FA b).eigLat (X.A b).t.act τ : Set (Fin (FA b).P₀.g → K)) = ⊤ ∧
      (FA b).P₀.g = Module.finrank ℚ E / 2 := by
    rintro (_ | _)
    · obtain ⟨a, b, c, d, -⟩ := GlobalTheory.T.lieAlgebra_eigenDecomposition_CM_signature E H K ρ (X.A false) (FA false) 0 1 X.split X.typeM X.ρ_sq
      refine ⟨fun τ => ?_, b, c, by rw [(FA false).fib.1]; simpa using d⟩
      rw [a]
      by_cases h : τ H.rt = ρ
      · rw [if_pos h, if_neg (by simpa [hsq] using h)]
      · rw [if_neg h, if_pos (by simpa [hsq] using h)]
    · obtain ⟨a, b, c, d, -⟩ := GlobalTheory.T.lieAlgebra_eigenDecomposition_CM_signature E H K ρ (X.A true) (FA true) 1 0 X.split X.typeP X.ρ_sq
      refine ⟨fun τ => ?_, b, c, by rw [(FA true).fib.1]; simpa using d⟩
      rw [a]
      simp
  have hB : FB.P₀.g = Module.finrank ℚ E / 2 * (p + q) := by
    rw [FB.fib.1]
    exact (GlobalTheory.T.lieAlgebra_eigenDecomposition_CM_signature E H K ρ X.B FB p q X.split X.typeB X.ρ_sq).2.2.2.1
  have hsur : ⨆ j, LinearMap.range (M j) = ⊤ :=
    GlobalTheory.T.iSup_range_differential_eq_top_of_jointly_onto hU hL K X.B.pol FB σ₁ (Fin p ⊕ Fin q) (fun j => (X.A j.isLeft).pol) (fun j => FA j.isLeft) X.φ M
      inferInstance (fun j => (X.lin j).1) hM fun y => by
        obtain ⟨x, hx⟩ := X.onto y
        exact ⟨p + q, finSumFinEquiv.symm, fun m => x _, hx⟩
  have hdim : ∑ j : Fin p ⊕ Fin q, Module.finrank K (Fin (FA j.isLeft).P₀.g → K) =
      Module.finrank K (Fin FB.P₀.g → K) := by
    simp [(hA _).2.2.2, hB, mul_comm]
  have hinj := injective_of_sum_eq hsur hdim
  have hspan : ∀ x, Submodule.span K (N x : Set (Fin FB.P₀.g → K)) =
      (Submodule.span K ((FA x.1.isLeft).eigLat (X.A x.1.isLeft).t.act x.2 : Set _)).map (M x.1) := fun x => by
    rw [Submodule.map_span]
    rfl
  have hrk : ∀ x, latRank K (N x) = latRank K ((FA x.1.isLeft).eigLat (X.A x.1.isLeft).t.act x.2) := fun x => by
    rw [latRank, hspan]
    exact (Submodule.equivMapOfInjective _ (hinj x.1) _).finrank_eq.symm
  have htop : ⨆ x, Submodule.span K (N x : Set (Fin FB.P₀.g → K)) = ⊤ := by
    rw [iSup_prod, ← hsur]
    refine iSup_congr fun j => ?_
    rw [← Submodule.map_top, ← (hA j.isLeft).2.2.1, Submodule.map_iSup]
    exact iSup_congr fun τ => hspan (j, τ)
  refine ⟨fun x => map_eigLat_le (X.lin x.1).2 (hM x.1) x.2, fun x => ?_, hinj, iSupIndep_of_sum_le htop ?_, htop⟩
  · rw [hrk, (hA _).1]
  · rw [← hdim, Fintype.sum_prod_type]
    refine le_of_eq (Finset.sum_congr rfl fun j _ => ?_)
    rw [← sum_finrank_eq (hA j.isLeft).2.1 (hA j.isLeft).2.2.1]
    exact Finset.sum_congr rfl fun τ _ => hrk (j, τ)
end GlobalTheory.CM.Indep
