-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ThetaSpan.linearIndependent_of_law
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:23:06.825779+00:00
-- url     : https://prove2.me/submissions/26e7b33e-bec3-4f47-9e03-66a9f55b7d74

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_5d.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_FourierCoeffUnitCubeTranslateOfEntirePeriodic
import Definitions.hex_21.hex_53.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_EntirePeriodicEqZeroOfFourierCoeffEqZero
import Definitions.hex_2d.hex_65.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_CardLePowOfLinearIndependent
import Definitions.hex_b7.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsUnitOfLagrangian
import Definitions.hex_9c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_CardLePowOfLinearIndependentThetaPrincipal
import Definitions.hex_8b.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ThetaFunctionSupBound
import Theorems.hex_09.hex_f2.Thm_GlobalTheory_CompanionTheory_ThetaSpan_hh_sub_left
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaSpan
open Complex Matrix Filter Topology
variable {g : ℕ} {Hm : Matrix (Fin g) (Fin g) ℂ}
namespace GlobalTheory.CompanionTheory.ThetaSpan
theorem _root_.solution (Λ : Submodule ℤ (Fin g → ℂ))
    (huni : ∀ w : Fin g → ℂ, (∀ l : Λ, ∃ k : ℤ, (hh Hm w l).im = k) → w ∈ Λ)
    {J : Type} [Fintype J] (ρ : J → Fin g → ℂ) (hρ : ∀ a b, ρ a - ρ b ∈ Λ → a = b)
    (e : J → (Fin g → ℂ) → ℂ) (he : ∀ a, e a ≠ 0) (T : Λ → Fin g → ℂ)
    (A : Λ → (Fin g → ℂ) → ℂ) (hA : ∀ l w, A l w ≠ 0)
    (hlaw : ∀ a l w, e a (w + T l) = A l w * psi Hm Λ (ρ a) (Multiplicative.ofAdd l) * e a w) :
    LinearIndependent ℂ e := by
  classical
  have hinj : Function.Injective fun a => psi Hm Λ (ρ a) := by
    intro a b hab
    refine hρ a b (huni _ fun l => ?_)
    have h1 := DFunLike.congr_fun hab (Multiplicative.ofAdd l)
    simp only [psi, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd] at h1
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    refine ⟨n, ?_⟩
    rw [hh_sub_left, sub_im]
    have hpi : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero]
    have h2 : (((hh Hm (ρ a) l).im - (hh Hm (ρ b) l).im : ℝ) : ℂ) = (n : ℂ) := by
      apply mul_left_cancel₀ hpi
      push_cast
      linear_combination hn
    exact_mod_cast h2
  have hind : LinearIndependent ℂ (fun a (l : Multiplicative Λ) => psi Hm Λ (ρ a) l) :=
    (linearIndependent_monoidHom (Multiplicative Λ) ℂ).comp _ hinj
  rw [Fintype.linearIndependent_iff] at hind ⊢
  intro c hc a
  obtain ⟨w, hw⟩ : ∃ w, e a w ≠ 0 := by
    by_contra h
    push_neg at h
    exact he a (funext h)
  have key : ∀ w a, c a * e a w = 0 := by
    intro w
    apply hind (fun a => c a * e a w)
    funext l
    have h := congrFun hc (w + T (Multiplicative.toAdd l))
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hlaw] at h ⊢
    apply mul_left_cancel₀ (hA (Multiplicative.toAdd l) w)
    rw [mul_zero, ← h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [ofAdd_toAdd]
    ring
  exact (mul_eq_zero.1 (key w a)).resolve_right hw
end GlobalTheory.CompanionTheory.ThetaSpan
