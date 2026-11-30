-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Sl.Jump.lefschetz_direction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:04:43.392646+00:00
-- url     : https://prove2.me/submissions/3a5be99c-a7c9-4dea-9e26-af7587d668e3

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_38.hex_11.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_LevelThreeSeparatesTangents
import Definitions.hex_c9.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ThetaDerivativeBound
import Theorems.hex_34.hex_70.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Jump_analyticOrderAt_eq_iff
import Theorems.hex_bf.hex_d1.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Jump_order_of_product
import Theorems.hex_a4.hex_03.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Jump_IsTheta_mul
import Theorems.hex_e9.hex_b4.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Jump_IsTheta_pow
import Theorems.hex_be.hex_1f.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Jump_exists_pair
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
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
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.Jump
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
namespace GlobalTheory.CompanionTheory.Ar.Sl.Jump
theorem _root_.solution {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] {P : RigLB G} {z : Sp ℂ ⟶ S} {g : ℕ} (a : ArchFrame P z g) : (∀ l l' : a.u.Λ, ∃ k : ℤ, (a.herm l l').im = k) → (∀ w : Fin g → ℂ, (∀ l : a.u.Λ, ∃ k : ℤ, (a.herm w l).im = k) → w ∈ a.u.Λ) → (∀ l l' : a.u.Λ, a.χ (l + l') = a.χ l * a.χ l' * Complex.exp (Real.pi * Complex.I * (a.herm l l').im)) → ∀ (θ : (Fin g → ℂ) → ℂ) (v : Fin g → ℂ) (n' i : ℕ), a.IsTheta 1 θ → θ ≠ 0 → v ≠ 0 → i ≤ n' → ∃ F, a.IsTheta (3 * n') F ∧ (∀ k < i, iteratedDeriv k (fun τ : ℂ => F (τ • v)) 0 = 0) ∧ iteratedDeriv i (fun τ : ℂ => F (τ • v)) 0 ≠ 0 := by
  intro _ _ _ θ v n' i hθ h0 hv hi
  obtain ⟨s₀, s₁, h₀, h₁, e₀, e₁, e₂⟩ := exists_pair a hθ h0 hv
  have hF := IsTheta.mul a (IsTheta.pow a h₀ (n' - i)) (IsTheta.pow a h₁ i)
  have hn : 3 * (n' - i) + 3 * i = 3 * n' := by omega
  rw [hn] at hF
  refine ⟨_, hF, ?_⟩
  have hline : Differentiable ℂ (fun τ : ℂ => τ • v) := differentiable_id.smul_const v
  have hφ : Differentiable ℂ (fun τ : ℂ => s₀ (τ • v)) := h₀.1.comp hline
  have hψ : Differentiable ℂ (fun τ : ℂ => s₁ (τ • v)) := h₁.1.comp hline
  have hd : deriv (fun τ : ℂ => s₁ (τ • v)) 0 = fderiv ℂ s₁ 0 v := by
    have h1 : HasDerivAt (fun τ : ℂ => τ • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const v
    have h2 : HasFDerivAt s₁ (fderiv ℂ s₁ 0) ((0 : ℂ) • v) := by
      simpa using (h₁.1 0).hasFDerivAt
    exact (h2.comp_hasDerivAt (0 : ℂ) h1).deriv
  have ho := order_of_product hφ hψ (by simpa using e₀) (by simpa using e₁) (by rwa [hd]) (n' - i) i
  have han : AnalyticAt ℂ ((fun τ : ℂ => s₀ (τ • v)) ^ (n' - i) * (fun τ : ℂ => s₁ (τ • v)) ^ i) 0 :=
    ((hφ.analyticAt 0).pow _).mul ((hψ.analyticAt 0).pow _)
  exact (analyticOrderAt_eq_iff han i).1 ho
end GlobalTheory.CompanionTheory.Ar.Sl.Jump
