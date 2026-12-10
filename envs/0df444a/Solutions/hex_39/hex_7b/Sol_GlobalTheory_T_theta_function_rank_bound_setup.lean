-- Prove2me | solution 1 for GlobalTheory.T.theta_function_rank_bound_setup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T08:14:32.629602+00:00
-- url     : https://prove2.me/submissions/3678cd58-862d-4900-bd6b-2be86a2c702c

import Mathlib
import Definitions.hex_05.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFunctionRankBoundSetup
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_84.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFunctionRankBoundSetupStatement
import Theorems.hex_ec.hex_c8.Thm_GlobalTheory_Degen_FormOnto_Rel_form
import Theorems.hex_4a.hex_60.Thm_GlobalTheory_Degen_FormalEmb_Rel_form
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_64.hex_c5.Thm_GlobalTheory_FormCorr_Rel_form
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_0e.hex_ad.Thm_GlobalTheory_IsSmoothBlowupSeq_single
import Theorems.hex_75.hex_c9.Thm_GlobalTheory_JetPlaceBound_jet_bound_place
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_b0.hex_21.Thm_GlobalTheory_Unif_PolyStep_Rel_form
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.SecJet GlobalTheory.CovTop
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K'' : Type) [Field K''] (σ : K'' →+* ℂ) (g r : ℕ) (hE : HermFam K'' (Fin r → K'')) (A : Over (Sp ℂ)) [GrpObj A] (L : LB A.left) (u : HolUnif A L g) (Hm : Matrix (Fin g) (Fin g) ℂ) (χ : u.Λ → ℂ) (Ef : LinearMap.BilinForm ℤ u.Λ) (N i : ℕ) (θ : Fin r → (Fin g → ℂ) → ℂ) (Fd : Set (Fin g → ℂ)) (ρ' : ℂ) (ρ0 : ℝ) (Y0 : Fin g → ℂ) (J : (Fin r → K'') →ₗ[K''] K'') (V : Submodule K'' (Fin r → K'')), 1 ≤ N → u.IsAH Hm χ → (∀ a, u.IsThetaFn Hm χ N (θ a)) → IsAddFundamentalDomain u.Λ Fd volume → (∀ a b : u.Λ, (Ef a b : ℝ) = (hermForm Hm a b).im) → Function.Bijective Ef → IsLeast {t | ∃ z ∈ u.Λ, z ≠ 0 ∧ t = √(hermForm Hm z z).re} ρ0 → (∀ a b, hE.form σ (Pi.single a 1) (Pi.single b 1) = (∫ z in Fd, starRingEnd ℂ (θ a z) * θ b z * (Real.exp (-(Real.pi * N * (hermForm Hm z z).re)) : ℝ)) / (((volume Fd).toReal * ‖ρ'‖ ^ 2 : ℝ) : ℂ)) → (∀ c ∈ V, σ (J c) * ρ' = iteratedDeriv i (fun t : ℂ => ∑ a, σ (c a) * θ a (t • Y0)) 0) → ρ' ≠ 0 → ∀ (q : ℕ) (v : Fin q → Fin r → K'') (c : Fin q → ℂ), (∀ a, v a ∈ V) → ‖∑ a, c a * σ (J (v a))‖ ^ 2 ≤ (jetBd g N i ρ0 * √(Real.pi * (hermForm Hm Y0 Y0).re) ^ i) ^ 2 * (∑ a, ∑ b, starRingEnd ℂ (c a) * c b * hE.form σ (v a) (v b)).re := by
  first | exact @GlobalTheory.JetPlaceBound.jet_bound_place | exact GlobalTheory.JetPlaceBound.jet_bound_place | (intros; apply GlobalTheory.JetPlaceBound.jet_bound_place <;> assumption)
end _root_.GlobalTheory.T
