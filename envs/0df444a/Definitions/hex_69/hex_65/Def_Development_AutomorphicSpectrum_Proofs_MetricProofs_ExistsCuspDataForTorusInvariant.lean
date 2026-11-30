-- Prove2me | Definitions.hex_69.hex_65.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsCuspDataForTorusInvariant
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsCuspDataForTorusInvariant
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T14:39:32.835462+00:00
-- url     : https://prove2.me/theorems/6965611c-9630-5f15-8a4d-ae981a7892f4
-- title:
--   Exists Cusp Data For Torus Invariant
-- statement:
--   Definitions and structural lemmas for Exists Cusp Data For Torus Invariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsCuspDataForTorusInvariant.lean

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ca.hex_ea.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_CuspTieAt_normSq_pos
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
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
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.AnForm (levi)
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Cusp.Fake
def sqLen (v : Fin 2 → ℤ) : ℕ := (v 0 * v 0 + v 1 * v 1).toNat
theorem sqLen_cast (v : Fin 2 → ℤ) : (sqLen v : ℤ) = v 0 * v 0 + v 1 * v 1 :=
  Int.toNat_of_nonneg (by nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1)])
theorem ext2 {v w : Fin 2 → ℤ} (h0 : v 0 = w 0) (h1 : v 1 = w 1) : v = w := by
  funext i
  fin_cases i
  · exact h0
  · exact h1
theorem sqLen_ne_zero {v : Fin 2 → ℤ} (hv : v ≠ 0) : sqLen v ≠ 0 := by
  intro h
  have h2 := sqLen_cast v
  rw [h] at h2
  push_cast at h2
  have hre : v 0 = 0 := by nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1)]
  have him : v 1 = 0 := by nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1)]
  exact hv (ext2 hre him)
def sympForm : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ (fun v w => v 0 * w 1 - v 1 * w 0)
    (fun v v' w => by simp; ring) (fun n v w => by simp; ring)
    (fun v w w' => by simp; ring) (fun n v w => by simp; ring)
theorem sympForm_apply (v w : Fin 2 → ℤ) : sympForm v w = v 0 * w 1 - v 1 * w 0 := rfl
theorem card_le_one {I : Submodule ℤ (Fin 2 → ℤ)} (hI : IsIsoSub sympForm I) {ρ : ℕ} {v : Fin ρ → Fin 2 → ℤ}
    (hv : ∀ a, v a ∈ I) (hli : LinearIndependent ℤ v) : ρ ≤ 1 := by
  by_contra h
  push Not at h
  let a : Fin ρ := ⟨0, by omega⟩
  let b : Fin ρ := ⟨1, h⟩
  have hab : LinearIndependent ℤ ![v a, v b] := by
    have := hli.comp ![a, b] (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [a, b])
    convert this using 1
    funext i; fin_cases i <;> rfl
  have h2 := hI _ (hv a) _ (hv b)
  rw [sympForm_apply] at h2
  have hs := sqLen_cast (v a)
  have := (LinearIndependent.pair_iff.1 hab (-((v b) 0 * (v a) 0 + (v b) 1 * (v a) 1)) (sqLen (v a))
    (ext2 (by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      linear_combination (v b) 0 * hs - (v a) 1 * h2) (by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      linear_combination (v b) 1 * hs + (v a) 0 * h2))).2
  exact sqLen_ne_zero (hli.ne_zero a) (by exact_mod_cast this)
def cx (v : Fin 2 → ℤ) : ℂ := ⟨v 0, v 1⟩
theorem cx_add (v w : Fin 2 → ℤ) : cx (v + w) = cx v + cx w := by
  apply Complex.ext <;> simp [cx]
theorem cx_smul (a : ℤ) (v : Fin 2 → ℤ) : cx (a • v) = (a : ℂ) * cx v := by
  apply Complex.ext <;> simp [cx]
theorem normSq_cx (v : Fin 2 → ℤ) : Complex.normSq (cx v) = (v 0 : ℝ) ^ 2 + (v 1 : ℝ) ^ 2 := by
  rw [cx, Complex.normSq_mk]
  ring
theorem cx_injective {v : Fin 2 → ℤ} (h : cx v = 0) : v = 0 := by
  have h0 := congrArg Complex.re h
  have h1 := congrArg Complex.im h
  simp only [cx, Complex.zero_re, Complex.zero_im] at h0 h1
  exact ext2 (by exact_mod_cast h0) (by exact_mod_cast h1)
section Cusp
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
  {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
theorem codim_pos (D : ComponentData II Ψ K J Ω E) : 1 ≤ D.N - D.j := by
  have := D.j_le; have := D.two_le_N; omega
def scaledCusp (D : ComponentData II Ψ K J Ω E) (l : ((Σ k, J k) → ℂ) → ℝ)
    (hl : ∀ z ∈ D.Xo, ∀ c : K → ℂ, (∀ k, c k ≠ 0) → l (torusSmul c z) = l z) :
    CuspData D ℤ (Fin 2 → ℤ) where
  rank := 2
  basis := Pi.basisFun ℤ (Fin 2)
  form := sympForm
  alt v := by rw [sympForm_apply]; ring
  unimod := by
    have : (Matrix.of fun a b => sympForm (Pi.basisFun ℤ (Fin 2) a) (Pi.basisFun ℤ (Fin 2) b)).det = 1 := by
      rw [Matrix.det_fin_two]
      simp [sympForm_apply]
    rw [this]
    exact isUnit_one
  emb _ := Int.castRingHom ℂ
  normSq z v := (1 + (Fintype.card Ψ : ℝ) * ((D.N - D.j : ℕ) : ℝ) * Real.exp (l z) ^ 2) *
    Complex.normSq (cx v)
  normSq_pos _ _ v hv := mul_pos (by positivity)
    (Complex.normSq_pos.2 fun h => hv (cx_injective h))
  form_le z _ v w := by
    have h1 : ((sympForm v w : ℤ) : ℝ) ^ 2 ≤ Complex.normSq (cx v) * Complex.normSq (cx w) := by
      rw [sympForm_apply, normSq_cx, normSq_cx]
      push_cast
      nlinarith [sq_nonneg ((v 0 : ℝ) * w 0 + v 1 * w 1)]
    have h2 : 0 ≤ (Fintype.card Ψ : ℝ) * ((D.N - D.j : ℕ) : ℝ) * Real.exp (l z) ^ 2 := by positivity
    refine h1.trans (mul_le_mul ?_ ?_ (Complex.normSq_nonneg _) ?_)
    · nlinarith [Complex.normSq_nonneg (cx v)]
    · nlinarith [Complex.normSq_nonneg (cx w)]
    · exact mul_nonneg (by positivity) (Complex.normSq_nonneg _)
  lie z _ v _ := (Real.exp (l z) : ℂ) * cx v
  lie_add _ _ v w := by funext c; simp [cx_add, mul_add]
  lie_smul _ _ a v := by
    funext c
    simp only [Pi.smul_apply, smul_eq_mul, cx_smul, eq_intCast]
    ring
  lie_le z _ v := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, norm_mul, mul_pow,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.sq_norm]
    nlinarith [Complex.normSq_nonneg (cx v)]
  inj z _ τ I hI ρ v hv hli := by
    have hρ := card_le_one hI hv hli
    haveI : Subsingleton (Fin ρ) := Fin.subsingleton_iff_le_one.2 hρ
    refine (linearIndependent_subsingleton_index_iff _).2 fun a h => ?_
    have h0 := congrFun h ⟨0, codim_pos D⟩
    simp only [Pi.zero_apply, mul_eq_zero, Complex.ofReal_eq_zero, Real.exp_ne_zero, false_or] at h0
    exact hli.ne_zero a (cx_injective h0)
  torus z hz c hc := by
    constructor
    · funext v; simp only [hl z hz c hc]
    · funext τ v c'; simp only [hl z hz c hc]
end Cusp
end GlobalTheory.CompanionTheory.Ar.Cusp.Fake


