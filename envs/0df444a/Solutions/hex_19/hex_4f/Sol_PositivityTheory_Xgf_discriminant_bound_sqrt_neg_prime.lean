-- Prove2me | solution 1 for PositivityTheory.Xgf.discriminant_bound_sqrt_neg_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:50:46.877148+00:00
-- url     : https://prove2.me/submissions/d2847f89-10d5-4dea-9c13-56ad48b6e31e

import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_fa.hex_74.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_SqrtDiscriminantBoundsCmField
import Theorems.hex_51.hex_6e.Thm_PositivityTheory_Xgf_prime_dvd_trace_of_sq
import Theorems.hex_74.hex_7b.Thm_PositivityTheory_Xgf_traceMatrix_mul_leftMulMatrix
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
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



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open PositivityTheory PositivityTheory.Xgf
variable {O J : Type} [CommRing O] [Fintype J] [DecidableEq J]
namespace PositivityTheory.Xgf
theorem _root_.solution (b : Module.Basis J ℤ O) (d : ℕ) (hd : d.Prime) (r : O) (hr : r ^ 2 = -(d : O))
    (h0 : Algebra.discr ℤ b ≠ 0) : (d : ℤ) ^ Fintype.card J ≤ Algebra.discr ℤ b ^ 2 := by
  classical
  have hd0 : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne_zero
  have hent : ∀ i j, (d : ℤ) ∣ (Algebra.traceMatrix ℤ b * Algebra.leftMulMatrix b r) i j := by
    intro i j
    rw [traceMatrix_mul_leftMulMatrix b r i j]
    refine prime_dvd_trace_of_sq b d hd (b i * (r * b j)) (-((b i) ^ 2 * (b j) ^ 2)) ?_
    have e : (b i * (r * b j)) ^ 2 = (b i) ^ 2 * (b j) ^ 2 * r ^ 2 := by ring
    rw [e, hr]
    ring
  let C : Matrix J J ℤ := fun i j => (Algebra.traceMatrix ℤ b * Algebra.leftMulMatrix b r) i j / d
  have hTL : Algebra.traceMatrix ℤ b * Algebra.leftMulMatrix b r = (d : ℤ) • C := by
    ext i j
    simp only [C, Matrix.smul_apply, smul_eq_mul]
    exact (Int.mul_ediv_cancel' (hent i j)).symm
  have hL2 : (Algebra.leftMulMatrix b r).det ^ 2 = (-(d : ℤ)) ^ Fintype.card J := by
    rw [sq, ← Matrix.det_mul, ← map_mul, ← sq, hr]
    have e : (-(d : O)) = algebraMap ℤ O (-(d : ℤ)) := by simp
    rw [e, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Matrix.det_smul, Matrix.det_one,
      _root_.mul_one]
  have h1 : (Algebra.traceMatrix ℤ b * Algebra.leftMulMatrix b r).det ^ 2
      = ((d : ℤ) ^ Fintype.card J) ^ 2 * C.det ^ 2 := by
    rw [hTL, Matrix.det_smul]
    ring
  rw [Matrix.det_mul, mul_pow, hL2, ← Algebra.discr_def, neg_pow] at h1
  have key2 : Algebra.discr ℤ b ^ 2 * (-1) ^ Fintype.card J = (d : ℤ) ^ Fintype.card J * C.det ^ 2 := by
    apply mul_right_cancel₀ (pow_ne_zero (Fintype.card J) hd0)
    linear_combination h1
  have hdv : (d : ℤ) ^ Fintype.card J ∣ Algebra.discr ℤ b ^ 2 := by
    have h2 : (d : ℤ) ^ Fintype.card J ∣ Algebra.discr ℤ b ^ 2 * (-1) ^ Fintype.card J := ⟨_, key2⟩
    rcases neg_one_pow_eq_or ℤ (Fintype.card J) with h | h <;> rw [h] at h2 <;> simpa using h2
  exact Int.le_of_dvd (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h0))) hdv
end PositivityTheory.Xgf
