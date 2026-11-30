-- Prove2me | solution 2 for OAI.SingleFold.PellAnalytics.quotient_error
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-19T18:36:57.355+00:00
-- url     : https://prove2.me/submissions/d545fa28-f519-44ff-854c-603fda80f44b

-- Generated from openai/math@1581d4c lean/OAI/NumberTheory/SingleFold/Pell.lean:L173-L200
-- (upload_full_project.md Phase 4): solution for node OAI.SingleFold.PellAnalytics.quotient_error. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` has its type (`type_of%`) and is proved by it.
import Mathlib
import Definitions.hex_5c.hex_db.Def_SingleFold
import Definitions.hex_67.hex_10.Def_OAI_NumberTheory_SingleFold_PolynomialCompiler
import Definitions.hex_2e.hex_ce.Def_OAI_NumberTheory_SingleFold_RationalCodes
import Definitions.hex_7a.hex_75.Def_OAI_NumberTheory_SingleFold_EllipticCoordinates
import Definitions.hex_9b.hex_3c.Def_OAI_NumberTheory_SingleFold_FunctionalCompiler
import Definitions.hex_ff.hex_f3.Def_OAI_NumberTheory_SingleFold_DescentMap
import Definitions.hex_1c.hex_92.Def_OAI_NumberTheory_SingleFold_SquareSupport
import Definitions.hex_3c.hex_a8.Def_OAI_NumberTheory_SingleFold_LocalDescent
import Definitions.hex_24.hex_2d.Def_OAI_NumberTheory_SingleFold_EllipticHeight
import Definitions.hex_bd.hex_5a.Def_OAI_NumberTheory_SingleFold_QuadraticHeight
import Definitions.hex_4f.hex_47.Def_OAI_NumberTheory_SingleFold_FiniteGeneration
import Definitions.hex_b6.hex_d8.Def_OAI_NumberTheory_SingleFold_Rank
import Definitions.hex_94.hex_62.Def_OAI_NumberTheory_SingleFold_Duplication
import Definitions.hex_2f.hex_81.Def_OAI_NumberTheory_SingleFold_Torsion
import Definitions.hex_93.hex_d5.Def_OAI_NumberTheory_SingleFold_EllipticGrowth
import Definitions.hex_3c.hex_2c.Def_OAI_NumberTheory_SingleFold_Pell

-- ---- from OAI.NumberTheory.SingleFold.Pell ----
namespace OAI

namespace SingleFold.PellPower

variable {a : ℕ} (ha : 1 < a)

end SingleFold.PellPower

namespace SingleFold.PellAnalytics
lemma reciprocal_binomial (z : ℝ) (hz : 0≤z) (n : ℕ) :
    (1+z)^n*(1-(n:ℝ)*z)≤1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [pow_succ]
    have hh : 0≤(1+z)^n*((n:ℝ)+1)*z^2 := by positivity
    nlinarith only [ih,hh]
lemma binomial_error (z : ℝ) (hz : 0≤z) (n : ℕ) (hn : (n:ℝ)*z<1) :
    (1+z)^n-1≤(n:ℝ)*z/(1-(n:ℝ)*z) := by
  apply (le_div_iff₀ (by linarith)).mpr
  nlinarith only [reciprocal_binomial z hz n]

lemma quotient_error {b n c u : ℕ} (hu : (c+1)*(n+1)+4≤u)
    (hc : b^n≤c) {F H : ℝ} (_hH : 0<H)
    (hlo : (b:ℝ)^n≤F/H)
    (hhi : F/H≤(b:ℝ)^n*(1+1/(2*(u:ℝ)-1))^n) :
    0≤F/H-(b:ℝ)^n ∧ F/H-(b:ℝ)^n<1 := by
  have hu' : ((c:ℝ)+1)*((n:ℝ)+1)+4≤u := by exact_mod_cast hu
  have hc' : (b:ℝ)^n≤c := by exact_mod_cast hc
  have hn : (0:ℝ)≤n := by positivity
  have hcn : (0:ℝ)≤c := by positivity
  have hd : 0<2*(u:ℝ)-1 := by nlinarith
  have hdn : 0<2*(u:ℝ)-1-n := by nlinarith
  have hz : 0≤1/(2*(u:ℝ)-1) := by positivity
  have hnz : (n:ℝ)*(1/(2*(u:ℝ)-1))<1 := by
    rw [mul_one_div,div_lt_one hd]
    linarith
  have he := binomial_error _ hz n hnz
  have hh := mul_le_mul_of_nonneg_left he (show 0≤(b:ℝ)^n by positivity)
  have heq : (b:ℝ)^n*((n:ℝ)*(1/(2*(u:ℝ)-1))/(1-(n:ℝ)*(1/(2*(u:ℝ)-1))))=
      (b:ℝ)^n*n/(2*(u:ℝ)-1-n) := by
    field_simp
  rw [heq] at hh
  have hb : F/H-(b:ℝ)^n≤(b:ℝ)^n*n/(2*(u:ℝ)-1-n) := by nlinarith only [hh,hhi]
  have hbc : (b:ℝ)^n*n/(2*(u:ℝ)-1-n)≤(c:ℝ)*n/(2*(u:ℝ)-1-n) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc' hn) hdn.le
  have hcq : (c:ℝ)*n/(2*(u:ℝ)-1-n)<1 := by
    rw [div_lt_one hdn]
    nlinarith
  exact ⟨sub_nonneg.mpr hlo,lt_of_le_of_lt (hb.trans hbc) hcq⟩
end SingleFold.PellAnalytics

namespace SingleFold.PellSystem
end SingleFold.PellSystem

end OAI

-- ---- platform node ----
open OAI OAI.SingleFold OAI.SingleFold.PellAnalytics


theorem solution : type_of% @_root_.OAI.SingleFold.PellAnalytics.quotient_error := @_root_.OAI.SingleFold.PellAnalytics.quotient_error
