-- Prove2me | solution 1 for PaperI.assembly_sharp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:57:18.293074+00:00
-- url     : https://prove2.me/submissions/10798134-6efb-4b62-8b36-12232e94a895

module
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement
public import Definitions.hex_07.hex_c4.Def_ErdosPaperI_Sharp

set_option autoImplicit true
@[expose] public section
public section
open PaperI
open scoped BigOperators
namespace PaperI
theorem _root_.solution (p q b i : ℕ) (hside : 1 ≤ b → 1 ≤ p) :
    ((p : ℝ) + q) ^ 2 / 6 + (p : ℝ) / 2 + (b : ℝ)
      ≤ ((p : ℝ) + q + b + i) ^ 2 / 6 + ((p : ℝ) + q + b + i) / 2 := by
  have hp : (0:ℝ) ≤ (p:ℝ) := by positivity
  have hq : (0:ℝ) ≤ (q:ℝ) := by positivity
  have hbn : (0:ℝ) ≤ (b:ℝ) := by positivity
  have hi : (0:ℝ) ≤ (i:ℝ) := by positivity
  rcases Nat.eq_zero_or_pos b with hb0 | hb1
  · subst hb0
    nlinarith [sq_nonneg (i:ℝ), mul_nonneg (add_nonneg hp hq) hi, hq, hi]
  · have hpR : (1:ℝ) ≤ (p:ℝ) := by exact_mod_cast hside hb1
    have hbR : (1:ℝ) ≤ (b:ℝ) := by exact_mod_cast hb1
    have hkey : (0:ℝ) ≤ (b:ℝ) + 2*(p:ℝ) + 2*(q:ℝ) - 3 := by nlinarith
    nlinarith [mul_nonneg hbn hkey, sq_nonneg (i:ℝ),
      mul_nonneg (add_nonneg hp hq) hi, mul_nonneg hbn hi, hq, hi]
end PaperI
