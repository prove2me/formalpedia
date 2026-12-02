-- Prove2me | solution 1 for UnitaryProducts.Prose.scalar_corrector_resonant_forcing_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:45:05.408497+00:00
-- url     : https://prove2.me/submissions/696017f7-1df1-45dc-a1e2-1aa54e9f90d9

module
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_1b.hex_ba.Def_UnitaryProducts_Prose_ExactCorrection
public import Definitions.hex_a9.hex_8c.Def_UnitaryProducts_PaperProof_CorProducts
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Definitions.hex_4f.hex_63.Def_UnitaryProducts_Walks_BandMultiplicity
public import Definitions.hex_01.hex_cb.Def_UnitaryProducts_Prose_Fidelity
public import Theorems.hex_34.hex_d8.Thm_UnitaryProducts_Prose_scalar_corrector_resonant_obstruction


set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Complex Real Set Filter MeasureTheory Matrix
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Corrector UnitaryProducts.Dressed
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Prose
theorem _root_.solution {m : ℤ} (hm : m ≠ 0)
    (a : ℂ) (y : ℝ → ℂ)
    (hc : ContinuousOn y (Icc (-1 / 2 : ℝ) (1 / 2)))
    (hy : ∀ t ∈ Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt y
      ((t : ℂ) * a - I * (2 * π * m : ℝ) * y t) t)
    (hp : y (1 / 2) = y (-1 / 2)) : a = 0 := by
  have hz := (scalar_corrector_resonant_obstruction hm a y hc hy hp).2
  have hden : ((2 * π * m : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast mul_ne_zero (mul_ne_zero two_ne_zero pi_ne_zero) (Int.cast_ne_zero.mpr hm)
  have hfactor : -I * (-1 : ℂ)^m ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (zpow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  exact (mul_eq_zero.mp ((div_eq_zero_iff.mp hz).resolve_right hden)).resolve_left hfactor
end UnitaryProducts.Prose
