-- Prove2me | solution 1 for UnitaryProducts.PaperProof.angularDistance_eq_of_phase_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:39:30.642977+00:00
-- url     : https://prove2.me/submissions/0fc11332-93b1-4845-bad3-a8333410910c

module
public import Definitions.hex_78.hex_83.Def_UnitaryProducts_Paper_SpectralWindow
public import Definitions.hex_fc.hex_d3.Def_UnitaryProducts_Paper_FineStepBounds
public import Definitions.hex_29.hex_4d.Def_UnitaryProducts_PaperProof_WalkBandGap
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open Complex Real Set
open UnitaryProducts UnitaryProducts.Paper
open scoped Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {θ φ x y : ℝ}
    (hθ : Complex.exp (-I * (θ : ℂ)) = Complex.exp (-I * (x : ℂ)))
    (hφ : Complex.exp (-I * (φ : ℂ)) = Complex.exp (-I * (y : ℂ))) :
    angularDistance θ φ = angularDistance x y := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hθ
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hφ
  have hn' : θ = x - (n : ℝ) * (2 * π) := by
    have hi := congrArg Complex.im hn
    simp at hi
    linarith
  have hm' : φ = y - (m : ℝ) * (2 * π) := by
    have hi := congrArg Complex.im hm
    simp at hi
    linarith
  have hdiff : θ - φ = (x - y) + (m - n) • (2 * π) := by
    rw [hn', hm']
    simp only [zsmul_eq_mul, Int.cast_sub]
    ring
  simp only [angularDistance, hdiff, toIcoMod_add_zsmul]
end UnitaryProducts.PaperProof
