-- Prove2me | solution 1 for UnitaryProducts.Paper.checkpoints_rescale
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:23:04.201838+00:00
-- url     : https://prove2.me/submissions/98251912-08e6-43b5-84a9-b05b060c975b

module
public import Definitions.hex_aa.hex_24.Def_UnitaryProducts_Paper_EvolutionAndFineSteps
public import Definitions.hex_a7.hex_60.Def_UnitaryProducts_Paper_OneVariable
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal Pointwise
open Complex Set MeasureTheory Filter
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
omit [NeZero d]
namespace UnitaryProducts.Paper
theorem _root_.solution {H : ℝ → 𝕄} {T : ℝ} (hT : 0 < T) {n : ℕ} {s : ℕ → ℝ}
    (hs : (variationCheckpoints H 1 n).2.1 s) (G : ℝ → 𝕄) :
    (variationCheckpoints G T n).2.1 (fun j ↦ T * s j) :=
  ⟨fun _ _ hab ↦ mul_le_mul_of_nonneg_left (hs.1 hab) hT.le,
    by simp only [hs.2.1, mul_zero], by simp only [hs.2.2, mul_one]⟩
end UnitaryProducts.Paper
