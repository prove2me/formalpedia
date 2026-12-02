-- Prove2me | solution 1 for UnitaryProducts.Prose.path_midpoint_error_of_hermitian_samples
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:44:46.299154+00:00
-- url     : https://prove2.me/submissions/9cad3360-2436-49d8-b80f-84b8ddb46b0a

module
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_1b.hex_ba.Def_UnitaryProducts_Prose_ExactCorrection
public import Definitions.hex_a9.hex_8c.Def_UnitaryProducts_PaperProof_CorProducts
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Definitions.hex_4f.hex_63.Def_UnitaryProducts_Walks_BandMultiplicity
public import Definitions.hex_01.hex_cb.Def_UnitaryProducts_Prose_Fidelity
public import Theorems.hex_6c.hex_fb.Thm_UnitaryProducts_Prose_midpoint_error_of_hermitian_samples
public import Theorems.hex_33.hex_5e.Thm_UnitaryProducts_Paper_checkpoints_rescale
public import Theorems.hex_97.hex_31.Thm_UnitaryProducts_Paper_osc_rescale
public import Theorems.hex_da.hex_8b.Thm_UnitaryProducts_Paper_regulated_rescale
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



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
theorem _root_.solution {H U : ℝ → 𝕄} {T : ℝ} (hT : 0 < T)
    (hreg : IsRegulated H 0 1)
    (hU : IsEvolution (fun t ↦ H (t / T)) U 0 T)
    (n : ℕ) (s : ℕ → ℝ) (hs : (variationCheckpoints H 1 n).2.1 s)
    (G : ℕ → 𝕄) (hG : ∀ j < n, (G j).IsHermitian) :
    ‖pieceProduct (scheduleDuration (fun j ↦ T * s j) n) G n - U T‖ ≤
      T * ((∑ j ∈ Finset.range n, ∫ x in s j..s (j + 1),
        ‖H x - H ((s j + s (j + 1)) / 2)‖) +
      ⨆ j : Fin n, ‖H ((s j + s (j + 1)) / 2) - G j‖) := by
  have hb := midpoint_error_of_hermitian_samples hT (regulated_rescale hT hreg)
    hU n (fun j ↦ T * s j) (checkpoints_rescale hT hs _) G hG
  have hm : ∀ j, (T * s j + T * s (j + 1)) / 2 / T =
      (s j + s (j + 1)) / 2 := fun j ↦ by field_simp
  rw [osc_rescale H hT n s] at hb
  simp only [hm] at hb
  rwa [mul_add]
end UnitaryProducts.Prose
