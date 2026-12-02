-- Prove2me | solution 1 for UnitaryProducts.Prose.midpoint_bit_truncation_piecewise
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:44:43.224034+00:00
-- url     : https://prove2.me/submissions/91e3c8ae-d1b7-4215-a0d8-78559e3ef997

module
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_1b.hex_ba.Def_UnitaryProducts_Prose_ExactCorrection
public import Definitions.hex_a9.hex_8c.Def_UnitaryProducts_PaperProof_CorProducts
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Definitions.hex_4f.hex_63.Def_UnitaryProducts_Walks_BandMultiplicity
public import Definitions.hex_01.hex_cb.Def_UnitaryProducts_Prose_Fidelity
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
theorem _root_.solution (H : ℝ → 𝕄) (k n : ℕ)
    (s : ℕ → ℝ) (index : ℝ → Fin n) (hn : 0 < n)
    (hs : StrictMonoOn s (Iic n))
    (hindex : ∀ j (hj : j < n), ∀ t ∈ Ioo (s j) (s (j + 1)), index t = ⟨j, hj⟩) :
    (piecewiseData (fun t ↦ truncHerm k
      (H ((s (index t) + s ((index t : ℕ) + 1)) / 2))) (s 0) (s n)).1 := by
  refine ⟨n, s, (fun j ↦ truncHerm k (H ((s j + s (j + 1)) / 2))),
    hn, rfl, rfl, hs, ?_⟩
  intro j hj t ht
  dsimp only
  rw [hindex j hj t ht]
end UnitaryProducts.Prose
