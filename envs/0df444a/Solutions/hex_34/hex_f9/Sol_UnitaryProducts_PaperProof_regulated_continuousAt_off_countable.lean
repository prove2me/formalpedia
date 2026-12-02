-- Prove2me | solution 1 for UnitaryProducts.PaperProof.regulated_continuousAt_off_countable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:11:04.086427+00:00
-- url     : https://prove2.me/submissions/4bea46f2-d15c-481f-b339-8958c566dd5a

module
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_a6.hex_09.Def_UnitaryProducts_PaperProof_RotatingFrame
public import Theorems.hex_92.hex_0f.Thm_UnitaryProducts_Regulated_translate_to_zero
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
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {H : ℝ → 𝕄} {a b : ℝ}
    (hab : a ≤ b) (hH : IsRegulated H a b) :
    ∃ E : Set ℝ, E.Countable ∧ ∀ t ∈ Ioo a b, t ∉ E → ContinuousAt H t := by
  let F := fun t ↦ H (t + a)
  let D := {t ∈ Icc 0 (b - a) | ¬ ContinuousWithinAt F (Icc 0 (b - a)) t}
  have hD : D.Countable := hH.translate_to_zero.countable_not_continuousWithinAt
    (sub_nonneg.mpr hab)
  refine ⟨(fun t ↦ t + a) '' D, hD.image _, fun t ht hn ↦ ?_⟩
  have ht' : t - a ∈ Ioo 0 (b - a) := ⟨sub_pos.mpr ht.1, by linarith [ht.2]⟩
  have hnot : t - a ∉ D := fun h ↦ hn ⟨t - a, h, sub_add_cancel t a⟩
  have hc : ContinuousWithinAt F (Icc 0 (b - a)) (t - a) :=
    not_not.mp (fun h ↦ hnot ⟨Ioo_subset_Icc_self ht', h⟩)
  have hc' := hc.continuousAt (Icc_mem_nhds ht'.1 ht'.2)
  have hshift : ContinuousAt (fun x : ℝ ↦ x - a) t := continuousAt_id.sub continuousAt_const
  simpa only [F, Function.comp_def, sub_add_cancel] using ContinuousAt.comp (f := fun x : ℝ ↦ x -
    a) (x := t) hc' hshift
end UnitaryProducts.PaperProof
