-- Prove2me | solution 1 for UnitaryProducts.PaperProof.frameIntegral_deriv_ae
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:12:58.125426+00:00
-- url     : https://prove2.me/submissions/8fa162eb-2362-48c1-82fb-4dd480983f18

module
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_a6.hex_09.Def_UnitaryProducts_PaperProof_RotatingFrame
public import Theorems.hex_db.hex_1c.Thm_UnitaryProducts_PaperProof_frameIntegral_regular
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
theorem _root_.solution {a b : ℝ} (hab : a ≤ b) {K G V : ℝ → 𝕄}
    (hKr : IsRegulated K a b) (hGr : IsRegulated G a b)
    (hVc : ContinuousOn V (Icc a b)) :
    ∀ᵐ t ∂volume, t ∈ uIoc a b →
      deriv (frameIntegral K G V a) t = frameIntegrand K G V t := by
  obtain ⟨_, _, E, hE, hSd⟩ := frameIntegral_regular hab hKr hGr hVc
  have hex : (E ∪ {a, b}).Countable := hE.union (Set.toFinite _).countable
  filter_upwards [hex.ae_notMem volume] with t ht hti
  rw [uIoc_of_le hab] at hti
  have htb : t ≠ b := fun h ↦ ht (Or.inr (by simp [h]))
  exact (hSd t ⟨hti.1, lt_of_le_of_ne hti.2 htb⟩ (fun h ↦ ht (Or.inl h))).deriv
end UnitaryProducts.PaperProof
