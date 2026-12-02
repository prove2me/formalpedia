-- Prove2me | solution 1 for UnitaryProducts.PaperProof.cor_unit_transfer
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:41:46.910278+00:00
-- url     : https://prove2.me/submissions/bd9ba9d9-b840-48c4-9b34-6f5859cc4f6d

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_71.hex_d8.Def_UnitaryProducts_PaperProof_PropTransfer
public import Definitions.hex_ec.hex_e5.Def_UnitaryProducts_PaperProof_UnitRounded
public import Definitions.hex_a6.hex_b8.Def_UnitaryProducts_PaperProof_UniformComparison
public import Definitions.hex_89.hex_0e.Def_UnitaryProducts_PaperProof_UniformTruncation
public import Definitions.hex_82.hex_fc.Def_UnitaryProducts_PaperProof_UniformConstants
public import Definitions.hex_69.hex_b7.Def_UnitaryProducts_PaperProof_CenteredUnitSteps
public import Definitions.hex_51.hex_d0.Def_UnitaryProducts_PaperProof_FrameUnitSteps
public import Definitions.hex_61.hex_d2.Def_UnitaryProducts_PaperProof_PropJumps
public import Definitions.hex_07.hex_32.Def_UnitaryProducts_PaperProof_CanonicalCell
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Theorems.hex_47.hex_b5.Thm_UnitaryProducts_PaperProof_thm_unit_steps_coarse
public import Theorems.hex_5c.hex_d1.Thm_UnitaryProducts_PaperProof_cor_unit_transfer_min
public import Theorems.hex_d9.hex_5f.Thm_UnitaryProducts_PaperProof_exists_rounded_evolution
public import Theorems.hex_24.hex_19.Thm_UnitaryProducts_Paper_walkCubic_sample
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
set_option maxHeartbeats 1200000
namespace UnitaryProducts.PaperProof
theorem _root_.solution (w : ℝ) (hw : w < 2 * π) :
    let Nf : ℝ → ℝ := fun x ↦ ∑' n : ℕ+, 2 / (4 * π ^ 2 * (n : ℝ) ^ 2 - x ^ 2)
    ∃ c₀ c₁ : ℝ,
    (c₀ = Nf w - Nf (w / 2) / 2 ∧ c₁ = c₀ / 4 + 1 / 64) ∧
    ∀ (H U : ℝ → 𝕄) (T : ℕ) (_ : 0 < T)
      (hH : IsTimeDepHamiltonian H)
      (_ : ContDiffOn ℝ 1 H (Icc (0 : ℝ) 1))
      (_ : ∃ M : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        ‖derivWithin H (Icc (0 : ℝ) 1) t - derivWithin H (Icc (0 : ℝ) 1) s‖ ≤ M * |t - s|)
      (_ : ∀ j : ℕ, ∀ hjN : j ≤ T, ∀ p q,
        |(hH _ (walkCubic_sample hjN)).eigenvalues p -
          (hH _ (walkCubic_sample hjN)).eigenvalues q| ≤ w)
      (_ : IsEvolution (fun t ↦ H (t / T)) U 0 T)
      (F : ℝ → ℝ) (_ : ∀ x, F (-x) = -F x)
      (P Q : 𝕄) (_ : IsStarProjection P) (_ : IsStarProjection Q)
      (_ : Commute P (H 0))
      (_ : Commute Q (H 1)),
      let A := fun s ↦ scalarEntryMap F (H s)
      let ε := ∑ j ∈ Finset.range T, ‖H ((j : ℝ) / T) - A ((j : ℝ) / T)‖
      let Hd := derivWithin H (Icc (0 : ℝ) 1)
      let Yb : ℝ → 𝕄 := fun s ↦ frameOp (H s) (Hd s)
      let J := ∑ j ∈ Finset.range T, ‖Yb (((j : ℝ) + 1) / T) - Yb ((j : ℝ) / T)‖
      let L := unitCenteredNorm Hd
      let M := unitLip Hd
      |‖(1 - Q) * (unitProduct A T).1 * P‖ -
        ‖(1 - Q) * U T * P‖| ≤
        (1 / T : ℝ) * (2 * c₀ * L + (1 / 24 + Nf w) * M + (c₁ + 2 * deriv Nf w) * L ^ 2) + ε ∧
      |‖(1 - Q) * (unitProduct A T).1 * P‖ -
        ‖(1 - Q) * U T * P‖| ≤
        (1 / T : ℝ) * (2 * c₀ * L + (1 / 24) * M + (c₁) * L ^ 2 + J) + ε := by
  intro Nf
  let c₀ := Nf w - Nf (w / 2) / 2
  let c₁ := c₀ / 4 + 1 / 64
  have hcs : c₀ = Nf w - Nf (w / 2) / 2 ∧ c₁ = c₀ / 4 + 1 / 64 := ⟨rfl, rfl⟩
  refine ⟨c₀, c₁, hcs, ?_⟩
  intro H U T hT hH hc hlip hdiff hU F hF P Q hP hQ hPc hQc A ε Hd Yb J L M
  obtain ⟨V, hV, _⟩ := exists_rounded_evolution (Nat.cast_pos.mpr hT) hT H hH
  have hmin := thm_unit_steps_coarse H U V T hT hH hU hV
      w hw hc hlip hdiff F hF
  have htransfer := cor_unit_transfer_min H U V T hT hH hc hlip w hw hdiff
    hU hV F hF P Q hP hQ hPc hQc 0
  have hexplicit := htransfer.trans (hmin 0).2
  have hclosed := htransfer.trans (add_le_add (le_refl _) (min_le_right _ _))
  dsimp only at hexplicit hclosed
  rw [add_comm] at hexplicit hclosed
  constructor
  · exact hexplicit
  · simpa only [one_div_mul_eq_div] using hclosed
end UnitaryProducts.PaperProof
