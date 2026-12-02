-- Prove2me | solution 1 for UnitaryProducts.PaperProof.open_turn_band_projector
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:33:58.905776+00:00
-- url     : https://prove2.me/submissions/33547792-c615-4377-95f0-2428d545c1c5

module
public import Definitions.hex_8f.hex_b6.Def_UnitaryProducts_PaperProof_LemWalkBands
public import Definitions.hex_a9.hex_8c.Def_UnitaryProducts_PaperProof_CorProducts
public import Definitions.hex_71.hex_d8.Def_UnitaryProducts_PaperProof_PropTransfer
public import Definitions.hex_9e.hex_ab.Def_UnitaryProducts_PaperProof_WalkBandProjector
public import Definitions.hex_bc.hex_91.Def_UnitaryProducts_Paper_UnitComparisonObjects
public import Definitions.hex_f7.hex_de.Def_UnitaryProducts_PaperProof_CorWalkLeakage
public import Theorems.hex_78.hex_f3.Thm_UnitaryProducts_Paper_phase_inj
public import Theorems.hex_96.hex_5a.Thm_UnitaryProducts_commute_evol_right
public import Theorems.hex_6d.hex_a2.Thm_UnitaryProducts_commute_specProj
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_59.hex_05.Thm_UnitaryProducts_isStarProjection_specProj
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Corrector
open UnitaryProducts.Paper.UnitStepsProse
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "K" => Icc (0 : ℝ) 1
omit [NeZero d]
namespace UnitaryProducts.PaperProof
theorem _root_.solution {A : 𝕄} (hA : A.IsHermitian) {α β : ℝ}
    (hopen : ∀ x ∈ spectrum ℝ A, x ∈ Ioo α (α + 2 * π))
    (hβ : β < α + 2 * π) :
    let B := {x : ℝ | ∃ θ ∈ Ioo α β,
      Complex.exp (-I * (θ : ℂ)) = Complex.exp (-I * (x : ℂ))}
    specProj hA B = specProj hA (Ioo α β) ∧
      IsStarProjection (specProj hA B) ∧
      ∀ t : ℝ, Commute (specProj hA B) (evol A t) := by
  intro B
  have hselect (i : Fin d) : hA.eigenvalues i ∈ B ↔ hA.eigenvalues i ∈ Ioo α β := by
    constructor
    · rintro ⟨θ, hθ, he⟩
      have heq := phase_inj ⟨hθ.1, hθ.2.trans hβ⟩
        (hopen _ (hA.eigenvalues_mem_spectrum_real i)) he
      exact heq ▸ hθ
    · intro hi
      exact ⟨_, hi, rfl⟩
  have hidx : idx hA.eigenvalues B = idx hA.eigenvalues (Ioo α β) := by
    ext i
    simpa only [idx, Finset.mem_filter, Finset.mem_univ, true_and] using hselect i
  refine ⟨?_, isStarProjection_specProj hA B,
    fun t ↦ commute_evol_right (commute_specProj hA B) t⟩
  simp only [specProj, proj, hidx]
end UnitaryProducts.PaperProof
