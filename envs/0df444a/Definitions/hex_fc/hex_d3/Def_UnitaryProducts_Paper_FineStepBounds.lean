-- Prove2me | Definitions.hex_fc.hex_d3.Def_UnitaryProducts_Paper_FineStepBounds
-- name    : UnitaryProducts_Paper_FineStepBounds
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T18:19:06.559867+00:00
-- url     : https://prove2.me/theorems/fcd3fea5-341c-5854-8c71-3ffbacfeeec8
-- title:
--   Fine Step Bounds
-- statement:
--   Definitions and structural lemmas for Fine Step Bounds, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/FineStepBounds.lean

module
public import Definitions.hex_60.hex_9e.Def_UnitaryProducts_Paper_Preliminaries
set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped Matrix.Norms.L2Operator Topology ENNReal
open Complex Set MeasureTheory Filter
noncomputable section
namespace UnitaryProducts.Paper
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
def truncation (k : ℕ) :
    (ℝ → ℝ) × (ℂ → ℂ) × (𝕄 → 𝕄) × ((ℝ → 𝕄) → ℝ → 𝕄) :=
  (UnitaryProducts.truncBits k, UnitaryProducts.truncBitsC k, UnitaryProducts.truncHerm k,
    fun H t ↦ UnitaryProducts.truncHerm k (H t))
def levelFunctionData (F : ℝ → ℝ) :
    (𝕄 → 𝕄) × ((ℝ → 𝕄) → ℝ → 𝕄) :=
  (UnitaryProducts.scalarEntryMap F,
   fun H t ↦ UnitaryProducts.scalarEntryMap F (H t))
def sparsity (s : ℕ) (A : 𝕄) : Prop × ℝ :=
  (0 < s ∧ UnitaryProducts.RowSparse s A, (UnitaryProducts.maxEntryNorm A : ℝ))
def variationCheckpoints (H : ℝ → 𝕄) (T : ℝ) (n : ℕ) :
    (ℝ → ℝ≥0∞) × ((ℕ → ℝ) → Prop) × ((ℕ → ℝ) → ℕ → ℝ) :=
  (fun t ↦ eVariationOn H (Icc 0 t),
    fun t ↦ Monotone t ∧ t 0 = 0 ∧ t n = T,
    fun t j ↦ (t j + t (j+1))/2)
def midpointProduct (H : ℝ → 𝕄) (n : ℕ) (t : ℕ → ℝ) : 𝕄 :=
  UnitaryProducts.heldProduct id H n t
def jrsCoefficient (F : ℝ → 𝕄)
    (hF : ∀ s ∈ Icc (0 : ℝ) 1, (F s).IsHermitian)
    (m : ℕ) (g : ℝ → ℝ) (B : ℝ → Set ℝ) : Prop × (𝕄 × 𝕄) × ℝ := by
  classical
  exact
    (ContDiffOn ℝ 2 F (Icc 0 1) ∧ ContinuousOn g (Icc 0 1) ∧
      ∀ s (hs : s ∈ Icc (0 : ℝ) 1), 0 < g s ∧
        (Finset.univ.filter (fun i ↦ (hF s hs).eigenvalues i ∈ B s)).card = m ∧
        ∀ i j, (hF s hs).eigenvalues i ∈ B s →
          (hF s hs).eigenvalues j ∉ B s →
          g s ≤ |(hF s hs).eigenvalues i-(hF s hs).eigenvalues j|,
      (UnitaryProducts.specProj (hF 0 ⟨le_rfl,zero_le_one⟩) (B 0),
        UnitaryProducts.specProj (hF 1 ⟨zero_le_one,le_rfl⟩) (B 1)),
      UnitaryProducts.jrsFunctional m
        (fun s ↦ ‖derivWithin F (Icc (0 : ℝ) 1) s‖)
        (fun s ↦ ‖derivWithin (derivWithin F (Icc (0 : ℝ) 1)) (Icc 0 1) s‖) g)
def jrsCoefficientTracked (F : ℝ → 𝕄)
    (hF : ∀ s ∈ Icc (0 : ℝ) 1, (F s).IsHermitian)
    (m : ℕ) (g : ℝ → ℝ) (B : ℝ → Set ℝ) : Prop × (𝕄 × 𝕄) × ℝ :=
  let data := jrsCoefficient F hF m g B
  (data.1 ∧ 0 < m ∧ ∃ a b : ℝ → ℝ,
    ContinuousOn a (Icc 0 1) ∧ ContinuousOn b (Icc 0 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, B s = Icc (a s) (b s) ∧ a s ≤ b s ∧
        a s ∉ spectrum ℝ (F s) ∧ b s ∉ spectrum ℝ (F s), data.2)
def band (F : ℝ → 𝕄)
    (hF : ∀ s ∈ Icc (0 : ℝ) 1, (F s).IsHermitian)
    (m : ℕ) (B : ℝ → Set ℝ) : Prop × (𝕄 × 𝕄) := by
  classical
  exact
    (0 < m ∧
      (∀ s (hs : s ∈ Icc (0 : ℝ) 1),
        (Finset.univ.filter (fun i ↦ (hF s hs).eigenvalues i ∈ B s)).card = m) ∧
      ∃ a b : ℝ → ℝ, ContinuousOn a (Icc 0 1) ∧ ContinuousOn b (Icc 0 1) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, B s = Icc (a s) (b s) ∧ a s ≤ b s ∧
          a s ∉ spectrum ℝ (F s) ∧ b s ∉ spectrum ℝ (F s),
      (UnitaryProducts.specProj (hF 0 ⟨le_rfl,zero_le_one⟩) (B 0),
        UnitaryProducts.specProj (hF 1 ⟨zero_le_one,le_rfl⟩) (B 1)))
def circularBand (W : ℝ → 𝕄) (α β : ℝ → ℝ) : Prop :=
  ContinuousOn α (Icc (0:ℝ) 1) ∧ ContinuousOn β (Icc (0:ℝ) 1) ∧
  ∀ s ∈ Icc (0:ℝ) 1,
    α s<β s ∧ β s<α s+2*Real.pi ∧
    Complex.exp (-Complex.I*(α s:ℂ)) ∉ spectrum ℂ (W s) ∧
    Complex.exp (-Complex.I*(β s:ℂ)) ∉ spectrum ℂ (W s) ∧
    (∃ θ ∈ Ioo (α s) (β s), Complex.exp (-Complex.I*(θ:ℂ)) ∈ spectrum ℂ (W s)) ∧
    (∃ θ ∈ Ioo (β s) (α s+2*Real.pi), Complex.exp (-Complex.I*(θ:ℂ)) ∈ spectrum ℂ (W s))
end UnitaryProducts.Paper


