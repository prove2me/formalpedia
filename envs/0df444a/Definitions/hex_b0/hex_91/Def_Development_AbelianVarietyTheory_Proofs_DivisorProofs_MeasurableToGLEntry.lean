-- Prove2me | Definitions.hex_b0.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableToGLEntry
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableToGLEntry
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T21:10:05.613586+00:00
-- url     : https://prove2.me/theorems/b0910773-8dd3-5a13-a27d-9e3428fb7e7c
-- title:
--   Measurable To GLEntry
-- statement:
--   Definitions and structural lemmas for Measurable To GLEntry, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasurableToGLEntry.lean

import Mathlib
import Definitions.hex_84.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MirSet
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped FourierTransform
namespace GlobalTheory.JSW
variable {n : ℕ}
def htGL (g : GL (Fin n) ℂ) : ℝ :=
  1 + ∑ i, ∑ j, ‖(g : Matrix (Fin n) (Fin n) ℂ) i j‖ + ∑ i, ∑ j, ‖((g⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) i j‖
def IsModGrowth (W : GL (Fin n) ℂ → ℂ) : Prop :=
  Continuous W ∧ ∃ (C : ℝ) (N : ℕ), ∀ g, ‖W g‖ ≤ C * htGL g ^ N
def IsRapid {X : Type} [MeasurableSpace X] (ν : Measure X) (k : X → ℂ) (γ : X → GL (Fin n) ℂ) : Prop :=
  Measurable k ∧ (∀ i j, Measurable fun x => (γ x : Matrix (Fin n) (Fin n) ℂ) i j) ∧
    ∀ N : ℕ, Integrable (fun x => ‖k x‖ * htGL (γ x) ^ N) ν
def IsRapidF {X Z : Type} [MeasurableSpace X] [NormedAddCommGroup Z] [NormedSpace ℝ Z] (ν : Measure X) (k : X → ℂ)
    (γ : X → GL (Fin n) ℂ) (η : X → Z →L[ℝ] ℝ) : Prop :=
  Measurable k ∧ (∀ i j, Measurable fun x => (γ x : Matrix (Fin n) (Fin n) ℂ) i j) ∧ (∀ z, Measurable fun x => η x z) ∧
    ∀ N : ℕ, Integrable (fun x => ‖k x‖ * (htGL (γ x) * (1 + ‖η x‖)) ^ N) ν
def IsKerOp {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (T : (GL (Fin n) ℂ → ℂ) → Z → GL (Fin n) ℂ → ℂ) : Prop :=
  ∃ (X : Type) (_ : MeasurableSpace X) (ν : Measure X) (_ : SFinite ν) (k : X → ℂ) (γ : X → GL (Fin n) ℂ)
    (η : X → Z →L[ℝ] ℝ), IsRapidF ν k γ η ∧
      ∀ W, IsModGrowth W → ∀ z g, T W z g = ∫ x, k x * (𝐞 (η x z) : ℂ) * W (g * γ x) ∂ν
def levSet (n r : ℕ) : Set (GL (Fin n) ℂ) :=
  {g | ∀ i : Fin n, r ≤ (i : ℕ) → (∀ j, j < i → (g : Matrix (Fin n) (Fin n) ℂ) i j = 0) ∧
    (g : Matrix (Fin n) (Fin n) ℂ) i i = 1}
def rowCut (ρ : Fin n) (x : Matrix (Fin n) (Fin n) ℂ) : Fin n → ℂ := fun j => if j ≤ ρ then x ρ j else 0
def secMat (ρ j : Fin n) (v : Fin n → ℂ) : Fin n → Fin n → ℂ :=
  fun i l => if i = ρ then (if l ≤ ρ then v l else 0) else if l = Equiv.swap j ρ i then 1 else 0
def smoothMat (α : (Fin n → Fin n → ℂ) → ℂ) (W : GL (Fin n) ℂ → ℂ) (g : GL (Fin n) ℂ) : ℂ :=
  ∫ a : Fin n → Fin n → ℂ, α a * onMat W ((g : Matrix (Fin n) (Fin n) ℂ) * Matrix.of a)
open Classical in

def toGL (x : Matrix (Fin n) (Fin n) ℂ) : GL (Fin n) ℂ := if h : IsUnit x then h.unit else 1
def IsRapidFam {X Z : Type} [MeasurableSpace X] [NormedAddCommGroup Z] [NormedSpace ℝ Z] (ν : Measure X)
    (k : GL (Fin n) ℂ → X → ℂ) (γ : X → GL (Fin n) ℂ) (η : GL (Fin n) ℂ → X → Z →L[ℝ] ℝ) : Prop :=
  (∀ i j, Measurable fun x => (γ x : Matrix (Fin n) (Fin n) ℂ) i j) ∧
  (∀ (X₀ : Type) [MeasurableSpace X₀] (γ₀ : X₀ → GL (Fin n) ℂ),
    (∀ i j, Measurable fun x => (γ₀ x : Matrix (Fin n) (Fin n) ℂ) i j) →
      Measurable (fun p : X₀ × X => k (γ₀ p.1) p.2) ∧ ∀ z, Measurable fun p : X₀ × X => η (γ₀ p.1) p.2 z) ∧
  ∀ N : ℕ, ∃ (C : ℝ) (M : ℕ), ∀ q, Integrable (fun x => ‖k q x‖ * (htGL (γ x) * (1 + ‖η q x‖)) ^ N) ν ∧
    ∫ x, ‖k q x‖ * (htGL (γ x) * (1 + ‖η q x‖)) ^ N ∂ν ≤ C * htGL q ^ M
def sandCLM (A B : Matrix (Fin n) (Fin n) ℂ) : (Fin n → Fin n → ℂ) →L[ℝ] (Fin n → Fin n → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x i j => (A * Matrix.of x * B) i j
      map_add' := fun x y => by
        funext i j
        change (A * (Matrix.of x + Matrix.of y) * B) i j = (A * Matrix.of x * B) i j + (A * Matrix.of y * B) i j
        rw [mul_add, add_mul, Matrix.add_apply]
      map_smul' := fun c x => by
        funext i j
        change (A * (c • Matrix.of x) * B) i j = c • (A * Matrix.of x * B) i j
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply] }
open Classical in

def secK {X Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (R : ℝ) (σ₀ : Fin n → Fin n → ℂ) (κ : X → ℂ)
    (τ : X → (Z × (Fin n → Fin n → ℂ)) →L[ℝ] ℝ) (q : GL (Fin n) ℂ) (p : (Fin n → Fin n → ℂ) × X) : ℂ :=
  if IsUnit (Matrix.of p.1) ∧ htGL (toGL (Matrix.of p.1)) ≤ R * htGL q then
    ((Complex.normSq ((q⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ).det ^ n : ℝ) : ℂ) * κ p.2 *
      (𝐞 (τ p.2 (0, sandCLM ((q⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) (Matrix.of p.1) σ₀)) : ℂ)
  else 0
def secEta {X Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (L : Z →L[ℝ] (Fin n → Fin n → ℂ))
    (τ : X → (Z × (Fin n → Fin n → ℂ)) →L[ℝ] ℝ) (q : GL (Fin n) ℂ) (p : (Fin n → Fin n → ℂ) × X) : Z →L[ℝ] ℝ :=
  (τ p.2).comp ((ContinuousLinearMap.id ℝ Z).prod
    ((sandCLM ((q⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) (Matrix.of p.1)).comp L))
def IsWhitEq (ψ : AddChar ℂ ℂ) (W : GL (Fin n) ℂ → ℂ) : Prop :=
  ∀ u ∈ GlobalTheory.SmGL.unipB ℂ (Fin n), ∀ g, W (u * g) = ψ (GlobalTheory.Whittaker.superDiag u) * W g
end GlobalTheory.JSW


