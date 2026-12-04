-- Prove2me | Definitions.hex_8e.hex_a4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChartSysWOfPartsOf
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_ChartSysWOfPartsOf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T00:46:14.192693+00:00
-- url     : https://prove2.me/theorems/8ea40397-11ba-57a7-8d75-725ec5fb57e8
-- title:
--   Chart Sys WOf Parts Of
-- statement:
--   Definitions and structural lemmas for Chart Sys WOf Parts Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ChartSysWOfPartsOf.lean

import Definitions.hex_38.hex_2c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChartEqsOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField Matrix
open scoped ContDiff
namespace Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
def FamOK {d : ℕ} (O : Set (Fin d → ℝ)) (P : WOp d) (m : ℕ) : Prop :=
  ∀ t ∈ P, t.2.length ≤ m ∧ ∀ V ∈ t.2, ContDiffOn ℝ ∞ V O
def OpCV : Prop :=
  ∀ (k r : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ) (d : ℕ) (O : Set (Fin d → ℝ)) (U : Set (B.Mat k r))
    (κ : (Fin d → ℝ) → B.Mat k r) (Φ : B.Mat k r → (Fin d → ℝ)) (u : B.Mat k r → ℂ),
    IsChart k r d O U κ Φ → (∀ x ∈ O, κ x ∈ Q.OmPlus k r z z') →
    Q.CkLev k r 0 (2 * r + k + 1) (Q.OmPlus k r z z') u →
    (∀ Y : ℝ, ∃ c : ℂ, ∀ g ∈ JF.Om k r z z', Q.CV k r (Y : ℂ) u g = c • u g) →
    ∀ j, 1 ≤ j → j ≤ 2 * r + k + 1 → ∃ (P : WOp d) (cj : ℂ), cj ≠ 0 ∧ FamOK O P j ∧
      (∀ x ∈ O, WOp.app P (fun y => u (κ y)) x = 0) ∧
      ∀ x ∈ O, ∀ (ξ : Fin d → ℝ) (Ξ₀ : B.Mat k r), B.inLie k r Ξ₀ →
        (∀ X : B.Mat k r, B.inLie k r X → ξ ⬝ᵥ VR κ Φ X x = (Matrix.trace (Ξ₀ * X)).re) →
        WOp.symb P j x ξ = cj * Ξ₀.charpoly.coeff (2 * r + k + 1 - j)
def OpCapR : Prop :=
  ∀ (k r : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ) (d : ℕ) (O : Set (Fin d → ℝ)) (U : Set (B.Mat k r))
    (κ : (Fin d → ℝ) → B.Mat k r) (Φ : B.Mat k r → (Fin d → ℝ)) (u : B.Mat k r → ℂ)
    (Bs : Fin k → Fin (2 * r + k + 1) → ℂ),
    IsChart k r d O U κ Φ → (∀ x ∈ O, κ x ∈ Q.OmPlus k r z z') →
    Q.CkLev k r 0 (2 * r + k + 1) (Q.OmPlus k r z z') u → Q.IsFrameOf k r [z'] Bs →
    (∀ w : ℂ, ∃ c : ℂ, ∀ g ∈ JF.Om k r z z', Q.capR k r Bs w u g = c • u g) →
    ∀ j, 1 ≤ j → j ≤ k → ∃ (P : WOp d) (cj : ℂ), cj ≠ 0 ∧ FamOK O P j ∧
      (∀ x ∈ O, WOp.app P (fun y => u (κ y)) x = 0) ∧
      ∀ x ∈ O, ∀ (ξ : Fin d → ℝ) (Ξ₀ : B.Mat k r), B.inLie k r Ξ₀ →
        (∀ X : B.Mat k r, B.inLie k r X → ξ ⬝ᵥ VR κ Φ X x = (Matrix.trace (Ξ₀ * X)).re) →
        WOp.symb P j x ξ = cj * (cmp Ξ₀ Bs).charpoly.coeff (k - j)
def OpCapL : Prop :=
  ∀ (k r : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ) (d : ℕ) (O : Set (Fin d → ℝ)) (U : Set (B.Mat k r))
    (κ : (Fin d → ℝ) → B.Mat k r) (Φ : B.Mat k r → (Fin d → ℝ)) (u : B.Mat k r → ℂ)
    (Bs : Fin k → Fin (2 * r + k + 1) → ℂ),
    IsChart k r d O U κ Φ → (∀ x ∈ O, κ x ∈ Q.OmPlus k r z z') →
    Q.CkLev k r 0 (2 * r + k + 1) (Q.OmPlus k r z z') u → Q.IsFrameOf k r [z] Bs →
    (∀ w : ℂ, ∃ c : ℂ, ∀ g ∈ JF.Om k r z z', Q.capLft k r Bs w u g = c • u g) →
    ∀ j, 1 ≤ j → j ≤ k → ∃ (P : WOp d) (cj : ℂ), cj ≠ 0 ∧ FamOK O P j ∧
      (∀ x ∈ O, WOp.app P (fun y => u (κ y)) x = 0) ∧
      ∀ x ∈ O, ∀ (ξ : Fin d → ℝ) (Ξ : B.Mat k r), B.inLie k r Ξ →
        (∀ X : B.Mat k r, B.inLie k r X → ξ ⬝ᵥ VL κ Φ X x = (Matrix.trace (Ξ * X)).re) →
        WOp.symb P j x ξ = cj * (cmp Ξ Bs).charpoly.coeff (k - j)
def OpCVOf : Prop := RwChart → CapWords → OpCV
def OpCapROf : Prop := RwChart → CapRWords → OpCapR
def OpCapLOf : Prop := RwChart → CapLWords → OpCapL
def NilOfCharpoly : Prop :=
  ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ), (∀ j, 1 ≤ j → j ≤ n → M.charpoly.coeff (n - j) = 0) → IsNilpotent M
def ConjAlg : Prop :=
  ∀ (k r : ℕ) (g : B.Mat k r), g ∈ B.GV k r →
    (∀ A : B.Mat k r, B.inLie k r A → B.inLie k r (g * A * g⁻¹)) ∧
    (∀ A : B.Mat k r, IsNilpotent A → IsNilpotent (g * A * g⁻¹)) ∧
    (∀ A : B.Mat k r, A ≠ 0 → g * A * g⁻¹ ≠ 0) ∧
    ∀ A X : B.Mat k r, Matrix.trace ((g * A * g⁻¹) * (g * X * g⁻¹)) = Matrix.trace (A * X)
def CovL : Prop :=
  ∀ (k r d : ℕ) (O : Set (Fin d → ℝ)) (U : Set (B.Mat k r)) (κ : (Fin d → ℝ) → B.Mat k r)
    (Φ : B.Mat k r → (Fin d → ℝ)), IsChart k r d O U κ Φ →
    ∀ x ∈ O, ∀ (ξ : Fin d → ℝ) (Ξ₀ : B.Mat k r), B.inLie k r Ξ₀ →
      (∀ X : B.Mat k r, B.inLie k r X → ξ ⬝ᵥ VR κ Φ X x = (Matrix.trace (Ξ₀ * X)).re) →
      ∀ X : B.Mat k r, B.inLie k r X → ξ ⬝ᵥ VL κ Φ X x = (Matrix.trace ((κ x * Ξ₀ * (κ x)⁻¹) * X)).re
def opOne {d : ℕ} (V : (Fin d → ℝ) → (Fin d → ℝ)) (c : ℂ) : WOp d := [(1, [V]), (-c, [])]
end
end Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity


