-- Prove2me | Definitions.hex_14.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHL2
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHL2
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T00:23:26.534271+00:00
-- url     : https://prove2.me/theorems/146e8a0d-ede7-566c-97b5-fcab1590da48
-- title:
--   Cut HL2
-- statement:
--   Definitions and structural lemmas for Cut HL2, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutHL2.lean

import Definitions.hex_7f.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelZeroKernel
import Definitions.hex_ce.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UpperMinorOfLevelPoint
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexConjugate
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutHL
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.LevelPointCoordinates
section defs
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
def Hyp (k r j : ℕ) (hj : j + 1 ≤ r) (z z' : Fin (2 * r + k + 1) → ℂ) (Dm : Set (Q.Mx k r)) (Φ : Q.Mx k r → E)
    (Z : Matrix (Fin j) (Fin j) ℂ) (γ : B.Mat k (r - (j + 1))) (τ : ℂ) : Prop :=
  inWb k r z ∧ inWb k r z' ∧ IsOpen Dm ∧ Dm ⊆ domJ k r j hj z z' ∧ RulesOn k r j hj z z' Dm Φ ∧
    Z.det ≠ 0 ∧ τ ≠ 0 ∧ γ ∈ B.GV k (r - (j + 1)) ∧ x0 k r j hj Z τ γ ∈ Dm
def Eq1 (k r j : ℕ) (hj : j + 1 ≤ r) (z z' : Fin (2 * r + k + 1) → ℂ) (Φ : Q.Mx k r → E)
    (Z : Matrix (Fin j) (Fin j) ℂ) (γ : B.Mat k (r - (j + 1))) (τ : ℂ) (Y : ℝ) : Prop :=
  D.vLet k r z z' (j + 1) hj (true, Y) 0 Φ (x0 k r j hj Z τ γ) =
    ((Y : ℂ) + levelZeroKernel k r j) • D.vLet k r z z' j (by omega) (true, Y) 0 Φ (x0 k r j hj Z τ γ) +
      τ • PBP.dz (fun τ' => D.vLet k r z z' j (by omega) (true, Y) 0 Φ (x0 k r j hj Z τ' γ)) τ -
      τ • D.vLet k r z z' j (by omega) (true, Y) 1 Φ (x0 k r j hj Z τ γ)
def Eq2 (k r j : ℕ) (hj : j + 1 ≤ r) (z z' : Fin (2 * r + k + 1) → ℂ) (Φ : Q.Mx k r → E)
    (Z : Matrix (Fin j) (Fin j) ℂ) (γ : B.Mat k (r - (j + 1))) (τ : ℂ) (Y : ℝ) : Prop :=
  D.vLet k r z z' (j + 1) hj (true, Y) 1 Φ (x0 k r j hj Z τ γ) =
    τ⁻¹ • D.vLet k r z z' j (by omega) (true, Y) 0 Φ (x0 k r j hj Z τ γ)
def Eq3 (k r j : ℕ) (hj : j + 1 ≤ r) (z z' : Fin (2 * r + k + 1) → ℂ) (Φ : Q.Mx k r → E)
    (Z : Matrix (Fin j) (Fin j) ℂ) (γ : B.Mat k (r - (j + 1))) (τ : ℂ) (Y : ℝ) : Prop :=
  D.vLet k r z z' (j + 1) hj (false, Y) 0 Φ (x0 k r j hj Z τ γ) =
    ((Y : ℂ) - levelZeroKernel k r j) • D.vLet k r z z' j (by omega) (false, Y) 0 Φ (x0 k r j hj Z τ γ) -
      conj τ • PBP.dzb (fun τ' => D.vLet k r z z' j (by omega) (false, Y) 0 Φ (x0 k r j hj Z τ' γ)) τ -
      conj τ • D.vLet k r z z' j (by omega) (false, Y) 1 Φ (x0 k r j hj Z τ γ)
def Eq4 (k r j : ℕ) (hj : j + 1 ≤ r) (z z' : Fin (2 * r + k + 1) → ℂ) (Φ : Q.Mx k r → E)
    (Z : Matrix (Fin j) (Fin j) ℂ) (γ : B.Mat k (r - (j + 1))) (τ : ℂ) (Y : ℝ) : Prop :=
  D.vLet k r z z' (j + 1) hj (false, Y) 1 Φ (x0 k r j hj Z τ γ) =
    (conj τ)⁻¹ • D.vLet k r z z' j (by omega) (false, Y) 0 Φ (x0 k r j hj Z τ γ)
end defs
def Comp1 : Prop :=
  ∀ (k r j : ℕ) (hj : j + 1 ≤ r) (z z' : Fin (2 * r + k + 1) → ℂ) (E : Type) [NormedAddCommGroup E]
    [NormedSpace ℂ E] (Dm : Set (Q.Mx k r)) (Φ : Q.Mx k r → E) (Z : Matrix (Fin j) (Fin j) ℂ)
    (γ : B.Mat k (r - (j + 1))) (τ : ℂ), Hyp k r j hj z z' Dm Φ Z γ τ →
    ∀ Y : ℝ, Eq2 k r j hj z z' Φ Z γ τ Y ∧ Eq4 k r j hj z z' Φ Z γ τ Y
def PlusPos : Prop :=
  ∀ (k r j : ℕ) (hj : j + 1 ≤ r) (z z' : Fin (2 * r + k + 1) → ℂ) (E : Type) [NormedAddCommGroup E]
    [NormedSpace ℂ E] (Dm : Set (Q.Mx k r)) (Φ : Q.Mx k r → E) (Z : Matrix (Fin j) (Fin j) ℂ)
    (γ : B.Mat k (r - (j + 1))) (τ : ℂ), 1 ≤ j → Hyp k r j hj z z' Dm Φ Z γ τ →
    ∀ Y : ℝ, Eq1 k r j hj z z' Φ Z γ τ Y
def PlusZero : Prop :=
  ∀ (k r j : ℕ) (hj : j + 1 ≤ r) (z z' : Fin (2 * r + k + 1) → ℂ) (E : Type) [NormedAddCommGroup E]
    [NormedSpace ℂ E] (Dm : Set (Q.Mx k r)) (Φ : Q.Mx k r → E) (Z : Matrix (Fin j) (Fin j) ℂ)
    (γ : B.Mat k (r - (j + 1))) (τ : ℂ), j = 0 → Hyp k r j hj z z' Dm Φ Z γ τ →
    ∀ Y : ℝ, Eq1 k r j hj z z' Φ Z γ τ Y
def MinusPos : Prop :=
  ∀ (k r j : ℕ) (hj : j + 1 ≤ r) (z z' : Fin (2 * r + k + 1) → ℂ) (E : Type) [NormedAddCommGroup E]
    [NormedSpace ℂ E] (Dm : Set (Q.Mx k r)) (Φ : Q.Mx k r → E) (Z : Matrix (Fin j) (Fin j) ℂ)
    (γ : B.Mat k (r - (j + 1))) (τ : ℂ), 1 ≤ j → Hyp k r j hj z z' Dm Φ Z γ τ →
    ∀ Y : ℝ, Eq3 k r j hj z z' Φ Z γ τ Y
def MinusZero : Prop :=
  ∀ (k r j : ℕ) (hj : j + 1 ≤ r) (z z' : Fin (2 * r + k + 1) → ℂ) (E : Type) [NormedAddCommGroup E]
    [NormedSpace ℂ E] (Dm : Set (Q.Mx k r)) (Φ : Q.Mx k r → E) (Z : Matrix (Fin j) (Fin j) ℂ)
    (γ : B.Mat k (r - (j + 1))) (τ : ℂ), j = 0 → Hyp k r j hj z z' Dm Φ Z γ τ →
    ∀ Y : ℝ, Eq3 k r j hj z z' Φ Z γ τ Y
def NormalFormsAtBasePoint : Prop :=
  ∀ (k r j : ℕ) (hj : j + 1 ≤ r) (Z : Matrix (Fin j) (Fin j) ℂ) (τ : ℂ) (γ : B.Mat k (r - (j + 1))),
    Z.det ≠ 0 → τ ≠ 0 → γ ∈ B.GV k (r - (j + 1)) →
    (∀ (a : Fin r) (p : Fin (2 * r + k + 1)), a.val < j + 1 →
      PBG.xi0 (x0 k r j hj Z τ γ) a p = if p.val < j + 1 then C3.Zb j 1 Z τ a.val p.val else 0) ∧
    (∀ (a : Fin r) (p : Fin (2 * r + k + 1)), a.val < j + 1 →
      PBG.y0 (x0 k r j hj Z τ γ) a p =
        if r + k < p.val ∧ 2 * r + k - p.val < j + 1 then star (C3.Zb j 1 Z τ a.val (2 * r + k - p.val)) else 0)
def LeadingMinorsAtBasePoint : Prop :=
  ∀ (k r j : ℕ) (hj : j + 1 ≤ r) (z z' : Fin (2 * r + k + 1) → ℂ) (Z : Matrix (Fin j) (Fin j) ℂ) (τ : ℂ)
    (γ : B.Mat k (r - (j + 1))), Z.det ≠ 0 → τ ≠ 0 → γ ∈ B.GV k (r - (j + 1)) →
    Dmin k r z z' (x0 k r j hj Z τ γ) ⟨j, by omega⟩ = Z.det ∧
      Dmin k r z z' (x0 k r j hj Z τ γ) ⟨j + 1, by omega⟩ = Z.det * τ
def LeftActionRuleAtBasePoint : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (k r j : ℕ) (hj : j + 1 ≤ r)
    (z : Fin (2 * r + k + 1) → ℂ) (Dm : Set (Q.Mx k r)) (Ψ : Q.Mx k r → E) (Z : Matrix (Fin j) (Fin j) ℂ) (τ : ℂ)
    (γ : B.Mat k (r - (j + 1))), 1 ≤ j → inWb k r z → IsOpen Dm → Q.SmoothLev k r 0 Dm Ψ → Z.det ≠ 0 → τ ≠ 0 →
    γ ∈ B.GV k (r - (j + 1)) → x0 k r j hj Z τ γ ∈ Dm →
    (∀ a : Fin j → ℂ, Ψ (nL k r j hj a * x0 k r j hj Z τ γ) = psi k r z cStd (nL k r j hj a) • Ψ (x0 k r j hj Z τ γ)) →
    ∀ b : Fin j, Q.EH k r (eI k r ⟨j, by omega⟩) (eI k r ⟨b, by omega⟩) Ψ (x0 k r j hj Z τ γ) =
      (τ * Z⁻¹ b ⟨j - 1, by have := b.isLt; omega⟩) • Ψ (x0 k r j hj Z τ γ)
def TorusDirectionAtBasePoint : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (k r j : ℕ) (hj : j + 1 ≤ r)
    (Dm : Set (Q.Mx k r)) (Ψ : Q.Mx k r → E) (Z : Matrix (Fin j) (Fin j) ℂ) (τ : ℂ)
    (γ : B.Mat k (r - (j + 1))), IsOpen Dm → Q.SmoothLev k r 0 Dm Ψ → Z.det ≠ 0 → τ ≠ 0 →
    γ ∈ B.GV k (r - (j + 1)) → x0 k r j hj Z τ γ ∈ Dm →
    Q.EH k r (eI k r ⟨j, by omega⟩) (eI k r ⟨j, by omega⟩) Ψ (x0 k r j hj Z τ γ) =
      τ • PBP.dz (fun τ' => Ψ (x0 k r j hj Z τ' γ)) τ
def ConjugateActionRuleAtBasePoint : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (k r j : ℕ) (hj : j + 1 ≤ r)
    (z : Fin (2 * r + k + 1) → ℂ) (Dm : Set (Q.Mx k r)) (Ψ : Q.Mx k r → E) (Z : Matrix (Fin j) (Fin j) ℂ) (τ : ℂ)
    (γ : B.Mat k (r - (j + 1))), 1 ≤ j → inWb k r z → IsOpen Dm → Q.SmoothLev k r 0 Dm Ψ → Z.det ≠ 0 → τ ≠ 0 →
    γ ∈ B.GV k (r - (j + 1)) → x0 k r j hj Z τ γ ∈ Dm →
    (∀ a : Fin j → ℂ, Ψ (nL k r j hj a * x0 k r j hj Z τ γ) = psi k r z cStd (nL k r j hj a) • Ψ (x0 k r j hj Z τ γ)) →
    ∀ b : Fin j, Q.EH k r (esI k r ⟨b, by omega⟩) (esI k r ⟨j, by omega⟩) Ψ (x0 k r j hj Z τ γ) =
      (conj τ * conj (Z⁻¹ b ⟨j - 1, by have := b.isLt; omega⟩)) • Ψ (x0 k r j hj Z τ γ)
def ConjugateTorusDirectionAtBasePoint : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (k r j : ℕ) (hj : j + 1 ≤ r)
    (Dm : Set (Q.Mx k r)) (Ψ : Q.Mx k r → E) (Z : Matrix (Fin j) (Fin j) ℂ) (τ : ℂ)
    (γ : B.Mat k (r - (j + 1))), IsOpen Dm → Q.SmoothLev k r 0 Dm Ψ → Z.det ≠ 0 → τ ≠ 0 →
    γ ∈ B.GV k (r - (j + 1)) → x0 k r j hj Z τ γ ∈ Dm →
    Q.EH k r (esI k r ⟨j, by omega⟩) (esI k r ⟨j, by omega⟩) Ψ (x0 k r j hj Z τ γ) =
      -(conj τ • PBP.dzb (fun τ' => Ψ (x0 k r j hj Z τ' γ)) τ)
def FrozenX : Prop :=
  ∀ (A : Type) [Ring A] [Algebra ℂ A] (k r j : ℕ) (hj : j + 1 ≤ r)
    (Eu : Fin (2 * r + k + 1) → Fin (2 * r + k + 1) → A) (Z : Matrix (Fin j) (Fin j) ℂ) (τ τ' u : ℂ)
    (γ : B.Mat k (r - (j + 1))), GlRel Eu → Z.det ≠ 0 → τ ≠ 0 → τ' ≠ 0 → γ ∈ B.GV k (r - (j + 1)) →
    C3.AAx k r Eu (PBG.xi0 (x0 k r j hj Z τ' γ)) j (by omega) u =
        C3.AAx k r Eu (PBG.xi0 (x0 k r j hj Z τ γ)) j (by omega) u ∧
      Eu (eI k r ⟨j, by omega⟩) (eI k r ⟨j, by omega⟩) * C3.AAx k r Eu (PBG.xi0 (x0 k r j hj Z τ γ)) j (by omega) u =
        C3.AAx k r Eu (PBG.xi0 (x0 k r j hj Z τ γ)) j (by omega) u * Eu (eI k r ⟨j, by omega⟩) (eI k r ⟨j, by omega⟩)
def FrozenV : Prop :=
  ∀ (A : Type) [Ring A] [Algebra ℂ A] (k r j : ℕ) (hj : j + 1 ≤ r)
    (Eu : Fin (2 * r + k + 1) → Fin (2 * r + k + 1) → A) (Z : Matrix (Fin j) (Fin j) ℂ) (τ τ' ℓ : ℂ)
    (γ : B.Mat k (r - (j + 1))), GlRel Eu → Z.det ≠ 0 → τ ≠ 0 → τ' ≠ 0 → γ ∈ B.GV k (r - (j + 1)) →
    C3.AAv k r Eu (PBG.y0 (x0 k r j hj Z τ' γ)) j (by omega) ℓ =
        C3.AAv k r Eu (PBG.y0 (x0 k r j hj Z τ γ)) j (by omega) ℓ ∧
      Eu (esI k r ⟨j, by omega⟩) (esI k r ⟨j, by omega⟩) * C3.AAv k r Eu (PBG.y0 (x0 k r j hj Z τ γ)) j (by omega) ℓ =
        C3.AAv k r Eu (PBG.y0 (x0 k r j hj Z τ γ)) j (by omega) ℓ * Eu (esI k r ⟨j, by omega⟩) (esI k r ⟨j, by omega⟩)
def Comp1OfParts : Prop := NormalFormsAtBasePoint → Comp1
def PlusPosOfParts : Prop := NormalFormsAtBasePoint → LeadingMinorsAtBasePoint → LeftActionRuleAtBasePoint → TorusDirectionAtBasePoint → FrozenX → PlusPos
def PlusZeroOfParts : Prop := NormalFormsAtBasePoint → LeadingMinorsAtBasePoint → TorusDirectionAtBasePoint → PlusZero
def MinusPosOfParts : Prop := NormalFormsAtBasePoint → LeadingMinorsAtBasePoint → ConjugateActionRuleAtBasePoint → ConjugateTorusDirectionAtBasePoint → FrozenV → MinusPos
def MinusZeroOfParts : Prop := NormalFormsAtBasePoint → LeadingMinorsAtBasePoint → ConjugateTorusDirectionAtBasePoint → MinusZero
end Formalism.FourierDecayAlt.P.CutHL


