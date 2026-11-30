-- Prove2me | Definitions.hex_02.hex_09.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_HcFormalDegreeOfDiscreteSeriesFormalDegree
-- name    : Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_HcFormalDegreeOfDiscreteSeriesFormalDegree
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T14:50:43.833574+00:00
-- url     : https://prove2.me/theorems/020935c2-7a51-538b-9920-3eb13c2a395c
-- title:
--   Hc Formal Degree Of Discrete Series Formal Degree
-- statement:
--   Definitions and structural lemmas for Hc Formal Degree Of Discrete Series Formal Degree, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GlobalTheta/HcFormalDegreeOfDiscreteSeriesFormalDegree.lean

import Mathlib
import Definitions.hex_1c.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DiscreteSeriesWithDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.BasicNotions Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.IndefiniteRowSideFullHecke.SignatureFrame
open scoped InnerProductSpace
noncomputable section
namespace GlobalTheory.Published
def DiscreteSeriesFormalDegree : Prop :=
  ∀ (c : CDHaar) (n P Q : ℕ) (ε : Fin n → Bool) (F : SignFrame ε P Q) (lam : Fin n → ℝ),
    (StrictAnti lam ∧ ∀ a, ∃ m : ℤ, lam a - ((n : ℝ) - 1) / 2 = (m : ℝ)) →
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)),

      ((CompleteSpace H ∧ Nontrivial H ∧ IsURepOn (UJset ε) π ∧ IsIrredOn (UJset ε) π ∧ IsSqIntOn ε π) ∧

        HasInfChar ε (fun a => (lam a : ℂ)) π ∧

        (∃! S : Submodule ℂ H, IsKTypeOf ε π (lam + rhoN ε - rhoC ε) S) ∧

        ∀ (μ : Fin n → ℝ) (S : Submodule ℂ H), IsKTypeOf ε π μ S →
          ∃ k : Fin n → Fin n → ℕ, (∀ a b, k a b ≠ 0 → a < b) ∧
            μ = (lam + rhoN ε - rhoC ε) + ∑ a, ∑ b, (k a b : ℝ) • root a b) ∧

      IsFdeg (cdMeasure c F) π
        ((∏ a : Fin n, ∏ b ∈ Ioi a, (lam a - lam b)) /
          ∏ a : Fin n, ∏ b ∈ Ioi a, (((b : ℕ) : ℝ) - ((a : ℕ) : ℝ)))
end GlobalTheory.Published


