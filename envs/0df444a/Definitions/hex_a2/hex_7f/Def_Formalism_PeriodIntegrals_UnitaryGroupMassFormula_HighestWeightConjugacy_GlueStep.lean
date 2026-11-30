-- Prove2me | Definitions.hex_a2.hex_7f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_GlueStep
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_GlueStep
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T17:12:09.69704+00:00
-- url     : https://prove2.me/theorems/a27f589d-38d2-440e-a3d1-018b5c8d7966
-- title:
--   Glue Step
-- statement:
--   Definitions and structural lemmas for Glue Step, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightConjugacy/GlueStep.lean

import Definitions.hex_e1.hex_7e.Def_Formalism_PeriodIntegrals_HwConjInf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.L2.NG ReciprocityTheory.Aut
namespace PI.UnitaryGroupMassFormula.HwConjInf
def HwConjW : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ) (a : AlgWt L n) (τ : L →+* ℂ) (lam lam' : Fin n → ℤ),
    a.HWAt τ lam → a.HWAt (ComplexEmbedding.conjugate τ) lam' → lam' = fun i => -lam (Fin.rev i)
def HwUniqAt : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ) (a : AlgWt L n) (τ : L →+* ℂ) (lam mu : Fin n → ℤ),
    a.HWAt τ lam → a.HWAt τ mu → lam = mu
def ConjSwap : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ) (a : AlgWt L n) (τ : L →+* ℂ) (lam' : Fin n → ℤ),
    a.HWAt (ComplexEmbedding.conjugate τ) lam' → a.HWAt τ (fun i => -lam' (Fin.rev i))
def ratPt {L : Type} [Field L] {n : ℕ} (γ₀ : Matrix (Fin n) (Fin n) L) : (L →+* ℂ) × Fin n × Fin n → ℂ :=
  fun p => p.1 (γ₀ p.2.1 p.2.2)
def InV {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} (y : (L →+* ℂ) × Fin n × Fin n → ℂ) : Prop :=
  ∀ σ : L →+* ℂ, ∃ B : GL (Fin n) ℂ, ∀ i j,
    y (σ, i, j) = B.val i j ∧ y (ComplexEmbedding.conjugate σ, i, j) = (B⁻¹).val j i
def DensStep : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ) (F : MvPolynomial ((L →+* ℂ) × Fin n × Fin n) ℂ),
    (∀ γ₀ ∈ GQ0 L n, MvPolynomial.eval (ratPt (γ₀ : Matrix (Fin n) (Fin n) L)) F = 0) →
    ∀ y, InV y → MvPolynomial.eval y F = 0
def gPt {n : ℕ} (g : GL (Fin n) ℂ) : Bool × Fin n × Fin n → ℂ := fun p =>
  if p.1 then g.val p.2.1 p.2.2 else (g⁻¹).val p.2.2 p.2.1
def GLStep : Prop :=
  ∀ (n : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
    (R : GL (Fin n) ℂ → Matrix ι ι ℂ) (Q : ι → ι → MvPolynomial (Bool × Fin n × Fin n) ℂ),
    (∀ g i j, R g i j = MvPolynomial.eval (gPt g) (Q i j)) →
    (∀ g h, R (g * h) = R g * R h) →
    ∀ (S : Set (Matrix ι ι ℂ)), (∀ s ∈ S, ∀ g, s * R g = R g * s) →
    ∀ (v u : ι → ℂ) (lam mu : Fin n → ℤ),
    (∀ B : GL (Fin n) ℂ, B.val.BlockTriangular id → Matrix.mulVec (R B) v = (∏ i, B.val i i ^ lam i) • v) →
    (∀ B : GL (Fin n) ℂ, B.val.BlockTriangular id → Matrix.mulVec (R B) u = (∏ i, B.val i i ^ mu i) • u) →
    Submodule.span ℂ {w | ∃ s ∈ S, ∃ g, w = Matrix.mulVec s (Matrix.mulVec (R g) v)} = ⊤ →
    Submodule.span ℂ {w | ∃ s ∈ S, ∃ g, w = Matrix.mulVec s (Matrix.mulVec (R g) u)} = ⊤ →
    v ≠ 0 → u ≠ 0 → lam = mu
def GlueStep : Prop := DensStep → GLStep → HwUniqAt
end PI.UnitaryGroupMassFormula.HwConjInf


