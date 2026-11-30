-- Prove2me | Definitions.hex_17.hex_75.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_HodgeTateNormComparison
-- name    : Development_AutomorphicSpectrum_Statements_AlgebraStatements_HodgeTateNormComparison
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T08:57:28.087652+00:00
-- url     : https://prove2.me/theorems/17750806-837c-5003-be0a-e9943aa99a56
-- title:
--   Hodge Tate Norm Comparison
-- statement:
--   Definitions and structural lemmas for Hodge Tate Norm Comparison, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Statements/AlgebraStatements/HodgeTateNormComparison.lean

import Mathlib
import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.HT
open Module NumberField
def HodgeTateNormComparison : Prop :=
  ∀ (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C],
    v.Integers O → ∀ (E : Type) [Field E] [NumberField E] (c : E ≃+* E), (∀ x, c (c x) = x) →
    ∀ (κ : O) (N : ℕ) (V Ω : Type) [AddCommGroup V] [Module C V] [Module O V] [IsScalarTower O C V]
      [AddCommGroup Ω] [Module C Ω] [Module O Ω] [IsScalarTower O C Ω] (P : HTPoint C O c κ N V Ω)
      (Ψ : Type) [Fintype Ψ] (τ : Ψ → (E →+* C)) (j k : Ψ → ℕ)
      (bW : ∀ s, Basis (Fin (j s)) C (P.Wsp (τ s))) (bΩ : ∀ s, Basis (Fin (k s)) C (P.Ωsp (τ s)))
      (lW : ∀ s, Fin (j s) → ℝ) (lΩ : ∀ s, Fin (k s) → ℝ),
      |P.phiDiff v τ bW bΩ lW lΩ| ≤
        ∑ s, (-Real.log (v (algebraMap O C κ)) * ((∑ i, |lW s i|) + ∑ i, |lΩ s i|) +
          -Real.log (diffAbs v (τ s)) * |∑ i, lW s i|)
def ChartSequence : Prop :=
  ∀ (A K : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A] [Field K] [Algebra A K]
    [IsFractionRing A K] [CharZero K] (E : Type) [Field E] [NumberField E] (c : E ≃+* E), (∀ x, c (c x) = x) →
    ∀ (p R N : ℕ) [Fact p.Prime] (Ω : Type) [AddCommGroup Ω] [Module K Ω] [Module A Ω] [IsScalarTower A K Ω]
      (D : HTChart A K c p R N Ω) (κ : A) (m : ℕ), κ * (p : A) ^ m ∣ (p : A) ^ R → D.HasTestPoints κ →
      Module.Projective A D.om' →
      (D.om' ≤ D.om ∧ ∀ x ∈ D.om, κ • x ∈ D.om') ∧
      ∀ (σ : E →+* K) (d d' : A), GeneratesDiff σ d → GeneratesDiff (σ.comp c.toRingHom) d' →
        Module.Projective A (D.omHT σ) → Module.Projective A (D.omHT (σ.comp c.toRingHom)) →
        ∃ i, D.IsDualMap σ d m i ∧ D.ExactMod σ m i
end GlobalTheory.CompanionTheory.Ar.HT


