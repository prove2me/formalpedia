-- Prove2me | Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_LevelLetterCocycles_CurveIdealTorusProperties
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_CurveIdealTorusProperties
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T17:38:46.387106+00:00
-- url     : https://prove2.me/theorems/659bb862-ea58-5029-ab64-b0836d9ec73c
-- title:
--   Curve Ideal Torus Properties
-- statement:
--   Definitions and structural lemmas for Curve Ideal Torus Properties, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CurveIdealTorusProperties.lean

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open scoped ENNReal
namespace Formalism.MainNotions.BlochKatoReduction
namespace Gen
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
  (bkP : BKPh X)
def ReducedLevelRaisingAt (N0 : X.Tw → ℕ) (i : X.Tw) : Prop :=
  SetHyp bkP i → ∀ eps' : ℝ, 0 < eps' → ∀ A : Finset (HeightOneSpectrum (𝓞 D.host.E)),
  ∃ (Q : Finset (HeightOneSpectrum (𝓞 D.host.E))) (k' : ℕ) (ψ' : X.RCG i Q →* (X.Ok i k')ˣ),
    PsiOk i A Q k' ψ' ∧ partAT bkP i Q k' ψ' eps' ∧ partC N0 i Q k' ψ' eps' ∧ partD i Q k' ψ' eps'
def ReducedMainClauses (N0 : X.Tw → ℕ) (i : X.Tw) : Prop :=
  SetHyp bkP i → ∀ eps' : ℝ, 0 < eps' → ∀ A : Finset (HeightOneSpectrum (𝓞 D.host.E)),
  ∃ (Q : Finset (HeightOneSpectrum (𝓞 D.host.E))) (k' : ℕ) (ψ' : X.RCG i Q →* (X.Ok i k')ˣ),
    PsiOk i A Q k' ψ' ∧ partAT bkP i Q k' ψ' eps' ∧ partC N0 i Q k' ψ' eps' ∧ partD i Q k' ψ' eps'
def ReducedBaseClausesAt (i : X.Tw) : Prop :=
  SetHyp bkP i → ∀ eps' : ℝ, 0 < eps' → ∀ A : Finset (HeightOneSpectrum (𝓞 D.host.E)),
  ∃ (Q : Finset (HeightOneSpectrum (𝓞 D.host.E))) (k' : ℕ) (ψ' : X.RCG i Q →* (X.Ok i k')ˣ),
    PsiOk i A Q k' ψ' ∧ partAT bkP i Q k' ψ' eps' ∧ partD i Q k' ψ' eps'
end Gen
variable (D : Formalism.BasicNotions.D7)
def CurveIdealTorusProperties (bkP : BK D) (N0 : D.ntw.Tw → ℕ) : Prop := ∀ i, D.ntw.NonzeroIndexPlace i → Gen.ReducedLevelRaisingAt (pin bkP) N0 i
def ReducedMainClausesAll (bkP : BK D) (N0 : D.ntw.Tw → ℕ) : Prop := ∀ i, D.ntw.NonzeroIndexPlace i → Gen.ReducedMainClauses (pin bkP) N0 i
def ReducedBaseClauses (bkP : BK D) : Prop := ∀ i, D.ntw.NonzeroIndexPlace i → Gen.ReducedBaseClausesAt (pin bkP) i
end Formalism.MainNotions.BlochKatoReduction
end


