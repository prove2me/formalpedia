-- Prove2me | Definitions.hex_4a.hex_2e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_CuspidalOrbitalIntegrals
-- name    : Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_CuspidalOrbitalIntegrals
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T16:11:32.885418+00:00
-- url     : https://prove2.me/theorems/4a2eb792-62a3-5230-b09b-a2f2e6759386
-- title:
--   Cuspidal Orbital Integrals
-- statement:
--   Definitions and structural lemmas for Cuspidal Orbital Integrals, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/CuspidalOrbitalIntegrals.lean

import Mathlib
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PseudoCoefficientUpqTrivial
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
import Definitions.hex_59.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleCoefficientsAnalytic
import Definitions.hex_e1.hex_c1.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PseudoCoefficientExistence
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar IsSqIntIrr)
open GlobalTheory.Orb (ujMat ujRep CcMat IsBiFinite IsUnitEquiv IsCharFn IsRegSS cent HasOrbInt quotMeas)
open GlobalTheory.AutomorphicL2Unitary (IsTopIrreducible)
open GlobalTheory.HCChar GlobalTheory.Published GlobalTheory.Published.Langlands
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
namespace GlobalTheory.Published
def CuspidalOrbitalIntegrals : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool) (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    (σ : Matrix (Fin n) (Fin n) ℂ → (X →L[ℂ] X)) (h : IsSqIntIrr ε σ) (μ : Measure (UJ ε)) [μ.IsHaarMeasure],
    ∀ f ∈ CcMat (ujMat ε), IsBiFinite (KG ε) f → HasPseudoTraces ε μ (ujRep h.2.2.1) f →
    ∀ Θ : UJ ε → ℂ, IsCharFn (ujMat ε) μ (ujRep h.2.2.1) Θ → ∀ s, IsRegSS (ujMat ε s) →
      ∀ (dt : Measure (cent s)) [dt.IsHaarMeasure] [dt.IsMulRightInvariant],
        (IsCompact (cent s : Set (UJ ε)) → HasOrbInt μ s dt f (conj (Θ s) / dt.real Set.univ)) ∧
        (¬ IsCompact (cent s : Set (UJ ε)) → HasOrbInt μ s dt f 0)
end GlobalTheory.Published
end


