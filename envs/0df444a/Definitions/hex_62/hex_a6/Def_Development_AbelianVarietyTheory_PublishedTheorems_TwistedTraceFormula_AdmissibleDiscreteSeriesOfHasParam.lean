-- Prove2me | Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
-- name    : Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T13:17:46.949601+00:00
-- url     : https://prove2.me/theorems/62a6f8ee-c231-4bed-8f86-dafbef3baae7
-- title:
--   Admissible Discrete Series Of Has Param
-- statement:
--   Definitions and structural lemmas for Admissible Discrete Series Of Has Param, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/AdmissibleDiscreteSeriesOfHasParam.lean

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_a4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NotTrivialAndTwist
import Definitions.hex_9f.hex_bc.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_BlattnerShiftsSignedParameters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.L2.Theta Matrix
noncomputable section
namespace GlobalTheory.CoverDS
variable {p q : ℕ} {T : GrpData p q}
def UnitEquiv (R R' : DSRep T) : Prop :=
  ∃ U : R.U.H ≃ₗᵢ[ℂ] R'.U.H, ∀ g x, U (R.U.π g x) = R'.U.π g (U x)
def InCone (lam μ : Ix p q → ℚ) : Prop :=
  ∃ m : Ix p q → Ix p q → ℕ, (∀ a b, m a b ≠ 0 → lam b < lam a) ∧
    μ = fun c => blattner lam c +
      ∑ a, ∑ b, (m a b : ℚ) * ((if c = a then 1 else 0) - (if c = b then 1 else 0))
def HasTypes (R : DSRep T) (lam : Ix p q → ℚ) : Prop :=
  Module.finrank ℂ ↥(hwSub R.HK.act (blattner lam)) = 1 ∧
  (∀ v, casimir R.HK.act v = (((normSq lam - rhoSq (p + q) : ℚ)) : ℂ) • v) ∧
  ∀ (μ : Ix p q → ℚ) v, IsHW R.HK.act μ v → InCone lam μ
end GlobalTheory.CoverDS
namespace GlobalTheory.Published
open GlobalTheory.CoverDS
def DiscreteSeriesCover : Prop :=
  ∀ (p q : ℕ), 1 ≤ p + q → ∀ T : GrpData p q,
    ∃ D : {lam : Ix p q → ℚ // IsParam lam} → DSRep T,
      (∀ lam, HasTypes (D lam) lam.1) ∧ ∀ R : DSRep T, ∃ lam, UnitEquiv R (D lam)
end GlobalTheory.Published
namespace GlobalTheory.CoverDS
open GlobalTheory.Published
variable {p q : ℕ} {T : GrpData p q}
end GlobalTheory.CoverDS
end


