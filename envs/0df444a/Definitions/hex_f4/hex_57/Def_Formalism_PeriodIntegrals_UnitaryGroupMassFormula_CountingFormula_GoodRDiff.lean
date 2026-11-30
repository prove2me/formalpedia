-- Prove2me | Definitions.hex_f4.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_GoodRDiff
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_GoodRDiff
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T12:43:09.348107+00:00
-- url     : https://prove2.me/theorems/f457d6a7-be49-479f-bf15-af12e2606a2b
-- title:
--   Good RDiff
-- statement:
--   Definitions and structural lemmas for Good RDiff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/GoodRDiff.lean

import Mathlib
import Definitions.hex_76.hex_15.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_GoodRDeltaC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.UnitaryGroupMassFormula.CntFormula
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal IsDedekindDomain
open Classical ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def EpDualCof : Prop :=
  ∀ D : Formalism.BasicNotions.D7, ∀ᶠ p in Filter.cofinite, ∀ z : (D.s.atP p).Ep,
    (∀ y ∈ (D.s.atP p).O, Algebra.trace (D.s.atP p).Fp (D.s.atP p).Ep (z * y) ∈ 𝒪[(D.s.atP p).Fp]) →
      z ∈ (D.s.atP p).O
def FpUnifCof : Prop :=
  ∀ D : Formalism.BasicNotions.D7, ∀ᶠ p in Filter.cofinite, ∀ x : (D.s.atP p).Fp, x ∉ 𝒪[(D.s.atP p).Fp] →
    (((Loc.resChar p : ℕ) : (D.s.atP p).Fp) * x)⁻¹ ∈ 𝒪[(D.s.atP p).Fp]
def FpDegCof : Prop :=
  ∀ D : Formalism.BasicNotions.D7, ∀ᶠ p in Filter.cofinite,
    haveI := (D.s.atP p).ellPrime
    ¬ (Loc.resChar p ∣ Module.finrank ℚ_[Loc.resChar p] (D.s.atP p).Fp)
end PI.UnitaryGroupMassFormula.CntFormula


