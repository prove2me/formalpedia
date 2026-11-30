-- Prove2me | Definitions.hex_1b.hex_71.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrechetContinuousContinuousOnOrbitHasDerivAt
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrechetContinuousContinuousOnOrbitHasDerivAt
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T05:48:21.453237+00:00
-- url     : https://prove2.me/theorems/1b71fb0e-45a9-40f4-bb33-7f6dc32091ce
-- title:
--   Frechet Continuous Continuous On Orbit Has Deriv At
-- statement:
--   Definitions and structural lemmas for Frechet Continuous Continuous On Orbit Has Deriv At, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FrechetContinuousContinuousOnOrbitHasDerivAt.lean

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_0a.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DerivedActionDiscreteSeriesPropertiesStatement
import Definitions.hex_27.hex_32.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdjointInverseTranslate_AnaHpartUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
namespace GlobalTheory.CWDeriv
open Filter Topology PI.UpqRep
open scoped ContDiff
section Smooth
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
end Smooth
section Rep
variable {k r : ℕ}
def DerFacts (R : Rep k r) : Prop :=
  ∀ X, InLieHpk k r X →
    (∀ v ∈ R.sm, dsig (k := k) (r := r) R.σ X v ∈ R.sm ∧
      HasDerivAt (fun t : ℝ => R.σ (NormedSpace.exp ((t : ℂ) • X)) v) (dsig (k := k) (r := r) R.σ X v) 0) ∧
    ∀ v ∈ R.sm, ∀ w ∈ R.sm, ⟪dsig (k := k) (r := r) R.σ X v, w⟫_ℂ = -⟪v, dsig (k := k) (r := r) R.σ X w⟫_ℂ
end Rep
end GlobalTheory.CWDeriv
namespace GlobalTheory
open Filter Topology CWDeriv
end GlobalTheory
end


