-- Prove2me | Definitions.hex_0b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CwContIntegralComm
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_CwContIntegralComm
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:31:14.167714+00:00
-- url     : https://prove2.me/theorems/0b1d9e43-6612-4c6f-9831-e77aee20f2d3
-- title:
--   Cw Cont Integral Comm
-- statement:
--   Definitions and structural lemmas for Cw Cont Integral Comm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CwContIntegralComm.lean

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_7c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DiscreteSeriesUnitarySmoothBasic
import Definitions.hex_4a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DerivedActionDiscreteSeriesProperties
import Definitions.hex_1b.hex_71.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrechetContinuousContinuousOnOrbitHasDerivAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory
open scoped InnerProductSpace ENNReal
noncomputable section
namespace GlobalTheory.CWIntegral
open PI.UpqRep GlobalTheory.CWDeriv
variable {k r : ℕ}
def linOn (R : Rep k r) {V : Type} [AddCommGroup V] [Module ℂ V] (B : R.H → V)
    (ha : ∀ v ∈ R.sm, ∀ w ∈ R.sm, B (v + w) = B v + B w) (hs : ∀ (a : ℂ), ∀ v ∈ R.sm, B (a • v) = a • B v) :
    R.smSub →ₗ[ℂ] V where
  toFun v := B v
  map_add' v w := ha _ v.2 _ w.2
  map_smul' a v := hs a _ v.2
end GlobalTheory.CWIntegral
namespace GlobalTheory
open PI.UpqRep GlobalTheory.CWDeriv GlobalTheory.CWIntegral
end GlobalTheory
end


