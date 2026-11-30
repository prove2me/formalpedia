-- Prove2me | Definitions.hex_fa.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MMatEntryMeasurable
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MMatEntryMeasurable
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T15:56:56.636942+00:00
-- url     : https://prove2.me/theorems/fafef669-e1f8-4f46-aaa3-022cac45aa4f
-- title:
--   MMat Entry Measurable
-- statement:
--   Definitions and structural lemmas for MMat Entry Measurable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/MMatEntryMeasurable.lean

import Mathlib
import Definitions.hex_0d.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_CovolNOfSteps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped ENNReal
open Matrix
noncomputable section
namespace Formalism.L2.SG.Pf.LsNc5
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
def KapInj : Prop :=
  ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word), Set.InjOn (kap X u) (X.NinfU u)
def HaarUnique : Prop :=
  ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word) (μ ν : Measure X.B.I.Ginf),
    IsHaarOnSet X.B.I (X.NinfU u) μ → IsHaarOnSet X.B.I (X.NinfU u) ν → ∃ c : ℝ≥0∞, μ = c • ν
def LebHaar : Prop :=
  ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word),
    ∃ lam : Measure X.B.I.Ginf, IsHaarOnSet X.B.I (X.NinfU u) lam ∧ lam.map (kap X u) = volume
end Formalism.L2.SG.Pf.LsNc5


