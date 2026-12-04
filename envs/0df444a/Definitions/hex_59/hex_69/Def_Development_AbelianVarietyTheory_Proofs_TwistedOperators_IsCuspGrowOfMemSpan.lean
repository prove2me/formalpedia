-- Prove2me | Definitions.hex_59.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsCuspGrowOfMemSpan
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsCuspGrowOfMemSpan
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T10:14:16.17174+00:00
-- url     : https://prove2.me/theorems/59698c63-a671-5deb-9894-f7953bf19449
-- title:
--   Is Cusp Grow Of Mem Span
-- statement:
--   Definitions and structural lemmas for Is Cusp Grow Of Mem Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsCuspGrowOfMemSpan.lean

import Mathlib
import Definitions.hex_75.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteSupport
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_1e.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SqNormIntegralFundamentalDomainEqL2NormSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open Matrix MeasureTheory GlobalTheory.Chain GlobalTheory.Chain.RealIt
open scoped TensorProduct InnerProductSpace Classical
open GlobalTheory.Chain.IoLift
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Chain.CuspGrowSpace
variable {D : D7} {θ : InfFam D} {V : HSp D} {φ ψ : GA D V → ℂ}
end GlobalTheory.Chain.CuspGrowSpace
end


