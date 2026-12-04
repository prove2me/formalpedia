-- Prove2me | Definitions.hex_18.hex_63.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRationalLeviScalingIsotropicFrame
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRationalLeviScalingIsotropicFrame
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T10:55:09.589505+00:00
-- url     : https://prove2.me/theorems/1863d08d-5ed1-5de3-8f2d-8bc62347c7f2
-- title:
--   Exists Rational Levi Scaling Isotropic Frame
-- statement:
--   Definitions and structural lemmas for Exists Rational Levi Scaling Isotropic Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsRationalLeviScalingIsotropicFrame.lean

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LeviScale
section Alg
variable {E : Type} [Field E] [CharZero E] (σ : E →+* E)
end Alg
end GlobalTheory.LeviScale


