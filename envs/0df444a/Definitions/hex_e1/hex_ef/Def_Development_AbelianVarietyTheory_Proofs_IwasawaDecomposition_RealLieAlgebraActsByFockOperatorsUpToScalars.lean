-- Prove2me | Definitions.hex_e1.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RealLieAlgebraActsByFockOperatorsUpToScalars
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RealLieAlgebraActsByFockOperatorsUpToScalars
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T16:23:50.317487+00:00
-- url     : https://prove2.me/theorems/e1ef6d99-a2ca-59e5-a790-12bb33f78adf
-- title:
--   Real Lie Algebra Acts By Fock Operators Up To Scalars
-- statement:
--   Definitions and structural lemmas for Real Lie Algebra Acts By Fock Operators Up To Scalars, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RealLieAlgebraActsByFockOperatorsUpToScalars.lean

import Mathlib
import Definitions.hex_f1.hex_04.Def_Formalism_LocalToGlobal_IndefiniteReal_WeilFull
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_1c.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MulNonsingInvCancelRightGram
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.LieFock
section Abstract
end Abstract
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.RealWeil GlobalTheory.Mem.Lift GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators Complex
open scoped Classical Real ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V W : HSp D} (A : Fr V) (B : Fr W)
variable {θ : InfFam D} {ψ : AddChar (AF D.host.F) ℂ} {σ : (D.what₂.Tau → ℂ) →+ Formalism.L2.Theta.AE D}
end GlobalTheory.LieFock
end


