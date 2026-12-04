-- Prove2me | Definitions.hex_47.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OneTmulSmulEqAddOfAlgebraMapEqAdd
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_OneTmulSmulEqAddOfAlgebraMapEqAdd
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T04:40:53.324665+00:00
-- url     : https://prove2.me/theorems/471a20cb-9ad3-538d-8e9c-bfe0801dc9fa
-- title:
--   One Tmul Smul Eq Add Of Algebra Map Eq Add
-- statement:
--   Definitions and structural lemmas for One Tmul Smul Eq Add Of Algebra Map Eq Add, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/OneTmulSmulEqAddOfAlgebraMapEqAdd.lean

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_22.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ChainMatrices
import Definitions.hex_94.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDecompChainSpaceDefiniteAddNormalFrame
import Definitions.hex_23.hex_f1.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Adelic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta IsDedekindDomain NumberField Matrix
open scoped TensorProduct
namespace GlobalTheory.DetNorm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Local
open Formalism.BasicNotions.Examples₂
variable {R : Ranks} (H : Host R)
end Local
section Global
open GlobalTheory.StdFrames GlobalTheory.IndefiniteRowSideFullHecke.ChainMatrices Formalism.BasicNotions.Examples₂ Formalism.IndefR.Datum
variable {D : D7}
def iR (D : D7) : FiniteAdeleRing (𝓞 D.host.F) D.host.F →+* Ef D :=
  (Algebra.TensorProduct.includeRight :
    FiniteAdeleRing (𝓞 D.host.F) D.host.F →ₐ[D.host.F] D.host.E ⊗[D.host.F] FiniteAdeleRing (𝓞 D.host.F) D.host.F)
def IsN (D : D7) (x : D.host.E) : Prop := ∃ y : Ef D, sg D y * y = eToEAf D x
end Global
end GlobalTheory.DetNorm
end


