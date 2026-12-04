-- Prove2me | Definitions.hex_66.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NegativeIndexAdditive
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_NegativeIndexAdditive
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T10:09:15.758253+00:00
-- url     : https://prove2.me/theorems/66aaf712-e1a8-54df-a459-48002bcf9f86
-- title:
--   Negative Index Additive
-- statement:
--   Definitions and structural lemmas for Negative Index Additive, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NegativeIndexAdditive.lean

import Mathlib
import Definitions.hex_62.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatInOfUnit
import Definitions.hex_c6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSignatureFromBlocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped Pointwise TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Grid GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle GlobalTheory.ConstRatio
namespace GlobalTheory.SumSig
section Change
variable {E : Type} [Field E] [NumberField E] [StarRing E]
end Change
end GlobalTheory.SumSig


