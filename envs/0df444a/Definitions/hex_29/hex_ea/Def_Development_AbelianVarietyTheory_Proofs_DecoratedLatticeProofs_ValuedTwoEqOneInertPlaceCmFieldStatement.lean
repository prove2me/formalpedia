-- Prove2me | Definitions.hex_29.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ValuedTwoEqOneInertPlaceCmFieldStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ValuedTwoEqOneInertPlaceCmFieldStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T21:18:37.276969+00:00
-- url     : https://prove2.me/theorems/29ea0de3-ba32-5739-933d-18f44412a4c3
-- title:
--   Valued Two Eq One Inert Place Cm Field Statement
-- statement:
--   Definitions and structural lemmas for Valued Two Eq One Inert Place Cm Field Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ValuedTwoEqOneInertPlaceCmFieldStatement.lean

import Mathlib
import Definitions.hex_3e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ValuedTwoEqOneInertPlaceCmField
import Mathlib
import Definitions.hex_e4.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SpanRhoTEqTop
import Definitions.hex_6e.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PiEqOfFinPart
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
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto GlobalTheory.LFun GlobalTheory.AdelicU GlobalTheory.PRep
open GlobalTheory.FinZeta (Gv embV Kv VacFin IsLocKer KerU)
open GlobalTheory.SphTheta (IsStd CayleyRule intMat liftPar)
open Formalism.UG (IsUnifV qV IsUnramInv GU KU IsInertAt Hecke IsCommensurated Tj SatU ordL Ov)
open Formalism.MainNotions.SchurIrreducible (IsSplit)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.InertFrameLoc


