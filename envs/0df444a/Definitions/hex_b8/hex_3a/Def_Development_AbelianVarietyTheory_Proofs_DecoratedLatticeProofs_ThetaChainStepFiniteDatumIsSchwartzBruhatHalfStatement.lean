-- Prove2me | Definitions.hex_b8.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaChainStepFiniteDatumIsSchwartzBruhatHalfStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaChainStepFiniteDatumIsSchwartzBruhatHalfStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T16:40:07.165895+00:00
-- url     : https://prove2.me/theorems/b83a76ef-9b48-530c-80d8-ad939dce9f58
-- title:
--   Theta Chain Step Finite Datum Is Schwartz Bruhat Half Statement
-- statement:
--   Definitions and structural lemmas for Theta Chain Step Finite Datum Is Schwartz Bruhat Half Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaChainStepFiniteDatumIsSchwartzBruhatHalfStatement.lean

import Mathlib
import Definitions.hex_1e.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaChainStepFiniteDatumIsSchwartzBruhatHalf
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Classical


