-- Prove2me | Definitions.hex_b1.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPartialFourierColumnBlockSchwartzBruhatStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPartialFourierColumnBlockSchwartzBruhatStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T15:19:52.472213+00:00
-- url     : https://prove2.me/theorems/b1991f7a-27fb-5c8a-85e1-60199cf024bb
-- title:
--   Exists Partial Fourier Column Block Schwartz Bruhat Statement
-- statement:
--   Definitions and structural lemmas for Exists Partial Fourier Column Block Schwartz Bruhat Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsPartialFourierColumnBlockSchwartzBruhatStatement.lean

import Mathlib
import Definitions.hex_5f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPartialFourierColumnBlockSchwartzBruhat
import Mathlib
import Definitions.hex_cb.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocIsoRefl
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames GlobalTheory.BigNZ GlobalTheory.AdelicU
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation (spV spW spW₁ spV₁ Num IsTripleOf IsDatumA IsDatumB mulG colV adjV₁)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chars Rep IsTriple Acts SInf At piW psiLoc chrW)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.FlipMatch


