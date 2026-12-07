-- Prove2me | Definitions.hex_0e.hex_2c.Def_Development_AutomorphicArithmetic_DivisorFrames_StdSectionSecondEqProdLocal
-- name    : Development_AutomorphicArithmetic_DivisorFrames_StdSectionSecondEqProdLocal
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T16:28:54.735519+00:00
-- url     : https://prove2.me/theorems/0e2c0497-9fc3-5d0f-8ae2-8255eda9891c
-- title:
--   Std Section Second Eq Prod Local
-- statement:
--   Definitions and structural lemmas for Std Section Second Eq Prod Local, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/StdSectionSecondEqProdLocal.lean

import Mathlib
import Definitions.hex_7b.hex_a2.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ComplEquivEvW
import Definitions.hex_7f.hex_17.Def_Development_AutomorphicArithmetic_DivisorFrames_MemIntAdelesAndIdealIffSplitEmbeddings
import Definitions.hex_99.hex_51.Def_Development_AutomorphicArithmetic_DivisorFrames_UnitCharIdempotentSumEqProdUnitInd
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix ValuativeRel
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels ComplexConjugate
open GlobalTheory.FunObj GlobalTheory.StdFrames GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.LFun.SplitTie
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chars Rep Acts SInf At piW chrW)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


