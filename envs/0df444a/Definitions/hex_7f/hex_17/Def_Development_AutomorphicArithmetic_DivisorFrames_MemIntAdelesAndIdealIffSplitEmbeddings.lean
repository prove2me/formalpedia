-- Prove2me | Definitions.hex_7f.hex_17.Def_Development_AutomorphicArithmetic_DivisorFrames_MemIntAdelesAndIdealIffSplitEmbeddings
-- name    : Development_AutomorphicArithmetic_DivisorFrames_MemIntAdelesAndIdealIffSplitEmbeddings
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T15:05:22.064009+00:00
-- url     : https://prove2.me/theorems/7f1772b1-ce7b-5286-a724-e1bbd050874b
-- title:
--   Mem Int Adeles And Ideal Iff Split Embeddings
-- statement:
--   Definitions and structural lemmas for Mem Int Adeles And Ideal Iff Split Embeddings, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/MemIntAdelesAndIdealIffSplitEmbeddings.lean

import Mathlib
import Definitions.hex_7b.hex_a2.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ComplEquivEvW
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


