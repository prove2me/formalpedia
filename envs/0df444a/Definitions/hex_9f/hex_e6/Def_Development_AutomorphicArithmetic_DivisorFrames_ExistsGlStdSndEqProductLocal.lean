-- Prove2me | Definitions.hex_9f.hex_e6.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsGlStdSndEqProductLocal
-- name    : Development_AutomorphicArithmetic_DivisorFrames_ExistsGlStdSndEqProductLocal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:31:18.931311+00:00
-- url     : https://prove2.me/theorems/9fe67729-6d2d-5e8f-93d5-1136e1fb92a6
-- title:
--   Exists Gl Std Snd Eq Product Local
-- statement:
--   Definitions and structural lemmas for Exists Gl Std Snd Eq Product Local, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsGlStdSndEqProductLocal.lean

import Mathlib
import Definitions.hex_43.hex_44.Def_Development_AutomorphicArithmetic_LocalEmbeddings_FinMatchDefs
import Definitions.hex_50.hex_1e.Def_Development_AutomorphicArithmetic_DivisorFrames_MemIntAfAndInIdIffSplitComponents
import Definitions.hex_eb.hex_df.Def_Development_AutomorphicArithmetic_DivisorFrames_UnitCharIdempotentSumEqProdOverSplitPlaces
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints GlobalTheory.Grid GlobalTheory.ChainFr GlobalTheory.SquareComm GlobalTheory.FinMatch
open scoped TensorProduct ComplexConjugate GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Classical
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model piW chrW unifAt latAtV At SInf)
open GlobalTheory.TripleRead (thO ptO)
open GlobalTheory.AdelicU (evFin splitPrime)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


