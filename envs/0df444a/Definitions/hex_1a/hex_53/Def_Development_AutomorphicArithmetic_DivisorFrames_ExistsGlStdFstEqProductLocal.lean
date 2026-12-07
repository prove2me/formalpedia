-- Prove2me | Definitions.hex_1a.hex_53.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsGlStdFstEqProductLocal
-- name    : Development_AutomorphicArithmetic_DivisorFrames_ExistsGlStdFstEqProductLocal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:30:21.485575+00:00
-- url     : https://prove2.me/theorems/1a53bae1-ea91-53bd-b7ed-9ab796fbfe93
-- title:
--   Exists Gl Std Fst Eq Product Local
-- statement:
--   Definitions and structural lemmas for Exists Gl Std Fst Eq Product Local, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsGlStdFstEqProductLocal.lean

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


