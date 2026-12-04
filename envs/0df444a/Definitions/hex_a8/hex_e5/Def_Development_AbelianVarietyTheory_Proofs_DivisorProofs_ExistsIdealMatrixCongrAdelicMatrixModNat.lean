-- Prove2me | Definitions.hex_a8.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdealMatrixCongrAdelicMatrixModNat
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdealMatrixCongrAdelicMatrixModNat
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T13:41:42.122139+00:00
-- url     : https://prove2.me/theorems/a8e51ea3-69a3-5392-9d6a-5d3255dce0c6
-- title:
--   Exists Ideal Matrix Congr Adelic Matrix Mod Nat
-- statement:
--   Definitions and structural lemmas for Exists Ideal Matrix Congr Adelic Matrix Mod Nat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIdealMatrixCongrAdelicMatrixModNat.lean

import Mathlib
import Definitions.hex_3f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetVecEq
import Definitions.hex_29.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmFiniteAdeleStrongApproxModAdelicIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum GlobalTheory.NormSum GlobalTheory.FunObj.StdDatum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)
noncomputable section
namespace GlobalTheory.FunObj.CosetApprox
end GlobalTheory.FunObj.CosetApprox


