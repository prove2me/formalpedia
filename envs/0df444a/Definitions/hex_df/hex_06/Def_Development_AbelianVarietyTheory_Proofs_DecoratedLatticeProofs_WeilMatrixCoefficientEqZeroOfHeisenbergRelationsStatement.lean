-- Prove2me | Definitions.hex_df.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilMatrixCoefficientEqZeroOfHeisenbergRelationsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilMatrixCoefficientEqZeroOfHeisenbergRelationsStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T16:44:41.620689+00:00
-- url     : https://prove2.me/theorems/df06db9c-d05b-5c19-abe6-f98d52de60c6
-- title:
--   Weil Matrix Coefficient Eq Zero Of Heisenberg Relations Statement
-- statement:
--   Definitions and structural lemmas for Weil Matrix Coefficient Eq Zero Of Heisenberg Relations Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WeilMatrixCoefficientEqZeroOfHeisenbergRelationsStatement.lean

import Mathlib
import Definitions.hex_dd.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilMatrixCoefficientEqZeroOfHeisenbergRelations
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


