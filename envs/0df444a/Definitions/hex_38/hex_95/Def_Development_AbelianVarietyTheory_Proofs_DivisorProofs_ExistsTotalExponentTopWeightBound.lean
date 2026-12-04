-- Prove2me | Definitions.hex_38.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTotalExponentTopWeightBound
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTotalExponentTopWeightBound
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T14:00:48.429191+00:00
-- url     : https://prove2.me/theorems/38957412-9e5e-5865-a90a-8fdb7dd95d1c
-- title:
--   Exists Total Exponent Top Weight Bound
-- statement:
--   Definitions and structural lemmas for Exists Total Exponent Top Weight Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTotalExponentTopWeightBound.lean

import Mathlib
import Definitions.hex_14.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_RecursionInclusionExceptional
import Definitions.hex_16.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeylLatticeExactExponentBlockCut
import Definitions.hex_dd.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BrPairFApply
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_c9.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueIsFunForm
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_53.hex_39.Def_Formalism_PieriBlockIdeals_StatementLA
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_e4.hex_db.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_FormulaAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat GlobalTheory.SumSize
open Formalism.DivisionValues (vw lw)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.FinSize
open Finset
def extN {n : ℕ} (ν : Fin n → ℕ) : ℕ → ℕ := fun i => if h : i < n then ν ⟨i, h⟩ else 0
end GlobalTheory.FinSize
namespace GlobalTheory.FinSize
open Finset GlobalTheory.SignedHC
end GlobalTheory.FinSize
namespace GlobalTheory.FinSize
end GlobalTheory.FinSize
end


