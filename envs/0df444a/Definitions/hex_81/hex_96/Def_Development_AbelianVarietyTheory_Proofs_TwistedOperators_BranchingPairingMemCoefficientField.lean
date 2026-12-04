-- Prove2me | Definitions.hex_81.hex_96.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BranchingPairingMemCoefficientField
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_BranchingPairingMemCoefficientField
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T16:15:48.685366+00:00
-- url     : https://prove2.me/theorems/8196aa7b-cb73-53e0-9686-da6779cd11f9
-- title:
--   Branching Pairing Mem Coefficient Field
-- statement:
--   Definitions and structural lemmas for Branching Pairing Mem Coefficient Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BranchingPairingMemCoefficientField.lean

import Mathlib
import Definitions.hex_e4.hex_db.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_FormulaAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_c9.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueIsFunForm
import Definitions.hex_7f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TensorMapDescent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest Formalism.IndefR.WeilFull GlobalTheory.RowClaim
noncomputable section
namespace GlobalTheory.BrRat
open MvPolynomial Formalism.L2.Col Formalism.L2.Ker
section General
variable {ι : Type} [Fintype ι] {n : ℕ}
end General
end GlobalTheory.BrRat
namespace GlobalTheory.RowClaim
end GlobalTheory.RowClaim


