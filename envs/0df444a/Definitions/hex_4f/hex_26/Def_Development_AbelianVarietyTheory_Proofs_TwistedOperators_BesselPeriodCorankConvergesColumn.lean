-- Prove2me | Definitions.hex_4f.hex_26.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselPeriodCorankConvergesColumn
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselPeriodCorankConvergesColumn
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T12:19:35.233414+00:00
-- url     : https://prove2.me/theorems/4f26af69-ef66-59c2-9019-0d8680d46f59
-- title:
--   Bessel Period Corank Converges Column
-- statement:
--   Definitions and structural lemmas for Bessel Period Corank Converges Column, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BesselPeriodCorankConvergesColumn.lean

import Mathlib
import Definitions.hex_e4.hex_db.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_FormulaAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAllTiedPerTied
import Definitions.hex_48.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousCoeffBlockAct
import Theorems.hex_c3.hex_84.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LevelPlusSubgroup_mem_cols

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim MeasureTheory
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.RowBplus
open GlobalTheory.Per GlobalTheory.Per.Inhab
open scoped Pointwise
variable {D : D7}
section Col
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols levPlus mem_cols)
variable {T : Type} {L : LevCh D T} {sc : Consts} (G : GridData L sc) (θ : InfFam D)
end Col
end GlobalTheory.RowBplus


