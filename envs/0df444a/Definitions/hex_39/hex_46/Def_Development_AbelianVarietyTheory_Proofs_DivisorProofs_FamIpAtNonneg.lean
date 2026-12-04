-- Prove2me | Definitions.hex_39.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FamIpAtNonneg
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FamIpAtNonneg
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T04:40:47.925095+00:00
-- url     : https://prove2.me/theorems/3946bd73-27e2-5e53-bdda-1e9879049b9c
-- title:
--   Fam Ip At Nonneg
-- statement:
--   Definitions and structural lemmas for Fam Ip At Nonneg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FamIpAtNonneg.lean

import Mathlib
import Definitions.hex_e9.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClassFam
import Definitions.hex_da.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsClassSumPairingFormsLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.ColumnNormCompare
open GlobalTheory.IndefiniteRowSideFullHecke.BadPrimesPeriodBound (recFields recPrimes recWts recSeam recGlob Twist)
open scoped ComplexOrder
namespace GlobalTheory.ColumnFamilyMetric
open GlobalTheory.PeriodClassSum GlobalTheory.TestLat.Compare
end GlobalTheory.ColumnFamilyMetric


