-- Prove2me | Definitions.hex_61.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InSuppMulLeft
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InSuppMulLeft
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T23:50:37.924349+00:00
-- url     : https://prove2.me/theorems/61293237-3ea8-5738-ad2b-4f91ef18685c
-- title:
--   In Supp Mul Left
-- statement:
--   Definitions and structural lemmas for In Supp Mul Left, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/InSuppMulLeft.lean

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_f1.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricDatumEigenvectorTwoBlockParahoric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound GlobalTheory.ParHecke
noncomputable section
namespace GlobalTheory.DatumEigenLeft
open GlobalTheory.DatumEigen
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {A D D' : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D']
end GlobalTheory.DatumEigenLeft
namespace GlobalTheory.DatumEigenLeft
open GlobalTheory.DatumEigen
end GlobalTheory.DatumEigenLeft


