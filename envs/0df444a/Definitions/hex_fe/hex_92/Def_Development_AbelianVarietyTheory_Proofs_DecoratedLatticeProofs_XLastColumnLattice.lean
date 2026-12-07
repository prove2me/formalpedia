-- Prove2me | Definitions.hex_fe.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_XLastColumnLattice
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_XLastColumnLattice
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-07T21:18:24.451595+00:00
-- url     : https://prove2.me/theorems/fe923f65-2ebe-53eb-9bc0-717a007b95da
-- title:
--   XLast Column Lattice
-- statement:
--   Definitions and structural lemmas for XLast Column Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/XLastColumnLattice.lean

import Mathlib
import Definitions.hex_3e.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ValueDoubleExact
import Definitions.hex_08.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselToJacobiFlatMapVacuumAtGoodPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.FinPl
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.FinPl.SplitLast
variable {D : D7}
end GlobalTheory.FinPl.SplitLast
end


