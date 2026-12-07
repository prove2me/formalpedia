-- Prove2me | Definitions.hex_25.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsContrBilinear
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsContrBilinear
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-07T22:17:42.048116+00:00
-- url     : https://prove2.me/theorems/25848477-ee3d-525c-9287-6773fef11b88
-- title:
--   Exists Contr Bilinear
-- statement:
--   Definitions and structural lemmas for Exists Contr Bilinear, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsContrBilinear.lean

import Mathlib
import Definitions.hex_f1.hex_18.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ContrFactor
import Definitions.hex_fc.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastColumnDatumTensorMemSchwartzBruhat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix ValuativeRel GlobalTheory.SplitWeil
noncomputable section
namespace GlobalTheory.LocFlat.ContrBil
open GlobalTheory.LocFlat.LastColumn
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [MeasurableSpace k] [BorelSpace k]
variable {n n' n'' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype n''] [DecidableEq n'']
end GlobalTheory.LocFlat.ContrBil


