-- Prove2me | Definitions.hex_5a.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnitaryRealisationReadingOfIdempotentActsViaLeve
-- name    : Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnitaryRealisationReadingOfIdempotentActsViaLeve
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T21:52:43.122734+00:00
-- url     : https://prove2.me/theorems/5ab50d0f-b76e-5c61-99df-4ccfac9023f1
-- title:
--   Unitary Realisation Reading Of Idempotent Acts Via Leve
-- statement:
--   Definitions and structural lemmas for Unitary Realisation Reading Of Idempotent Acts Via Leve, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/UnitaryRealisationReadingOfIdempotentActsViaLeve.lean

import Mathlib
import Definitions.hex_aa.hex_46.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodIdempotentFixesOfOnlySeriesOfLabelActs
import Definitions.hex_8c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TPeriodInt
import Definitions.hex_6e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JointCondOfDefinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.NRows.Model
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.RowCopy
section Read
variable {D : D7} {cf : Formalism.L2.Host.CharFrame D} {nch : NChoice D} {tp : Formalism.L2.Host.TupTied D cf nch}
  (X : GlobalTheory.NJoin.RealAt D cf nch tp)
end Read
def PartNe (D : D7) : Prop := 0 < D.R.m ∧ ∃ σ : D.what₂.FT, ∀ j : Fin D.R.m, ∃ f ∈ D.what₂.isot (j.1 + 1) σ, f ≠ 0
end GlobalTheory.NRows.Model
end


