-- Prove2me | Definitions.hex_50.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaKernelGridRationalLeftInvariant
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaKernelGridRationalLeftInvariant
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T14:49:20.539779+00:00
-- url     : https://prove2.me/theorems/50ac2fc3-5d9e-50cd-82da-c7a42576aa4a
-- title:
--   Theta Kernel Grid Rational Left Invariant
-- statement:
--   Definitions and structural lemmas for Theta Kernel Grid Rational Left Invariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaKernelGridRationalLeftInvariant.lean

import Mathlib
import Definitions.hex_35.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ToPairMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries
namespace GlobalTheory.RowReal
variable {D : D7}
variable {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}
end GlobalTheory.RowReal


