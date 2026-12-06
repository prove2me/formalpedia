-- Prove2me | Definitions.hex_f8.hex_16.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_PhiGalCris
-- name    : Development_WeilBound_CoreStatements_CrystallinePeriodRings_PhiGalCris
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T00:38:31.304792+00:00
-- url     : https://prove2.me/theorems/f8165402-881c-527b-9033-1f4bdf825710
-- title:
--   Phi Gal Cris
-- statement:
--   Definitions and structural lemmas for Phi Gal Cris, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/PhiGalCris.lean

import Mathlib
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.LocInh
open GroundTheory.PAdicHodge Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
namespace GaloisCommutant
section Abstract
variable {A B E : Type} [CommRing A] [CommRing B] [CommRing E] {a t : A} {f : A →+* B}
end Abstract
variable {l : ℕ} [Fact l.Prime]
end GaloisCommutant
open GaloisCommutant
variable {l : ℕ} [Fact l.Prime]
end PositivityTheory.LocInh


