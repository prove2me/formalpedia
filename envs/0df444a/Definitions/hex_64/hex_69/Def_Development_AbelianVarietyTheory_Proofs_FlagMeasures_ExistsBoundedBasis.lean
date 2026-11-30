-- Prove2me | Definitions.hex_64.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsBoundedBasis
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsBoundedBasis
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T12:42:21.272261+00:00
-- url     : https://prove2.me/theorems/6469e2a8-6ae1-5226-b52a-5e315fc5fd05
-- title:
--   Exists Bounded Basis
-- statement:
--   Definitions and structural lemmas for Exists Bounded Basis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsBoundedBasis.lean

import Mathlib
import Definitions.hex_fa.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceMinima
import Definitions.hex_02.hex_3c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_MassTelescope
import Definitions.hex_7d.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianMassUpperBound
import Definitions.hex_4f.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsPositiveAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Submodule
open ReciprocityTheory.ChartRestriction.G.FD (herm cc fdeg rdE)
open Formalism.MainNotions.StandardLattice (stdForm stdLat)
open Formalism.HermitianLatticesTheory (gmap isom genus)
namespace GlobalTheory.SmallRankMass
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
end GlobalTheory.SmallRankMass


