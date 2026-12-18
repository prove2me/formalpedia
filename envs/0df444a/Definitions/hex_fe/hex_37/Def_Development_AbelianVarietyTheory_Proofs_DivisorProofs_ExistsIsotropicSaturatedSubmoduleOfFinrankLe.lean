-- Prove2me | Definitions.hex_fe.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsotropicSaturatedSubmoduleOfFinrankLe
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsotropicSaturatedSubmoduleOfFinrankLe
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-17T23:56:28.334106+00:00
-- url     : https://prove2.me/theorems/fe37ccda-a256-592b-9f0e-4dd2a304ecdf
-- title:
--   Exists Isotropic Saturated Submodule Of Finrank Le
-- statement:
--   Definitions and structural lemmas for Exists Isotropic Saturated Submodule Of Finrank Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsotropicSaturatedSubmoduleOfFinrankLe.lean

import Mathlib
import Definitions.hex_59.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmHostUnitAddConjEqOne
import Definitions.hex_ed.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLowerDatumOfIsotropicSaturated
import Definitions.hex_ba.hex_18.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsCoprimeScaledIsometrySameSignature
import Definitions.hex_ce.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HermitianLatticeSignatureSplitOfIndefinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LowDat GlobalTheory.LowFilt
namespace GlobalTheory.LowFilt.IsoSat
open ReciprocityTheory.ChartRestriction.G
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
end GlobalTheory.LowFilt.IsoSat
namespace GlobalTheory.LowFilt
end GlobalTheory.LowFilt


