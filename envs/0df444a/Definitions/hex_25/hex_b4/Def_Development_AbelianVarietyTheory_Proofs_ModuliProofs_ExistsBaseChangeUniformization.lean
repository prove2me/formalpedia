-- Prove2me | Definitions.hex_25.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsBaseChangeUniformization
-- name    : Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsBaseChangeUniformization
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T21:27:12.14836+00:00
-- url     : https://prove2.me/theorems/25b430ec-7390-526b-add6-76202852b7d6
-- title:
--   Exists Base Change Uniformization
-- statement:
--   Definitions and structural lemmas for Exists Base Change Uniformization, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsBaseChangeUniformization.lean

import Mathlib
import Definitions.hex_f5.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationBaseChange
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_93.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistedPrincipalPolarisationSectionsBaseChange
import Definitions.hex_72.hex_72.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SameUnifRefl
import Definitions.hex_32.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_FlatIsoUnitGenerator
import Definitions.hex_14.hex_ad.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_FlatTorsionIsomorphism
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.TorsionFormCompare
open scoped CategoryTheory.Obj
noncomputable section
namespace GlobalTheory.TorsionFormCompare
end GlobalTheory.TorsionFormCompare


