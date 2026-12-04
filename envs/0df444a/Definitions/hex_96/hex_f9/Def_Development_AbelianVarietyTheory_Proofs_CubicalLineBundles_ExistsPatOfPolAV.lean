-- Prove2me | Definitions.hex_96.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPatOfPolAV
-- name    : Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPatOfPolAV
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T11:04:39.294358+00:00
-- url     : https://prove2.me/theorems/96f92dcb-2fe4-5213-af59-bb49eba61b2e
-- title:
--   Exists Pat Of Pol AV
-- statement:
--   Definitions and structural lemmas for Exists Pat Of Pol AV, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsPatOfPolAV.lean

import Mathlib
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_LamLetters
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_4e.hex_43.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsNormalisedPolarisation
import Definitions.hex_07.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LbIsoCubeLBMulRightOf
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_bd.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfLocalOnBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.LamCM
open scoped CategoryTheory.Obj ComplexOrder
open GlobalTheory GlobalTheory.CM GlobalTheory.LamF
noncomputable section
namespace GlobalTheory.LamF
end GlobalTheory.LamF


