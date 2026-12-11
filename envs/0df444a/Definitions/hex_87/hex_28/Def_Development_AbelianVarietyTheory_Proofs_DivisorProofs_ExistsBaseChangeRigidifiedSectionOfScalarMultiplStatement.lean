-- Prove2me | Definitions.hex_87.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBaseChangeRigidifiedSectionOfScalarMultiplStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBaseChangeRigidifiedSectionOfScalarMultiplStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T21:25:25.980658+00:00
-- url     : https://prove2.me/theorems/8728b8dd-58ae-5d95-8451-6e98b0ab73b3
-- title:
--   Exists Base Change Rigidified Section Of Scalar Multipl Statement
-- statement:
--   Definitions and structural lemmas for Exists Base Change Rigidified Section Of Scalar Multipl Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBaseChangeRigidifiedSectionOfScalarMultiplStatement.lean

import Mathlib
import Definitions.hex_b6.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBaseChangeRigidifiedSectionOfScalarMultipl
import Definitions.hex_ab.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalisedModelUniformisationBaseChange
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_27.hex_3e.Thm_GlobalTheory_FlagMod_le_preimage_comp
import Theorems.hex_db.hex_bd.Thm_GlobalTheory_Toroidal_IsMonomial_tau
import Theorems.hex_31.hex_97.Thm_GlobalTheory_UnifDifferential_le_preimage_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke.FibreFramesOnModels
open GlobalTheory.KeyUnitModels
open GlobalTheory.LocM (KeyAt)
open GlobalTheory.FlagMod (GChart ev tau tau_le le_preimage_comp)
open scoped LaurentSeries


