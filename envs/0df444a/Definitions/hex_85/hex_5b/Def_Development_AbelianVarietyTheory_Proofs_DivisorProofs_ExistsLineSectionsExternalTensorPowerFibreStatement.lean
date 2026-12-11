-- Prove2me | Definitions.hex_85.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineSectionsExternalTensorPowerFibreStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineSectionsExternalTensorPowerFibreStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T21:38:42.597977+00:00
-- url     : https://prove2.me/theorems/855ba0c9-0b74-5704-aa2f-5664256a7ef4
-- title:
--   Exists Line Sections External Tensor Power Fibre Statement
-- statement:
--   Definitions and structural lemmas for Exists Line Sections External Tensor Power Fibre Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLineSectionsExternalTensorPowerFibreStatement.lean

import Mathlib
import Definitions.hex_9f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineSectionsExternalTensorPowerFibre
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


