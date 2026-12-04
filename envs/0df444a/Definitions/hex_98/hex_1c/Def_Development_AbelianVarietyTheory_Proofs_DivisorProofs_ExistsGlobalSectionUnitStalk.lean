-- Prove2me | Definitions.hex_98.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlobalSectionUnitStalk
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlobalSectionUnitStalk
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T08:32:54.919479+00:00
-- url     : https://prove2.me/theorems/981c5434-7ae3-5f82-8aa1-961a52369a61
-- title:
--   Exists Global Section Unit Stalk
-- statement:
--   Definitions and structural lemmas for Exists Global Section Unit Stalk, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGlobalSectionUnitStalk.lean

import Mathlib
import Definitions.hex_9f.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SpecialFibreUnits
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.IndefiniteRowSideFullHecke.SpecialFibreUnits GlobalTheory.Cartier
namespace GlobalTheory.DivGlue
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (resG exists_chart)
end GlobalTheory.DivGlue


