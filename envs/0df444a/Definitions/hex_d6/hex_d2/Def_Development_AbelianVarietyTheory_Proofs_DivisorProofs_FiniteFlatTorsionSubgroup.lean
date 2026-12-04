-- Prove2me | Definitions.hex_d6.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFlatTorsionSubgroup
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFlatTorsionSubgroup
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T02:46:28.314495+00:00
-- url     : https://prove2.me/theorems/d6d22ba6-52c9-52b9-88ae-3aebe2b6443a
-- title:
--   Finite Flat Torsion Subgroup
-- statement:
--   Definitions and structural lemmas for Finite Flat Torsion Subgroup, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteFlatTorsionSubgroup.lean

import Mathlib
import Definitions.hex_b8.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerSeriesPowPFrobenius
import Definitions.hex_f2.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsEtLevOver
import Definitions.hex_77.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RangeSubsetOfGeom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.EtLev


