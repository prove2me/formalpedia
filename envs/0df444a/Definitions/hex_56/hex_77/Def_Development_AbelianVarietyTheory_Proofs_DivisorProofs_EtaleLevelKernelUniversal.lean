-- Prove2me | Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLevelKernelUniversal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLevelKernelUniversal
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T23:27:04.47239+00:00
-- url     : https://prove2.me/theorems/567752c1-b3e8-47a5-a770-48cb73d29541
-- title:
--   Etale Level Kernel Universal
-- statement:
--   Definitions and structural lemmas for Etale Level Kernel Universal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleLevelKernelUniversal.lean

import Mathlib
import Definitions.hex_2c.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalMatrixCoprimeDecomposition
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


