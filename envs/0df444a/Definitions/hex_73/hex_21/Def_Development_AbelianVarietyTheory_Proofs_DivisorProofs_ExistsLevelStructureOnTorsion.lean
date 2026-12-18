-- Prove2me | Definitions.hex_73.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelStructureOnTorsion
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelStructureOnTorsion
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T03:31:43.356785+00:00
-- url     : https://prove2.me/theorems/73210235-8631-5d7a-a47c-2222e1ff1ed3
-- title:
--   Exists Level Structure On Torsion
-- statement:
--   Definitions and structural lemmas for Exists Level Structure On Torsion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLevelStructureOnTorsion.lean

import Mathlib
import Definitions.hex_4f.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RemainderTermSummable
import Mathlib
import Definitions.hex_f2.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsEtLevOver
import Definitions.hex_03.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardTorsionBySetPowOfDivisibleNumberFieldStatement
import Definitions.hex_87.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowEqOfIsAlgClosedStatement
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
open scoped TensorProduct


