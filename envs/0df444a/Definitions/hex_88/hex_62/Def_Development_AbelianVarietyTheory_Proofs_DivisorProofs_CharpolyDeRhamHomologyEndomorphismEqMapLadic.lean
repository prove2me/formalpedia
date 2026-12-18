-- Prove2me | Definitions.hex_88.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyDeRhamHomologyEndomorphismEqMapLadic
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyDeRhamHomologyEndomorphismEqMapLadic
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T05:00:19.108512+00:00
-- url     : https://prove2.me/theorems/8862bf25-46ac-589d-81c3-a0bf99000dd5
-- title:
--   Charpoly De Rham Homology Endomorphism Eq Map Ladic
-- statement:
--   Definitions and structural lemmas for Charpoly De Rham Homology Endomorphism Eq Map Ladic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharpolyDeRhamHomologyEndomorphismEqMapLadic.lean

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_87.hex_6b.Def_Development_AbelianVarietyTheory_BlockTheory_AbelianSchemeLaw_SemiAbelianSchemes
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_e1.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeFieldSmoothOfRelativeDimensionExist
import Definitions.hex_55.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LPowerTorsionEndomorphismEvaluation
import Definitions.hex_09.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyDeRhamHomologyAbelianVarietyCharPStatement
import Definitions.hex_e1.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyDeRhamHomologyAbelianVarietyCharZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Cris GlobalTheory.DeRham
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.DeRham
end GlobalTheory.DeRham


