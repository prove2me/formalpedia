-- Prove2me | Definitions.hex_e4.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechPicardPullbackZpowEqMumfordFormulaStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechPicardPullbackZpowEqMumfordFormulaStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T02:31:52.752482+00:00
-- url     : https://prove2.me/theorems/e4e13d16-faf9-5357-bd2d-51d50ac48daa
-- title:
--   Cech Picard Pullback Zpow Eq Mumford Formula Statement
-- statement:
--   Definitions and structural lemmas for Cech Picard Pullback Zpow Eq Mumford Formula Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CechPicardPullbackZpowEqMumfordFormulaStatement.lean

import Mathlib
import Definitions.hex_08.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechPicardPullbackZpowEqMumfordFormula
import Definitions.hex_f2.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiMapFst
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_93.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulPullOfRigOfSym
import Definitions.hex_b4.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineOfQuasiAffine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AmpleGen
attribute [local instance] Over.cartesianMonoidalCategory


