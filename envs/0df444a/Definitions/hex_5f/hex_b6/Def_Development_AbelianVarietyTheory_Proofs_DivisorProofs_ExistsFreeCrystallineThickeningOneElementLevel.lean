-- Prove2me | Definitions.hex_5f.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFreeCrystallineThickeningOneElementLevel
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFreeCrystallineThickeningOneElementLevel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T07:53:17.177303+00:00
-- url     : https://prove2.me/theorems/5fb6bf3e-a5cb-5e93-b187-0d10de842d5b
-- title:
--   Exists Free Crystalline Thickening One Element Level
-- statement:
--   Definitions and structural lemmas for Exists Free Crystalline Thickening One Element Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFreeCrystallineThickeningOneElementLevel.lean

import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_a7.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftAndAugmentationMap
import Definitions.hex_e1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPdPoly
import Definitions.hex_fd.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDPMorphismOfIsStd
import Definitions.hex_15.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FilProperties
import Definitions.hex_7c.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FilIsSubDPIdeal
import Definitions.hex_41.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientSubDPIdeal
import Definitions.hex_98.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsStdStatement
import Definitions.hex_ef.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltrationIdealLeMapOfIsDPMorphismStatement
import Definitions.hex_bd.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareLemmaTruncatedDivPowerPolyOneVariableStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
  GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CxCoh GlobalTheory.PDA GlobalTheory.PDForm GlobalTheory.SmoothLift
namespace GlobalTheory.PDForm.FreeThick
end GlobalTheory.PDForm.FreeThick
namespace GlobalTheory.PDForm
end GlobalTheory.PDForm


