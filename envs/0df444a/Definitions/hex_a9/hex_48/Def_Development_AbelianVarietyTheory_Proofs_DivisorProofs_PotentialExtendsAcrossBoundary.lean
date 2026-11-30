-- Prove2me | Definitions.hex_a9.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialExtendsAcrossBoundary
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialExtendsAcrossBoundary
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T19:50:23.075558+00:00
-- url     : https://prove2.me/theorems/a948fd8d-4a25-5bce-872f-8cae004892f1
-- title:
--   Potential Extends Across Boundary
-- statement:
--   Definitions and structural lemmas for Potential Extends Across Boundary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PotentialExtendsAcrossBoundary.lean

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_51.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MongeAmpereMeasureFiniteStatement
import Definitions.hex_e1.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialSmoothOnOpenStatement
import Definitions.hex_7c.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MongeAmpereLocalIntegralStatement
import Definitions.hex_d4.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MongeAmpereDensityBoundStatement
import Definitions.hex_eb.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogSingularIntegrableDiscStatement
import Definitions.hex_ef.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductIntegralFiniteStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.PoincareVolume
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory
open scoped ContDiff
end GlobalTheory.PoincareVolume


