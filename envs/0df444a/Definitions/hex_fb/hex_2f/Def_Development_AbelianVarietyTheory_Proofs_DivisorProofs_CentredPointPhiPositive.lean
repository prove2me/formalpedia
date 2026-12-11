-- Prove2me | Definitions.hex_fb.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentredPointPhiPositive
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentredPointPhiPositive
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-11T05:29:37.727846+00:00
-- url     : https://prove2.me/theorems/fb2f8e69-ecd4-5c63-8fbb-3bf49a77e096
-- title:
--   Centred Point Phi Positive
-- statement:
--   Definitions and structural lemmas for Centred Point Phi Positive, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentredPointPhiPositive.lean

import Mathlib
import Definitions.hex_8b.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PhiAt
import Definitions.hex_a6.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharZeroStalkCompactFlagSpaceOverComponentStatement
import Definitions.hex_d4.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompleteDVRReadingCentredValuationStatement
import Definitions.hex_cb.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraitGenericPointMemCompactFlagSpaceOpenPartStatement
import Definitions.hex_23.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFramedPointOfCompactFlagSpaceOpenPartStatement
import Definitions.hex_d6.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemModelInteriorOfMemAbelianLocusPullbackStatement
import Definitions.hex_64.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExtensionDvrFlagLiftStatement
import Definitions.hex_a8.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopePhiGroupExtensionDvrStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj Formalism.BasicNotions
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.HermTools GlobalTheory.Adelic GlobalTheory.CompHS GlobalTheory.CovTop GlobalTheory.BigTop
open GlobalTheory.FlagMod (FlagCover)
open GlobalTheory.FlagTan (dimFlag)
open GlobalTheory.HSApp
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.DegVal
end GlobalTheory.DegVal
namespace GlobalTheory.DegVal
end GlobalTheory.DegVal


