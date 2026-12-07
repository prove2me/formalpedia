-- Prove2me | Definitions.hex_58.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetDerivativesTangentLiftNeZero
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetDerivativesTangentLiftNeZero
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T10:55:37.788851+00:00
-- url     : https://prove2.me/theorems/58dd2bc7-7cba-53b7-8ca7-c45ff62745dc
-- title:
--   Det Derivatives Tangent Lift Ne Zero
-- statement:
--   Definitions and structural lemmas for Det Derivatives Tangent Lift Ne Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetDerivativesTangentLiftNeZero.lean

import Mathlib
import Definitions.hex_20.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsKSIffKsRel
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_51.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvRFrMapOfIsReduced
import Definitions.hex_f3.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeSpectrumDualNumberEq
import Definitions.hex_77.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivativeAlongKodairaSpencerDeformationLiftStatement
import Definitions.hex_de.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetDerivativesDivJacobianIndependentStatement
import Definitions.hex_c9.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualNumberDeformationLiftModificationStatement
import Definitions.hex_45.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTangentVectorsFunctionsInvertibleDerivsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS GlobalTheory.TangentOrigin
open GlobalTheory.FlagMod GlobalTheory.TopForm
open GlobalTheory.FlagTan (dimFlag psiSet TIx HIx VIx IsTanFrame IsDef IsVert KSIso kap)
open GlobalTheory.AllWt (exOf)
open scoped Classical
noncomputable section
end


