-- Prove2me | Definitions.hex_68.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivativeAlongKodairaSpencerDeformationLift
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivativeAlongKodairaSpencerDeformationLift
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T01:12:51.01801+00:00
-- url     : https://prove2.me/theorems/68eb1c67-1e06-5274-85f0-5b1764727ffd
-- title:
--   Derivative Along Kodaira Spencer Deformation Lift
-- statement:
--   Definitions and structural lemmas for Derivative Along Kodaira Spencer Deformation Lift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivativeAlongKodairaSpencerDeformationLift.lean

import Mathlib
import Definitions.hex_20.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsKSIffKsRel
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_51.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvRFrMapOfIsReduced
import Definitions.hex_f3.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeSpectrumDualNumberEq
import Definitions.hex_dd.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeSpectrumTrivSqZeroExtEq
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
open GlobalTheory.Frames
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace GlobalTheory.CompHS
end GlobalTheory.CompHS


