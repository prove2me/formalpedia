-- Prove2me | Definitions.hex_e9.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsComplexArcOfAnalyticModelOnFlowOrbit
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsComplexArcOfAnalyticModelOnFlowOrbit
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-08T07:02:39.416212+00:00
-- url     : https://prove2.me/theorems/e959d296-aab3-5cff-b8c3-ccccf03ed816
-- title:
--   Exists Complex Arc Of Analytic Model On Flow Orbit
-- statement:
--   Definitions and structural lemmas for Exists Complex Arc Of Analytic Model On Flow Orbit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsComplexArcOfAnalyticModelOnFlowOrbit.lean

import Mathlib
import Definitions.hex_b1.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrbitThickSt
import Definitions.hex_23.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsComplexArcDatumCmFibre
import Definitions.hex_1e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArithmeticCMKnownTheoremsProof
import Definitions.hex_ba.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TateIsoExistsLiftOfTwoData
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory GlobalTheory.ArcQ GlobalTheory.ArcCM GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.CuspFrom
open scoped LaurentSeries
open MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
namespace GlobalTheory.CuspFrom
section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D D' : Datum H} {k : Type} [Field k]
  {Q : Type} [Group Q] {act : 𝓞 E → Q → Q} {e : ℕ → Q → Q → kˣ → Prop}
end
end GlobalTheory.CuspFrom


