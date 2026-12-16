-- Prove2me | Definitions.hex_7e.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MarkedOrbitFormPrimitive
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MarkedOrbitFormPrimitive
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:08:11.587157+00:00
-- url     : https://prove2.me/theorems/7e7e8aa2-2545-5b0e-aefc-94e5aef435dc
-- title:
--   Marked Orbit Form Primitive
-- statement:
--   Definitions and structural lemmas for Marked Orbit Form Primitive, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MarkedOrbitFormPrimitive.lean

import Mathlib
import Definitions.hex_3e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfIsOrbFormConst
import Definitions.hex_ad.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSemilinearPullbackOfMarkedOrbitIndicatorStatement
import Definitions.hex_21.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntBilinFormDescendAlongSurjectiveStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
namespace GlobalTheory.PolFan
namespace OrbMark
end OrbMark
end GlobalTheory.PolFan


