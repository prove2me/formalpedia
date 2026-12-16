-- Prove2me | Definitions.hex_b7.hex_e6.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_CarrierDimFanCellExists
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_CarrierDimFanCellExists
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:47:47.057401+00:00
-- url     : https://prove2.me/theorems/b7e6d24a-1545-51b9-831a-982ca0333183
-- title:
--   Carrier Dim Fan Cell Exists
-- statement:
--   Definitions and structural lemmas for Carrier Dim Fan Cell Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/CarrierDimFanCellExists.lean

import Mathlib
import Definitions.hex_04.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolFanExistsMarkedFormInCell
import Definitions.hex_d6.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MarkValEqZeroOrOne
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_da.hex_91.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_PsdBalancedFormMemCellConeStatement
import Definitions.hex_ae.hex_f6.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_PsdBalancedFormVanishesLowRankStatement
import Theorems.hex_7a.hex_d3.Thm_GlobalTheory_TUniq_MapBy_lab

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolFan.Mark GlobalTheory.CompanionTheory.Ar.Fan
open _root_.GlobalTheory.PolFan.Mark.Exist
namespace GlobalTheory.CompanionTheory.Ar.Fan.MarkedRayInCone
section Face
variable {O : Type} [CommRing O] [IsDedekindDomain O] [CharZero O] [Module.Finite ℤ O] {bar : O → O} {q : ℕ}
  {ψ lab : InvFun O} {X : Type} [AddCommGroup X] [Module O X] [Module.Finite O X] [Module.Projective O X]
end Face
end GlobalTheory.CompanionTheory.Ar.Fan.MarkedRayInCone


