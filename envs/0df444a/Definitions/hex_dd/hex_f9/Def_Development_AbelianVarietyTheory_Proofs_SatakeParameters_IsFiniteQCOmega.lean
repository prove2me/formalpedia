-- Prove2me | Definitions.hex_dd.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsFiniteQCOmega
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsFiniteQCOmega
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T01:20:26.563193+00:00
-- url     : https://prove2.me/theorems/ddf99cc9-30fc-512d-a425-56c19e59089d
-- title:
--   Is Finite QCOmega
-- statement:
--   Definitions and structural lemmas for Is Finite QCOmega, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsFiniteQCOmega.lean

import Mathlib
import Definitions.hex_8e.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_InstFintypeHodgeBidegree
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallySubsingletonCohTwistZOfIsProjOver
import Definitions.hex_7d.hex_93.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SurjectiveOfLocallySurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Module ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.HodgeCoh
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.HodgeFin
open GlobalTheory.CechDR GlobalTheory.QCoh
variable {k : Type} [Field k] {X : Scheme.{0}} (s : X ⟶ Sp k)
end GlobalTheory.HodgeFin


