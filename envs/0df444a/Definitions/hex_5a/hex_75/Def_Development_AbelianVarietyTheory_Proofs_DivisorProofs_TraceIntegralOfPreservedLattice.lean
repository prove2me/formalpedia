-- Prove2me | Definitions.hex_5a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceIntegralOfPreservedLattice
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceIntegralOfPreservedLattice
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T09:36:42.199627+00:00
-- url     : https://prove2.me/theorems/5a750251-0241-48b8-88f4-dc3b51884b7d
-- title:
--   Trace Integral Of Preserved Lattice
-- statement:
--   Definitions and structural lemmas for Trace Integral Of Preserved Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceIntegralOfPreservedLattice.lean

import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.AdLat GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up
open scoped ENNReal
noncomputable section
namespace GlobalTheory.LatTrace
open Polynomial
end GlobalTheory.LatTrace
end


