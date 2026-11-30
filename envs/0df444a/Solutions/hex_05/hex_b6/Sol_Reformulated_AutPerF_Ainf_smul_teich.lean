-- Prove2me | solution 1 for Reformulated.AutPerF.Ainf.smul_teich
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:28:56.54413+00:00
-- url     : https://prove2.me/submissions/8c1912e4-ca8e-4db8-a18c-7d516cd67cb8

import Mathlib
import Definitions.hex_09.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_ExistsFactorialMulEqPow
import Definitions.hex_77.hex_1c.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRhamMap
import Definitions.hex_23.hex_20.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Action

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ideal
open Reformulated Reformulated.AutPerF
universe u
variable {p : ℕ} [Fact p.Prime]
variable {R : Type u} [CommRing R] {G : Type*} [Group G] [MulSemiringAction G R]
variable [Fact ¬IsUnit (p : R)]
variable [IsAdicComplete (span {(p : R)}) R]
omit [IsAdicComplete (span {(p : R)}) R]
namespace Reformulated.AutPerF
namespace Ainf
theorem _root_.solution (g : G) (x : Tilt p R) : g • Ainf.teich p x = Ainf.teich p (g • x) :=
  Ainf.map_teich _ x
end Ainf
end Reformulated.AutPerF
