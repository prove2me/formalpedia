-- Prove2me | solution 1 for GlobalTheory.PD.CupAdj.deltaL_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:49:49.512225+00:00
-- url     : https://prove2.me/submissions/8118ceea-23d1-4568-bc16-6d269c872527

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_ae.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechDifferentialAdjointCupProductPairing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
set_option autoImplicit false
open GlobalTheory GlobalTheory.PD GlobalTheory.PD.CupAdj
namespace GlobalTheory.PD.CupAdj
theorem _root_.solution {k : Type} [Field k] {ι : Type} [LinearOrder ι] {E : Type} [AddCommGroup E] [Module k E]
    (a : Finset ι → E) (t : Finset ι) :
    deltaL k ι E a t = ∑ i ∈ t, GlobalTheory.cubeSign t i • a (t.erase i) := rfl
end GlobalTheory.PD.CupAdj
