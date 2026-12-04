-- Prove2me | solution 2 for GlobalTheory.Hk3.HoweG.GramA.mulVec_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:17:37.920892+00:00
-- url     : https://prove2.me/submissions/14e7418f-99f1-4bcf-bad6-0f030f3f0015

import Mathlib
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualOne
import Definitions.hex_83.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeModelVacuumTranslateClassesIndependent
import Definitions.hex_68.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnramifiedLocalDualPairSwapHermitianAdjoint
import Definitions.hex_e1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HermitianFormIntegralPreimageLattice
import Theorems.hex_34.hex_30.Thm_GlobalTheory_Hk3_HoweG_GramA_dot_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.HoweG GlobalTheory.Hk3.HoweG.GramA
variable {L : Type} [Field L]
namespace GlobalTheory.Hk3.HoweG.GramA
theorem _root_.solution (O : Subring L) {n m : ℕ} {A : Matrix (Fin n) (Fin m) L} {b : Fin m → L}
    (hA : ∀ i j, A i j ∈ O) (hb : ∀ i, b i ∈ O) : ∀ i, (A *ᵥ b) i ∈ O :=
  fun i => dot_mem O (hA i) hb
end GlobalTheory.Hk3.HoweG.GramA
