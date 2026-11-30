-- Prove2me | solution 1 for GlobalTheory.PadicUnitGen.dvd_iff_toZMod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:25:51.233573+00:00
-- url     : https://prove2.me/submissions/620ab2c2-583b-4a39-be27-c59dd1f51473

import Mathlib
import Definitions.hex_a6.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRootMulPowApprox

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
open GlobalTheory GlobalTheory.PadicUnitGen
namespace GlobalTheory.PadicUnitGen
theorem _root_.solution {l : ℕ} [Fact l.Prime] (x : ℤ_[l]) :
    (l : ℤ_[l]) ∣ x ↔ PadicInt.toZMod x = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]
end GlobalTheory.PadicUnitGen
