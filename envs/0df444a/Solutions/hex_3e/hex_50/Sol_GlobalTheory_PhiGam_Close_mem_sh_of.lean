-- Prove2me | solution 1 for GlobalTheory.PhiGam.Close.mem_sh_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:30:46.670405+00:00
-- url     : https://prove2.me/submissions/5e4cee34-c385-47ae-8fb3-fc74af7c9faa

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_00.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CloseVectorNeZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PhiGam
open scoped LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.PhiGam GlobalTheory.PhiGam.Close
variable {k : Type} [Field k]
variable {V : Type} [AddCommGroup V] [Module k⸨X⸩ V] [Module k⟦X⟧ V] [Module k V]
  [IsScalarTower k⟦X⟧ k⸨X⸩ V]
omit [Module k V]
namespace GlobalTheory.PhiGam.Close
theorem _root_.solution (a : ℕ) (N : Submodule k⟦X⟧ V) {x : V} (hx : x ∈ N) : vv k ^ a • x ∈ sh a N :=
  ⟨x, hx, by simp⟩
end GlobalTheory.PhiGam.Close
