-- Prove2me | solution 1 for GlobalTheory.TwFinGL1.twisted_finiteness_gl1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:36:43.700367+00:00
-- url     : https://prove2.me/submissions/e83ef612-88e4-4bae-8d48-2cfdce37fd79

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_b9.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwFin
import Definitions.hex_a4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NvEqOneOfIsCompact
import Definitions.hex_da.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedFinitenessGl1Unramified
import Theorems.hex_d9.hex_38.Thm_GlobalTheory_LKLoc_GLOneUnit_exists_decomp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.TwFinGL1
namespace GlobalTheory.TwFinGL1
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (r : ℕ), 0 < r → ∀ δ N : GL (Fin 1) (Qr p r),
    GlobalTheory.TwFin.TwFin (GlobalTheory.LKLoc.sig p (Q0 p) 1 r) (GlobalTheory.LKLoc.Kint p (Q0 p) 1 r) δ N := by
  intro p _ r hr δ N E
  refine ⟨{1}, fun t _ _ => ?_⟩
  obtain ⟨u, hu, k, hk, htk⟩ :=
    GlobalTheory.LKLoc.GLOneUnit.exists_decomp p (Q0 p) r inferInstance hr δ t
  exact ⟨u, hu, 1, Finset.mem_singleton_self _, k, hk, by rw [htk, mul_one]⟩
end GlobalTheory.TwFinGL1
