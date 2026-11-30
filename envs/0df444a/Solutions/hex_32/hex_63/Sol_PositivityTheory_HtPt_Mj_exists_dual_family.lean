-- Prove2me | solution 1 for PositivityTheory.HtPt.Mj.exists_dual_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:17:42.060419+00:00
-- url     : https://prove2.me/submissions/64279ee6-653b-4772-aa09-43a5371248a1

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_00.hex_09.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwhopfInd
import Definitions.hex_a3.hex_60.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MjBase

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.BT TensorProduct
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Mj
variable {R : Type} [CommRing R]
namespace PositivityTheory.HtPt.Mj
theorem _root_.solution (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N] [Module.Projective R N] :
    ∃ (n : ℕ) (l : Fin n → N →ₗ[R] R) (b : Fin n → N), ∀ a, ∑ i, l i a • b i = a := by
  classical
  obtain ⟨n, p, g, -, -, hpg⟩ := Module.Finite.exists_comp_eq_id_of_projective R N
  refine ⟨n, fun i => (LinearMap.proj i).comp g, fun i => p fun j => if i = j then 1 else 0, fun a => ?_⟩
  have hx : p (g a) = a := LinearMap.congr_fun hpg a
  rw [LinearMap.pi_apply_eq_sum_univ p (g a)] at hx
  exact hx
end PositivityTheory.HtPt.Mj
