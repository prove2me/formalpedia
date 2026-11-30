-- Prove2me | solution 1 for PositivityTheory.HtPt.Rc.aug_fg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T06:38:47.538077+00:00
-- url     : https://prove2.me/submissions/3970f573-f4dc-449a-a2ab-6c42142143cf

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_0f.hex_b9.Def_ReciprocityTheory_DualLattices_PowMemCarrier
import Definitions.hex_fd.hex_42.Def_ReciprocityTheory_DualLattices_UpSmith
import Definitions.hex_2c.hex_20.Def_ReciprocityTheory_DualLattices_MemOfSumSingleEqZero
import Definitions.hex_bb.hex_08.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HasLenOfEquiv
import Theorems.hex_1f.hex_38.Thm_PositivityTheory_HtPt_Rc_fg_of_iff
import Theorems.hex_f5.hex_64.Thm_PositivityTheory_HtPt_Rc_fg_inf_comap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rc
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open ReciprocityTheory.PGsh.L2.SecondCohomologyLattice
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C] {v : Valuation C NNReal}
namespace PositivityTheory.HtPt.Rc
theorem _root_.solution (hv : v.Integers R) {N : Type} [AddCommGroup N]
    (A : Submodule R (N → C)) (hA : A.FG) : (augIdeal A).FG := by
  classical
  let φ : (N → C) →ₗ[R] (Unit → C) := LinearMap.pi (fun _ : Unit => LinearMap.proj (0 : N))
  refine fg_of_iff (fg_inf_comap hv A hA φ ⊥ Submodule.fg_bot) (fun f => ?_)
  unfold augIdeal
  rw [Submodule.mem_inf, Submodule.mem_inf, Submodule.mem_comap, Submodule.mem_bot,
    LinearMap.mem_ker]
  exact and_congr_right fun _ => ⟨fun h => funext fun _ => h, fun h => congrFun h ()⟩
end PositivityTheory.HtPt.Rc
