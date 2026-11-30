-- Prove2me | solution 1 for GlobalTheory.CuspCoef.torusElt_eq_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:12:30.452231+00:00
-- url     : https://prove2.me/submissions/fe55f055-5afb-4ad3-8b41-a300f0104781

import Mathlib
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CartanAntitone
import Definitions.hex_11.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubsingletonJacquetOfPerm
import Definitions.hex_ee.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralExponentBoundOver
import Definitions.hex_d7.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryAdmissibleMatrixCoefficient
import Definitions.hex_a4.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSupercuspidalOfIsCuspidal
import Theorems.hex_7d.hex_e9.Thm_GlobalTheory_GLDoubling_val_torusElt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.CuspCoef
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CuspCoef
theorem _root_.solution {N : ℕ} (ϖ : kˣ) (ν : Fin N → ℤ) (c : ℤ) :
    GlobalTheory.GLDoubling.torusElt k (Fin N) ϖ ν = GlobalTheory.GLDoubling.torusElt k (Fin N) ϖ (fun _ => c) *
      GlobalTheory.GLDoubling.torusElt k (Fin N) ϖ (fun i => ν i - c) := by
  refine Units.ext ?_
  rw [Units.val_mul, GlobalTheory.GLDoubling.val_torusElt, GlobalTheory.GLDoubling.val_torusElt,
    GlobalTheory.GLDoubling.val_torusElt, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  rw [← zpow_add₀ (Units.ne_zero ϖ)]
  congr 1
  ring
end GlobalTheory.CuspCoef
