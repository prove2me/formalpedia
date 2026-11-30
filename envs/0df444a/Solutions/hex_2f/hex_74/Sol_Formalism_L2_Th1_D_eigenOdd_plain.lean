-- Prove2me | solution 1 for Formalism.L2.Th1.D.eigenOdd_plain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:45:12.147949+00:00
-- url     : https://prove2.me/submissions/bcb248f2-bf46-4ae0-ac34-6ae41aa098c3

import Definitions.hex_ff.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KurComplete
import Definitions.hex_81.hex_5c.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_GramExists
import Definitions.hex_6f.hex_16.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_NormLeInvOfLtOne
import Definitions.hex_55.hex_e4.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_GramMatrixExists
import Theorems.hex_ac.hex_1f.Thm_Formalism_L2_Th1_D_eigenOdd_conj
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D
open Formalism.InvariantFactorPaths.G7 (lgF at1 UnrOK)
namespace Formalism.L2.Th1.D
theorem _root_.solution (K : Type) [Field K] (l d : ℕ) [NeZero d] (σ : K →+* K) (hl : 2 ≤ l)
    (ι : Type) [Fintype ι] (om oms : ι → K) (b : K) (c : ι → ι → K)
    (hc : ∀ r r', σ (σ (c r' r)) = c r' r)
    (hact : ∀ r, b * oms r = ∑ r', σ (c r' r) * oms r') (s : ZMod d) (hs : s.val % 2 = 1) :
    MvPowerSeries.subst (fun x : Bool × ι => if x.1 = true then
        PowerSeries.subst (∑ r, MvPowerSeries.C (c x.2 r) * at1 (true, r) (lgF K l)) (expF K l)
        else (MvPowerSeries.X x : MvPowerSeries (Bool × ι) K)) (zXY l σ om oms s) =
      MvPowerSeries.C (σ^[s.val] b) * zXY l σ om oms s := by
  have h := eigenOdd_conj K l d σ hl ι om oms b (fun r' r => σ (c r' r))
    (fun r r' => by rw [hc]) hact s hs
  simpa only [hc] using h
end Formalism.L2.Th1.D
