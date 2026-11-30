-- Prove2me | solution 1 for Formalism.IndefR.Fock.DeltaPf.hw_low
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:37:55.295153+00:00
-- url     : https://prove2.me/submissions/3f46c1c0-a6f1-4e08-9014-f4d72e4c64bc

import Definitions.hex_57.hex_06.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_SquareNormIntegralNonneg
import Definitions.hex_f7.hex_f9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HookBound
import Definitions.hex_2d.hex_4c.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_DeltaPf
import Theorems.hex_5d.hex_3d.Thm_PI_HookLower_one_le_cNu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.DeltaPf
open Formalism.REAL
namespace Formalism.IndefR.Fock.DeltaPf
theorem _root_.solution (N : ℕ) (ν : Fin N → ℕ) (h : Antitone ν) :
    (∏ l, ((ν l).factorial : ℝ)) ≤ (Formalism.GradedWeylDivisibility.fockQ (Formalism.GradedWeylDivisibility.hw ℚ le_rfl ν) (Formalism.GradedWeylDivisibility.hw ℚ le_rfl ν) : ℝ) := by
  have h1 := PI.HookLower.one_le_cNu ν h
  unfold PI.cNu at h1
  have hpos : (0 : ℝ) < ∏ l, ((ν l).factorial : ℝ) :=
    Finset.prod_pos fun l _ => by exact_mod_cast Nat.factorial_pos _
  rwa [one_le_div hpos] at h1
end Formalism.IndefR.Fock.DeltaPf
