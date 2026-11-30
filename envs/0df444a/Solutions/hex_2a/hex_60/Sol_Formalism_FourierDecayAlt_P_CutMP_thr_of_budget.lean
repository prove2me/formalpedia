-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.thr_of_budget
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T06:39:56.262781+00:00
-- url     : https://prove2.me/submissions/b486b549-43ec-4d1d-9cfe-9c10168f2d7c

import Definitions.hex_5b.hex_18.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutMP2
import Definitions.hex_9a.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InvariantOperatorUnderJacquet
import Definitions.hex_86.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellHermitian
import Definitions.hex_9f.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliDetAdInvariant
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_f2.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutBesselEigen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt MeasureTheory
open Formalism.REAL Formalism.QuantumDeterminants
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
namespace Formalism.FourierDecayAlt.P.CutMP
theorem _root_.solution (k r : ℕ) (N A₀ : ℝ) (hk : 2 ≤ k) (hN : 0 ≤ N)
    (hA : 100 * ((r : ℝ) + 1) ^ 4 * (N * (2 * (r : ℝ) + k + 1) ^ 2 + (2 * (r : ℝ) + k + 1) ^ 3) ≤ A₀) :
    JF.TransportedAlt k r A₀ (2 * r + k + 1) := by
  unfold JF.TransportedAlt
  have hR : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hK : (2 : ℝ) ≤ k := by exact_mod_cast hk
  set n : ℝ := 2 * (r : ℝ) + k + 1 with hn
  have hcast : ((2 * r + k + 1 : ℕ) : ℝ) = n := by rw [hn]; push_cast; ring
  rw [hcast, lt_div_iff₀ (by positivity)]
  have hn1 : (1 : ℝ) ≤ n := by rw [hn]; linarith
  have hR1 : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith
  have h4 : (r : ℝ) + 1 ≤ ((r : ℝ) + 1) ^ 4 := by
    have : (1 : ℝ) ≤ ((r : ℝ) + 1) ^ 3 := one_le_pow₀ hR1
    calc (r : ℝ) + 1 = ((r : ℝ) + 1) * 1 := by ring
      _ ≤ ((r : ℝ) + 1) * ((r : ℝ) + 1) ^ 3 := by gcongr
      _ = ((r : ℝ) + 1) ^ 4 := by ring
  have h3 : n ^ 2 ≤ n ^ 3 := by
    calc n ^ 2 = n ^ 2 * 1 := by ring
      _ ≤ n ^ 2 * n := by gcongr
      _ = n ^ 3 := by ring
  have hNn : 0 ≤ N * n ^ 2 := by positivity
  have hstep : 100 * ((r : ℝ) + 1) * n ^ 2 ≤ A₀ := by
    calc 100 * ((r : ℝ) + 1) * n ^ 2 ≤ 100 * ((r : ℝ) + 1) ^ 4 * (N * n ^ 2 + n ^ 3) := by
          have : ((r : ℝ) + 1) * n ^ 2 ≤ ((r : ℝ) + 1) ^ 4 * (N * n ^ 2 + n ^ 3) := by
            calc ((r : ℝ) + 1) * n ^ 2 ≤ ((r : ℝ) + 1) ^ 4 * n ^ 2 := by gcongr
              _ ≤ ((r : ℝ) + 1) ^ 4 * (N * n ^ 2 + n ^ 3) := by gcongr; linarith
          linarith
      _ ≤ A₀ := hA
  have hrn : (r : ℝ) * n ≤ ((r : ℝ) + 1) * n ^ 2 := by
    have : (r : ℝ) ≤ (r : ℝ) + 1 := by linarith
    calc (r : ℝ) * n ≤ ((r : ℝ) + 1) * n := by gcongr
      _ = ((r : ℝ) + 1) * n * 1 := by ring
      _ ≤ ((r : ℝ) + 1) * n * n := by gcongr
      _ = ((r : ℝ) + 1) * n ^ 2 := by ring
  have hpos : 0 < ((r : ℝ) + 1) * n ^ 2 := by positivity
  nlinarith
end Formalism.FourierDecayAlt.P.CutMP
