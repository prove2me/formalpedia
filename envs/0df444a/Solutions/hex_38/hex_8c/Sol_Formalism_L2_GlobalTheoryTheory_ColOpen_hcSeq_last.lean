-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.ColOpen.hcSeq_last
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-09T00:00:59.681139+00:00
-- url     : https://prove2.me/submissions/763a9c22-5d64-4b08-88fb-74c6bfab7aee

import Definitions.hex_b6.hex_77.Def_Formalism_LocalToGlobal_GlobalTheory_CloudNonneg
import Mathlib
import Definitions.hex_0e.hex_4b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_HilbertSchmidtHalfBound
import Definitions.hex_71.hex_a0.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_WeightShiftProduct
import Definitions.hex_fc.hex_95.Def_Formalism_LogVandermondeBounds_LogVandermondeProofs_LogRatioLowerBoundOfLogVandermondeGap
import Definitions.hex_94.hex_e4.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_IndicatorValueMemUnitInterval
import Definitions.hex_a3.hex_9e.Def_Formalism_LogVandermondeBounds_LogVandermondeProofs_UpperPlaceHolds
import Definitions.hex_6e.hex_c2.Def_Formalism_LogVandermondeBounds_LogVandermondeProofs_VandNSuccRight
import Definitions.hex_f5.hex_2b.Def_Formalism_LocalToGlobal_GlobalTheory_VandNHcSeqEq
import Theorems.hex_0f.hex_b8.Thm_Formalism_L2_GlobalTheoryTheory_ColOpen_k_ge
import Theorems.hex_f0.hex_05.Thm_Formalism_BasicNotions_Ranks_k_ge
import Theorems.hex_8a.hex_ac.Thm_Formalism_L2_Col_bTop_eq_hc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ColOpen
open Formalism.BasicNotions Formalism.L2.Col Formalism.LogVandermondeBounds.StandardLattice Formalism.HermitianLattices.FormalDegreeBoundsAlt Formalism.HermitianLatticesTheory Finset
variable {X : Fields} {Pr : Primes X} {R : Ranks}
variable {W : Wts X Pr.Word R} {Δ S : ℝ} {c : X.Tau → ℝ} {code : Pr.Word → ℕ → ℕ}
namespace Formalism.L2.GlobalTheoryTheory.ColOpen
theorem _root_.solution (W : Wts X Pr.Word R) (u : Pr.Word) (τ : X.Tau) :
    hcSeq W u τ (R.k - 1) = -(W.bTop u τ : ℝ) - ((R.k : ℝ) - 1) / 2 := by
  have h := bTop_eq_hc W u τ
  have hk := k_ge R
  unfold hcSeq
  rw [dif_pos (by omega)]
  exact h
end Formalism.L2.GlobalTheoryTheory.ColOpen
