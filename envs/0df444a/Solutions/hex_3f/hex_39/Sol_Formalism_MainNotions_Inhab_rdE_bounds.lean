-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.rdE_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:07:57.538327+00:00
-- url     : https://prove2.me/submissions/968ae5af-9d00-4c87-ab1b-f9345090830d

import Definitions.hex_8a.hex_95.Def_Formalism_SharpRestriction_InertJacobiLevels_TwoPrimeFieldMemLevelOfCoprime
import Definitions.hex_4a.hex_7e.Def_Formalism_SharpRestriction_InertJacobiLevels_TwoPrimeFieldSatisfiesConditions
import Theorems.hex_3f.hex_6f.Thm_Formalism_BasicNotions_factRd
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition NumberField IsDedekindDomain
open scoped Pointwise
namespace Formalism.MainNotions.Inhab
theorem _root_.solution {R : Ranks} (H : Host R) :
    1 ≤ H.rdE ∧ H.rdE ≤ (H.QS : ℝ) / 2 * Real.sqrt ((H.q : ℝ) * H.d) := by
  obtain ⟨hge, hle, -⟩ := factRd R H
  refine ⟨le_trans ?_ hge, hle⟩
  have hd : (1 : ℝ) ≤ Real.sqrt (H.d : ℝ) := by
    rw [Real.one_le_sqrt]; exact_mod_cast H.hyp.2.1.one_lt.le
  have he : (0 : ℝ) ≤ R.e := Nat.cast_nonneg _
  have h2 : (2 : ℝ) ^ (-(R.e : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((R.e : ℝ) + 1 - (2 : ℝ) ^ (-(R.e : ℝ))) :=
    Real.one_le_rpow (by norm_num) (by linarith)
  nlinarith
end Formalism.MainNotions.Inhab
