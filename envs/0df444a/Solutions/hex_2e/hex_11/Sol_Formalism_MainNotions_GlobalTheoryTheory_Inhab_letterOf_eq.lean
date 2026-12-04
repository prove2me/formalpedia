-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.Inhab.letterOf_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:53:38.665581+00:00
-- url     : https://prove2.me/submissions/84a7ce2f-f310-470d-957c-77607e652142

import Mathlib
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_aa.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FormalGroupJets
import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_8a.hex_2d.Def_Formalism_SharpRestriction_GlobalSchurBounds_LocalCountingBounds
import Definitions.hex_13.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_ZetaZeroFreeRegion
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_bc.hex_68.Def_Formalism_SharpRestriction_GlobalSchurBounds_KernelEntryData
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Definitions.hex_ba.hex_52.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardIntegralLatticeExists
import Theorems.hex_3b.hex_35.Thm_Formalism_MainNotions_GlobalTheoryTheory_Inhab_prPsi_mem
import Theorems.hex_df.hex_ab.Thm_Formalism_MainNotions_GlobalTheoryTheory_Inhab_prPsi_of_mem
import Theorems.hex_ec.hex_54.Thm_Formalism_MainNotions_GlobalTheoryTheory_Inhab_prPsi_of_not_mem
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.MainNotions.GlobalTheoryTheory.Inhab
open Formalism.BasicNotions NumberField
open Formalism.FrobeniusOrbits
namespace Formalism.MainNotions.GlobalTheoryTheory.Inhab
theorem _root_.solution (D : D7) (φ : D.R.GG) {d : ℕ} (τ0 : D.what₂.Tau) (s : ZMod d) :
    ((D.eTau (Formalism.MainNotions.TaylorLogMetric.letterOf D φ τ0 s) : D.R.Psi) : D.R.GG) =
      (D.eTau τ0 : D.R.GG) * prPsi D.R.toFrame φ ^ s.val := by
  have key : prPsi D.R.toFrame (Formalism.MainNotions.TaylorLogMetric.posG D φ τ0 s) = (D.eTau τ0 : D.R.GG) * prPsi D.R.toFrame φ ^ s.val := by
    unfold Formalism.MainNotions.TaylorLogMetric.posG
    rw [map_mul, map_pow, prPsi_of_mem _ _ (D.eTau τ0).2]
  rw [← key]
  unfold Formalism.MainNotions.TaylorLogMetric.letterOf
  by_cases h : Formalism.MainNotions.TaylorLogMetric.posG D φ τ0 s ∈ D.R.Psi
  · rw [dif_pos h, Equiv.apply_symm_apply, prPsi_of_mem _ _ h]
  · have h' : D.R.cc * Formalism.MainNotions.TaylorLogMetric.posG D φ τ0 s ∈ D.R.Psi := by
      rw [← prPsi_of_not_mem _ _ h]; exact prPsi_mem _ _
    rw [dif_neg h, dif_pos h', Equiv.apply_symm_apply, prPsi_of_not_mem _ _ h]
end Formalism.MainNotions.GlobalTheoryTheory.Inhab
