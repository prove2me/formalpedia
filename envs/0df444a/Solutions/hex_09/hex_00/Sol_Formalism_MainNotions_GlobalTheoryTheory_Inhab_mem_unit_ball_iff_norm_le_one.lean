-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.Inhab.mem_unit_ball_iff_norm_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:50:24.97148+00:00
-- url     : https://prove2.me/submissions/5eea6529-cd43-4407-8563-b3140d01235e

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
variable (p : ℕ) [Fact p.Prime]
namespace Formalism.MainNotions.GlobalTheoryTheory.Inhab
theorem _root_.solution (x : ℂ_[p]) : x ∈ Formalism.MainNotions.KernelEntryData.valuationRingCp p ↔ ‖x‖ ≤ 1 := by
  constructor
  · intro hx
    let B : Subring ℂ_[p] :=
      { carrier := {x | ‖x‖ ≤ 1}
        mul_mem' := fun {a b} ha hb => by
          show ‖a * b‖ ≤ 1
          rw [norm_mul]; exact mul_le_one₀ ha (norm_nonneg _) hb
        one_mem' := by show ‖(1 : ℂ_[p])‖ ≤ 1; rw [norm_one]
        add_mem' := fun {a b} ha hb => (PadicComplex.isNonarchimedean p a b).trans (max_le ha hb)
        zero_mem' := by show ‖(0 : ℂ_[p])‖ ≤ 1; rw [norm_zero]; exact zero_le_one
        neg_mem' := fun {a} ha => by show ‖-a‖ ≤ 1; rw [norm_neg]; exact ha }
    exact (Subring.closure_le (t := B)).2 (fun y hy => hy) hx
  · intro hx; exact Subring.subset_closure hx
end Formalism.MainNotions.GlobalTheoryTheory.Inhab
