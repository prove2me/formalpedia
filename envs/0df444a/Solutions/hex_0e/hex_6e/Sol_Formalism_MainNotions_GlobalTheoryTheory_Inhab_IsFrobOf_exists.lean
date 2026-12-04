-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.Inhab.IsFrobOf_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:50:18.281375+00:00
-- url     : https://prove2.me/submissions/ccfe7711-8026-4e0f-863b-a70a4f91a399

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
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_23.hex_f7.Thm_Formalism_MainNotions_GlobalTheoryTheory_ConductorLiftingHypotheses_fld
import Theorems.hex_97.hex_a8.Thm_Formalism_MainNotions_GlobalTheoryTheory_ConductorLiftingHypotheses_galE_sigmaOf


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
open scoped Pointwise
namespace Formalism.MainNotions.GlobalTheoryTheory.Inhab
theorem _root_.solution (D : D7) (p : ℕ) [Fact p.Prime] : ∃ φ, IsFrobOf D p φ := by
  have := Formalism.MainNotions.GlobalTheoryTheory.ConductorLiftingHypotheses.factQ D
  have := Formalism.MainNotions.GlobalTheoryTheory.ConductorLiftingHypotheses.factD D
  refine ⟨(Formalism.MainNotions.GlobalTheoryTheory.ConductorLiftingHypotheses.Teq D.R.toFrame).symm ((Formalism.MainNotions.GlobalTheoryTheory.ConductorLiftingHypotheses.Md D).frob p), fun P _ _ => ?_⟩
  refine ((Formalism.MainNotions.GlobalTheoryTheory.ConductorLiftingHypotheses.fld D p P _).2).mpr ?_
  rw [Formalism.MainNotions.GlobalTheoryTheory.ConductorLiftingHypotheses.galE_sigmaOf, Equiv.apply_symm_apply, sub_self]
  exact zero_mem _
end Formalism.MainNotions.GlobalTheoryTheory.Inhab
