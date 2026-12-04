-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.Inhab.standard_integral_lattice_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:21:42.453827+00:00
-- url     : https://prove2.me/submissions/c461399b-4e31-4585-8e2a-5859cfd5b2ce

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
import Theorems.hex_ff.hex_df.Thm_Formalism_MainNotions_GlobalTheoryTheory_Inhab_mem_stdL
import Theorems.hex_cb.hex_25.Thm_Formalism_MainNotions_GlobalTheoryTheory_Inhab_stdL_isSD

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
variable (D : D7)
namespace Formalism.MainNotions.GlobalTheoryTheory.Inhab
theorem _root_.solution (N : ℕ) : (letI := D.host.cmStar; ∃ L0 : SDLat D.host.E N,
    ∀ x : Fin N → D.host.E, x ∈ L0.1 ↔ ∀ k, IsIntegral ℤ (x k)) := by
  refine ⟨⟨_, stdL_isSD D N⟩, fun x => ?_⟩
  rw [mem_stdL]
  exact forall_congr' fun k => (IsIntegralClosure.isIntegral_iff (A := 𝓞 D.host.E)).symm
end Formalism.MainNotions.GlobalTheoryTheory.Inhab
