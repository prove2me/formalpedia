-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot33.family_finite_order_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:23:50.161126+00:00
-- url     : https://prove2.me/submissions/195e36e8-aa9d-440c-a537-e56aebda362e

import Definitions.hex_ca.hex_a9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LemmaOneSevenOfFiniteOrder
import Definitions.hex_35.hex_d3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CMFieldLemmas
import Definitions.hex_e3.hex_8e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_PairwiseIndependenceComplementHolds
import Definitions.hex_0d.hex_c4.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_FinOrdAd
import Definitions.hex_6b.hex_ae.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_DivisionRationalLattice
import Theorems.hex_99.hex_8b.Thm_Formalism_MainNotions_UnusedSlot33_division_rational_lattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot33
namespace Formalism.MainNotions.UnusedSlot33
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) : ∀ x : ℝ, Fm.x1 < x → ∀ i : Fm.Ix x, division_rows_rational_lattice (Fm.D x i) :=
  fun x _ i => division_rational_lattice (Fm.D x i)
end Formalism.MainNotions.UnusedSlot33
