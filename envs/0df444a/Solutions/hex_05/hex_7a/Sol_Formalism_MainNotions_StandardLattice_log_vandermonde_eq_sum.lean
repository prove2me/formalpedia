-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.log_vandermonde_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:56:05.824197+00:00
-- url     : https://prove2.me/submissions/36711465-57fd-40c1-b641-663ce2bc6bab

import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_e4.hex_03.Def_Formalism_GL3MeanSquares_GenusMassVolumeResults
import Definitions.hex_31.hex_8f.Def_Formalism_GL3MeanSquares_GlobalBoundRefinementResults
import Definitions.hex_87.hex_76.Def_Formalism_HermitianLattices_FinalMass
import Definitions.hex_62.hex_ea.Def_Formalism_GL3MeanSquares_FinalB
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
namespace Formalism.MainNotions.StandardLattice
theorem _root_.solution {N : ℕ} (x : Fin N → ℝ) (h : StrictAnti x) : Real.log (vand x) = Formalism.LogVandermondeBounds.StandardLattice.vandLog x := by
  unfold vand Formalism.LogVandermondeBounds.StandardLattice.vandLog
  rw [Real.log_prod]
  · refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Real.log_prod]
    intro b hb
    rw [Finset.mem_filter] at hb
    exact (sub_pos.mpr (h hb.2)).ne'
  · intro a _
    apply Finset.prod_ne_zero_iff.mpr
    intro b hb
    rw [Finset.mem_filter] at hb
    exact (sub_pos.mpr (h hb.2)).ne'
end Formalism.MainNotions.StandardLattice
