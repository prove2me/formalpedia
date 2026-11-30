-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBK.GermD.memLp_bz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T09:13:11.534932+00:00
-- url     : https://prove2.me/submissions/bc8753fb-3100-4f38-ad46-766ede5e149c

import Definitions.hex_55.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MemLpBzOfSup
import Definitions.hex_bf.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TendstoIntegralInnerGermMoving
import Definitions.hex_ea.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TendstoRatioPow
import Theorems.hex_e9.hex_ef.Thm_Formalism_FourierDecayAlt_P_PBK_memLp_bz_of_sup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBK
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace
noncomputable section
open Classical
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type} {s : ℕ} {β ε : ℂ} {Y : Finset ι} {ut : ι → ℂ → ℂ → H} {bt : ι → ℂ → H} {SS : ℝ}
namespace Formalism.FourierDecayAlt.P.PBK
namespace GermD
theorem _root_.solution (hG : GermD s β ε Y ut bt SS) {h : ι} (hh : h ∈ Y) :
    MemLp (bz s (bt h)) 2 volume ∧ ∫ z, ‖bz s (bt h) z‖ ^ 2 ≤ SS := memLp_bz_of_sup hG.hs hG.hβ hG.hε (ut h) (bt h) SS (hG.memU h hh) (hG.sup h hh)
    (hG.meas h hh) (hG.loc h hh) (hG.germ h hh)
end GermD
end Formalism.FourierDecayAlt.P.PBK
