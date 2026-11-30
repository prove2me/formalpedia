-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBK.GermD.memLp_abar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T10:07:39.740358+00:00
-- url     : https://prove2.me/submissions/bd7d0c56-9009-4367-b93e-d47f4913d9a9

import Definitions.hex_55.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MemLpBzOfSup
import Definitions.hex_bf.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TendstoIntegralInnerGermMoving
import Definitions.hex_ea.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TendstoRatioPow
import Theorems.hex_18.hex_bf.Thm_Formalism_FourierDecayAlt_P_PBK_GermD_memLp_bz
import Theorems.hex_31.hex_b7.Thm_Formalism_FourierDecayAlt_P_PBK_memLp_abar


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
    MemLp (abar s ε (bt h)) 2 volume ∧ ∫ D, abar s ε (bt h) D ^ 2 ≤ s * SS := by
  obtain ⟨hb, hbS⟩ := hG.memLp_bz hh
  obtain ⟨h1, h2⟩ := Formalism.FourierDecayAlt.P.PBK.memLp_abar hG.hs hG.hε (hG.meas h hh) hb
  exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_left hbS (Nat.cast_nonneg s))⟩
end GermD
end Formalism.FourierDecayAlt.P.PBK
