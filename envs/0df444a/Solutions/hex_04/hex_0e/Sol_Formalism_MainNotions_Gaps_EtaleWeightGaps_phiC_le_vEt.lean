-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.phiC_le_vEt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T14:30:20.282782+00:00
-- url     : https://prove2.me/submissions/9624c720-20cd-4250-8b5a-1811e1c6ec3d

import Definitions.hex_e3.hex_d3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LenAtEqZeroOfSubsingleton
import Definitions.hex_a8.hex_ac.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_VEtNonnegOfTied

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j} {G : GlobalFamilyData X ka wL wF} {la : HeightOneSpectrum (𝓞 B.KO)}
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (Q : LocalPointData G la) (ζ : PtsG G la)
    (hfin : j < D.R.m → X.vAt la (Q.y ζ) (X.inc _ G.et) ≠ ⊤)
    (hEt : j < D.R.m → 0 < G.iet ∧
      ∀ y : X.Pt la, ((2 * G.iet * X.phiC la y : ℝ) : EReal) ≤ X.vAt la y (X.inc _ G.et)) :
    X.phiC la (Q.y ζ) ≤ vEt Q ζ := by
  unfold vEt
  split_ifs with hj
  · obtain ⟨hi, h⟩ := hEt hj
    have hi' : (0 : ℝ) < 2 * (G.iet : ℝ) := by positivity
    rw [le_div_iff₀ hi']
    have h1 := h (Q.y ζ)
    rw [← EReal.coe_toReal (hfin hj) (X.vAt_ne_bot la (Q.y ζ) _), EReal.coe_le_coe_iff] at h1
    linarith
  · unfold PJ.phiC
    rw [if_neg hj]
end Formalism.MainNotions.Gaps.EtaleWeightGaps
