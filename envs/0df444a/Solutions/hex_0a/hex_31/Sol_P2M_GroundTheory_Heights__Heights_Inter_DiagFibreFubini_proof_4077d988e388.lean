-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_DiagFibreFubini_proof_4077d988e388
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:41:56.381302+00:00
-- url     : https://prove2.me/submissions/6edbd105-e5cd-4370-a29e-31280a2ab48a

import Mathlib
import Definitions.hex_b1.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StWWFibrePoly
import Definitions.hex_0a.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDiagFibreMoment
import Definitions.hex_e2.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDiagFibreFubini
import Theorems.hex_4e.hex_80.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalFibreFubini_cons_pot_word_d9e07d15615a
import Theorems.hex_f9.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalFibreFubini_linProd_word_dc4a7eb57633
import Theorems.hex_86.hex_3d.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalFibreFubini_cons_pot_top_b9210ebfb8cb
import Theorems.hex_69.hex_11.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalFibreFubini_linProd_top_04e132d6f66c
import Theorems.hex_39.hex_52.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalFibreFubini_moment_top_b37c6937f664

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MeasureTheory MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section
open DiagonalFibreFubini
namespace GroundTheory.Heights₂.Heights.Inter
namespace DiagFibreFubini
theorem _root_.solution (h : WWFibrePoly.Statement) : DiagFibreFubini.Statement := by
  intro D S X A X₀ X₁ A₀ hX hA hAb p0 p1 pA k hk hkD
  obtain ⟨Λ, hΛ⟩ := h D S X A X₀ X₁ A₀ hX hA hAb p0 p1 pA k hk hkD
  refine ⟨Λ, fun i hi => ?_, ?_⟩
  · rw [diagInt, cons_pot_word D k i hi, (hΛ _).1, linProd_word k i hi]
    rfl
  · rw [cons_pot_top D k hk, (hΛ _).2, linProd_top k hk, moment_top k hk, map_neg]
    ring
end DiagFibreFubini
end GroundTheory.Heights₂.Heights.Inter
