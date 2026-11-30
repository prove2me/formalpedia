-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ForSecondHalf_NmSmallIntoFSProof_form_mul_mem_chartLat_99000b476f58
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:03:40.239694+00:00
-- url     : https://prove2.me/submissions/d3812ae1-5136-4687-9824-48bee46d28a6

import Mathlib
import Definitions.hex_29.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_StNmSmallIntoFS
import Definitions.hex_ff.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PConductor
import Definitions.hex_5a.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSecEq
import Definitions.hex_4e.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMetricMaxComparison
import Definitions.hex_a0.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_PNmSmallIntoFS
import Theorems.hex_ce.hex_79.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Conductor_form_mul_invMon_mem_2067a71062ed
import Theorems.hex_d9.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Conductor_prod_zpow_eq_invMon_352c19b8d90e


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ForSecondHalf
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry GroundTheory.Heights₂.Heights.HilbertSamuel MvPolynomial
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionBounded
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.ForSecondHalf.NmSmallIntoFSProof
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.ForSecondHalf.NmSmallIntoFSProof
theorem _root_.solution (y : (Σ k, ι k) → Ω) {n d : ℕ} {s : Ω} (hs : s ∈ chartLat y (fun _ => 1) n)
    {g : MRing ι} (hg : IsMultiHomog g (fun _ => d)) : aeval y g * s ∈ chartLat y (fun _ => 1) (n + d) := by
  intro c hc
  have h1 : s * ∏ k, y ⟨k, c k⟩ ^ (-((n : ℤ) * 1)) ∈ chartRingZ y c := hs c hc
  have h2 := Conductor.form_mul_invMon_mem y c hg
  rw [← Conductor.prod_zpow_eq_invMon] at h2
  have hk : ∀ k, y ⟨k, c k⟩ ^ (-(((n + d : ℕ) : ℤ) * 1)) =
      y ⟨k, c k⟩ ^ (-((n : ℤ) * 1)) * y ⟨k, c k⟩ ^ (-((d : ℕ) : ℤ)) := fun k => by
    rw [← zpow_add₀ (hc k)]
    congr 1
    push_cast
    ring
  show aeval y g * s * ∏ k, y ⟨k, c k⟩ ^ (-(((n + d : ℕ) : ℤ) * 1)) ∈ chartRingZ y c
  rw [Finset.prod_congr rfl fun k _ => hk k, Finset.prod_mul_distrib]
  have e : aeval y g * s * ((∏ k, y ⟨k, c k⟩ ^ (-((n : ℤ) * 1))) * ∏ k, y ⟨k, c k⟩ ^ (-((d : ℕ) : ℤ))) =
      (s * ∏ k, y ⟨k, c k⟩ ^ (-((n : ℤ) * 1))) * (aeval y g * ∏ k, y ⟨k, c k⟩ ^ (-((d : ℕ) : ℤ))) := by ring
  rw [e]
  exact mul_mem h1 h2
end GroundTheory.Heights₂.Heights.ForSecondHalf.NmSmallIntoFSProof
