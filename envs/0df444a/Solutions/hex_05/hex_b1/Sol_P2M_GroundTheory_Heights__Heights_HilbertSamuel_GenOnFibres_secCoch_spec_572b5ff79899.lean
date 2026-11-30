-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_secCoch_spec_572b5ff79899
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:34:10.478511+00:00
-- url     : https://prove2.me/submissions/4bcc6a3d-94aa-493c-8628-de5776add1b7

import Mathlib
import Definitions.hex_02.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPerturb
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
import Theorems.hex_bc.hex_10.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_exists_fracData_of_mem_chartLat_064c9483ce1b
import Theorems.hex_64.hex_61.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_cellChart_mem_d182b281da33
import Theorems.hex_56.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_cmon_mem_2a2df3a9625f

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenOnFibres
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] {y : (Σ k, ι k) → Ω} {S : Type} [CommRing S]
variable [LinearOrder K] [∀ k, LinearOrder (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.GenOnFibres
theorem _root_.solution {s : Ω} {a : K → ℤ} (hs : s ∈ chartLat y a 1) (J : KH.Cell K ι 0)
    (hc : ∀ k, y ⟨k, cellChart J k⟩ ≠ 0) :
    IsRep y S (KH.cellMon S J.1) (secCoch y S s a J) (cellChart J) s a := by
  have hex : ∃ x, IsRep y S (KH.cellMon S J.1) x (cellChart J) s a := by
    obtain ⟨e, F, hF⟩ := exists_fracData_of_mem_chartLat y hs (cellChart J) hc
    exact ⟨_, e, F, hF, cmon_mem S (cellChart_mem J) e, rfl⟩
  unfold secCoch
  rw [dif_pos hex]
  exact hex.choose_spec
end GroundTheory.Heights₂.Heights.HilbertSamuel.GenOnFibres
