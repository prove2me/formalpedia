-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_resChi_eq_of_basis_7417eafde078
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:16:18.872028+00:00
-- url     : https://prove2.me/submissions/e30e6e23-308d-404a-9cee-e7cc7de646e1

import Mathlib
import Definitions.hex_fb.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageChi
import Definitions.hex_64.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageTop
import Definitions.hex_e5.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResChiIndex
import Definitions.hex_56.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageChi
import Theorems.hex_26.hex_48.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_det_resGram_eq_dd3fb38ae3c6
import Theorems.hex_24.hex_20.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_IsSecBasis_card_eq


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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockImageChi
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.BlockImageChi
theorem _root_.solution {κ : Type} [Fintype κ] (d : HSMDatum D Ω κ) {n s : ℕ}
    {b : Fin s → MvPolynomial (Ix κ) ℚ} (hb : IsSecBasis d.x n b) :
    resChi d n = -(1 / 2) * Real.log (resGram d n b).det := by
  have h : ∃ p : (Σ r : ℕ, Fin r → MvPolynomial (Ix κ) ℚ), IsSecBasis d.x n p.2 := ⟨⟨s, b⟩, hb⟩
  unfold resChi
  rw [dif_pos h]
  have hp := h.choose_spec
  generalize h.choose = p at hp ⊢
  obtain ⟨s', b'⟩ := p
  have hp' : IsSecBasis d.x n b' := hp
  have hs : s' = s := hp'.card_eq.trans hb.card_eq.symm
  subst hs
  rw [det_resGram_eq d hb hp']
end GroundTheory.Heights₂.Heights.HilbertSamuel.BlockImageChi
