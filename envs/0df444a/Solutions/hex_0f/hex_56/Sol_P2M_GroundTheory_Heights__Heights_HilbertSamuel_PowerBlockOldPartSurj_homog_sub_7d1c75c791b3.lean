-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockOldPartSurj_homog_sub_7d1c75c791b3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:31:25.541134+00:00
-- url     : https://prove2.me/submissions/2ab90953-810c-4714-b369-9e90de3e5c7f

import Mathlib
import Definitions.hex_0e.hex_dd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlockOldPartSurj
import Definitions.hex_51.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPowerBlockOldPartSurj
import Theorems.hex_54.hex_db.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockOldPartSurj_homog_add_959de85e86cf
import Theorems.hex_88.hex_27.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockOldPartSurj_homog_neg_558f12ff4668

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
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockOldPartSurj
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockOldPartSurj
theorem _root_.solution {f g : MRing ι} {a : K → ℕ} (hf : IsMultiHomog f a) (hg : IsMultiHomog g a) :
    IsMultiHomog (f - g) a := by
  rw [sub_eq_add_neg]
  exact homog_add hf (homog_neg hg)
end GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockOldPartSurj
