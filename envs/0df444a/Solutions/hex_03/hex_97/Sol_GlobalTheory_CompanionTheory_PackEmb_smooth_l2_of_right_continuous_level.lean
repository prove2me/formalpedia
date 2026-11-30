-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PackEmb.smooth_l2_of_right_continuous_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T16:40:52.028997+00:00
-- url     : https://prove2.me/submissions/6215b43b-187f-4d2f-b7ba-7fa60d2c0ed5

import Mathlib
import Definitions.hex_1f.hex_5a.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HaarExists
import Definitions.hex_36.hex_9d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_InfChar
import Definitions.hex_3a.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RightDerivativeToL2
import Definitions.hex_87.hex_d8.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_NilpotentRightRule
import Definitions.hex_1c.hex_0e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ToL2CongrOnUnitaryBis
import Theorems.hex_da.hex_a3.Thm_GlobalTheory_CompanionTheory_PackEmb_smooth_of_rightOK
import Theorems.hex_9a.hex_ae.Thm_GlobalTheory_CompanionTheory_PackEmb_word_of_rightOK
import Theorems.hex_a9.hex_22.Thm_GlobalTheory_CompanionTheory_PackEmb_memLp_of_level

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped ENNReal InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PackEmb
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.L ReciprocityTheory.ChartRestriction.DS GlobalTheory.CompanionTheory.RightRule
variable {n : ℕ} {ε : Fin n → Bool}
namespace GlobalTheory.CompanionTheory.PackEmb
theorem _root_.solution {X : GMod n} {c : X.V →ₗ[ℂ] (Matrix (Fin n) (Fin n) ℂ → ℂ)} (hR : RightOK ε X c)
    (hC : ContOK ε X c) (hL : ∀ u, LevelF ε (c u) 0) (u : X.V) : IsSmoothL2 ε (c u) := by
  refine ⟨smooth_of_rightOK hR hC u, fun w => ?_⟩
  obtain ⟨v, hv⟩ := word_of_rightOK hR w u
  have e : (fun g : Formalism.REAL.UJ ε => Formalism.REAL.Eword ε w (c u) (Formalism.MainNotions.S.umat g)) =
      fun g => c v (Formalism.MainNotions.S.umat g) := funext fun g => hv _ g.2
  rw [e]
  exact memLp_of_level (hC v) (hL v)
end GlobalTheory.CompanionTheory.PackEmb
