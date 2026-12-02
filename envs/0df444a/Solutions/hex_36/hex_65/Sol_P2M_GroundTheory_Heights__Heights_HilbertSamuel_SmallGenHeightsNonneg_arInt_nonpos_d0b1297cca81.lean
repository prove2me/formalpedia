-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenHeightsNonneg_arInt_nonpos_d0b1297cca81
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T16:35:20.146828+00:00
-- url     : https://prove2.me/submissions/4bde2aee-f1a7-42e4-9736-05623a0052cb

import Mathlib
import Definitions.hex_76.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StSmallGenHeightsNonneg
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_a6.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PSmallGenHeightsNonneg
import Theorems.hex_e0.hex_37.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenHeightsNonneg_finsum_mem_nonpos__a913d636c87c
import Theorems.hex_d0.hex_61.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenHeightsNonneg_maDensity_fin_zero_05bf98c1d42a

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
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SmallGenHeightsNonneg
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SmallGenHeightsNonneg
theorem _root_.solution {W : Ideal (MRing ι)} {A : HermLine ι} {s : MRing ι}
    (hsm : ∀ z ∈ mcPts W, ‖eval z (map (Int.castRingHom ℂ) s)‖ ≤ A.h z) :
    arInt W s A (Fin.elim0 : Fin 0 → HermLine ι) ≤ 0 := by
  unfold arInt ptsIntegral
  split_ifs with hΨ
  · unfold ptsIntegralAt
    refine integral_nonpos fun y ↦ ?_
    refine finsum_mem_nonpos' _ _ fun w _ ↦ ?_
    unfold sheetDensity
    split_ifs with hγ
    · have hz : hγ.choose y ∈ mcPts W := hγ.choose_spec.2.self_of_nhds.2.1
      rw [maDensity_fin_zero, mul_one]
      unfold logNorm
      have hpos := A.pos _ hz.1
      exact Real.log_nonpos (div_nonneg (norm_nonneg _) hpos.le)
        ((div_le_one hpos).mpr (hsm _ hz))
    · exact le_rfl
  · exact le_rfl
end GroundTheory.Heights₂.Heights.HilbertSamuel.SmallGenHeightsNonneg
