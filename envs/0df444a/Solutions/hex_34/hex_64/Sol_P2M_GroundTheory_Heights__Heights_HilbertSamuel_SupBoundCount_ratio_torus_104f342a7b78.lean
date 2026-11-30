-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_ratio_torus_104f342a7b78
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:31:32.431585+00:00
-- url     : https://prove2.me/submissions/aa24501c-c6ad-4d93-8f38-de8d92f96020

import Mathlib
import Definitions.hex_f6.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSupBoundCount
import Definitions.hex_41.hex_1c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSupBoundBlock
import Definitions.hex_84.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SupBoundCountIntegrals
import Theorems.hex_d2.hex_08.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundBlock_normRatio_torus_621a78fe074d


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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory Filter Topology Matrix
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SupBoundCount
variable {D : ℕ} {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [CharZero Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SupBoundCount
theorem _root_.solution (d : HSMBlockDatum D K ι Ω) {f : MRing ι} {n : ℕ} (hf : IsMultiHomog f (blockDeg d.k₀ n))
    (c : K → ℂ) (z : (Σ k, ι k) → ℂ) (hc : ∀ k, c k ≠ 0) :
    ‖eval (fun p => c p.1 * z p) (map (Int.castRingHom ℂ) f)‖ / d.A.h (fun p => c p.1 * z p) ^ n =
      ‖eval z (map (Int.castRingHom ℂ) f)‖ / d.A.h z ^ n :=
  SupBoundBlock.normRatio_torus hf d.A d.deg ⟨c, hc, rfl⟩
end GroundTheory.Heights₂.Heights.HilbertSamuel.SupBoundCount
