-- Prove2me | solution 1 for P2M_CoverDenseAlt_Rename__out_eq_2208c1f4a791
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:43:10.834779+00:00
-- url     : https://prove2.me/submissions/bf38bbc9-f345-4537-b5fe-531a974e357b

import Definitions.hex_52.hex_a5.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_HeightRecRFull
import Definitions.hex_a8.hex_2a.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_PtsIntegralMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CoverDenseAlt CoverDenseAlt.Rename₂
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights
variable {K : Type} [Fintype K] {ι ι' : K → Type} [∀ k, Fintype (ι k)] [∀ k, Fintype (ι' k)]
  (e : ∀ k, ι k ≃ ι' k)
namespace CoverDenseAlt.Rename₂
theorem _root_.solution (V : Ideal (MRing ι)) (g : ((Σ k, ι k) → ℂ) → ℝ)
    (hg : ∀ (c : K → ℂ) (z : (Σ k, ι k) → ℂ), (∀ k, c k ≠ 0) → z ∈ mcPts V → g (fun p => c p.1 * z p) = g z)
    (z : mcPts V) : g (Quot.out (Quot.mk _ z : projPts V) : mcPts V) = g z := by
  let G : projPts V → ℝ := Quot.lift (fun z : mcPts V => g z) (by
    rintro z z' ⟨c, hc, h⟩
    rw [h, hg c z hc z.2])
  have h1 : ∀ w : mcPts V, g w = G (Quot.mk _ w) := fun _ => rfl
  rw [h1, h1, Quot.out_eq]
end CoverDenseAlt.Rename₂
