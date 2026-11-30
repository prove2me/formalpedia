-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_VerticalPointSurjective_mem_formSet_of_5f76653d30a9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:52:37.107115+00:00
-- url     : https://prove2.me/submissions/56386419-1acd-409e-b180-120b9fa55809

import Mathlib
import Definitions.hex_5f.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsVertPointLengthSteps
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
import Definitions.hex_53.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PVertPointSurj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.VerticalPointSurjective
variable {T : Type} [Fintype T]
variable {K' : Type} [Field K']
namespace GroundTheory.Heights₂.Heights.VerticalPointSurjective
theorem _root_.solution {y : (Σ _ : Unit, T) → K'} {t : T} {Q : Ideal (MRing (fun _ : Unit => T))}
    {c : curveRing y} (e : ℕ) {g : MRing (fun _ : Unit => T)} (hg : IsMultiHomog g (fun _ => e))
    (hv : aeval y g = (c : K') * y ⟨(), t⟩ ^ e) (hgQ : g ∈ Q) : c ∈ formSet y t Q := by
  rw [formSet, Set.mem_ofPred_eq]
  exact ⟨e, g, hg, hv, hgQ⟩
end GroundTheory.Heights₂.Heights.VerticalPointSurjective
