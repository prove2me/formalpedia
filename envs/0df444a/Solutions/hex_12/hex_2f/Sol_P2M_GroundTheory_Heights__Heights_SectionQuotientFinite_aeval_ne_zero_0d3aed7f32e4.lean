-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SectionQuotientFinite_aeval_ne_zero_0d3aed7f32e4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:26:26.021478+00:00
-- url     : https://prove2.me/submissions/a8fbedc1-32ae-46df-96ed-13f8a41a3032

import Mathlib
import Definitions.hex_9d.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsVertRIndexSteps
import Definitions.hex_e9.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCurveCharts
import Definitions.hex_69.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PVertRIndex
import Definitions.hex_e2.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PSectionIndexNorm
import Definitions.hex_72.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PSectionQuotFinite
import Theorems.hex_21.hex_a4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_mConeMap_homog_81b55e75614a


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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField IsDedekindDomain
noncomputable section
open GroundTheory.Heights₂.Heights.SectionQuotientFinite
variable {T : Type} [Fintype T] {K' : Type} [Field K'] [NumberField K'] (y : (Σ _ : Unit, T) → K')
omit [NumberField K']
namespace GroundTheory.Heights₂.Heights.SectionQuotientFinite
theorem _root_.solution {s : MRing (fun _ : Unit => T)} (hs : IsMultiHomog s (fun _ => 1))
    (hsP : s ∉ mCoordIdeal y) : aeval y s ≠ 0 := by
  intro h0
  apply hsP
  change s ∈ RingHom.ker (mConeMap y)
  rw [RingHom.mem_ker]
  erw [HilbertSamuel.SectionBounded.mConeMap_homog y hs]
  rw [h0, map_zero, zero_mul]
end GroundTheory.Heights₂.Heights.SectionQuotientFinite
