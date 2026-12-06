-- Prove2me | solution 2 for GlobalTheory.ChernMeas.const_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T18:46:16.311519+00:00
-- url     : https://prove2.me/submissions/01e39e0f-2bdf-46ca-a0fe-fe128280886b

import Mathlib
import Definitions.hex_8c.hex_1f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__InterPolyProdSum_e3635b4e67110d13
import Definitions.hex_4d.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurableChernPolyTopDensity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.ChernMeas
namespace GlobalTheory.ChernMeas
theorem _root_.solution {X σ : Type} [MeasurableSpace X] (p : MvPolynomial σ ℂ) :
    (fun _ : X => p) ∈ measPoly X σ := fun _ => measurable_const
end GlobalTheory.ChernMeas
