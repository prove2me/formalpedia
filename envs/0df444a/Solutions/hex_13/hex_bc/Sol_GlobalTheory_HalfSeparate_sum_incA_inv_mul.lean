-- Prove2me | solution 1 for GlobalTheory.HalfSeparate.sum_incA_inv_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:04:45.746799+00:00
-- url     : https://prove2.me/submissions/5535b4e9-21ce-4ca1-99a4-55beb4f5b46b

import Mathlib
import Definitions.hex_49.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HalfSymplZeroRight
import Definitions.hex_0b.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaFunctionZeroOfInvariantFunctionals
import Definitions.hex_5c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOpenSubgroupHalfCharactersSeparate
import Theorems.hex_20.hex_81.Thm_GlobalTheory_LatVac_gram_det_isUnit
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition GlobalTheory.HalfAverage
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HalfSeparate
open GlobalTheory.IdemModTwo
namespace GlobalTheory.HalfSeparate
theorem _root_.solution {D : D7} (W : HSp D) (p i : Fin W.rank) :
    ∑ k, incA D (W.gram⁻¹ p k) * incA D (W.gram k i) = if p = i then 1 else 0 := by
  have h1 : (∑ k, incA D (W.gram⁻¹ p k) * incA D (W.gram k i)) = incA D ((W.gram⁻¹ * W.gram) p i) := by
    rw [Matrix.mul_apply, map_sum (incA D)]
    exact Finset.sum_congr rfl fun k _ => ((incA D).map_mul _ _).symm
  rw [h1, Matrix.nonsing_inv_mul _ (GlobalTheory.LatVac.gram_det_isUnit W), Matrix.one_apply]
  split_ifs
  · exact map_one _
  · exact map_zero _
end GlobalTheory.HalfSeparate
