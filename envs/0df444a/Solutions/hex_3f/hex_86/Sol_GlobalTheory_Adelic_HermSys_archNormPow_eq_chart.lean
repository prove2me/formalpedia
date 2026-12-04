-- Prove2me | solution 1 for GlobalTheory.Adelic.HermSys.archNormPow_eq_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:21:16.371301+00:00
-- url     : https://prove2.me/submissions/cc98ece7-1d8b-481c-a084-068cdbcff60c

import Mathlib
import Definitions.hex_69.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointHeight
import Definitions.hex_d2.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BlockSphereMeanLinForm
import Definitions.hex_0e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemSubPtsCutBaseChangeIff
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmoothOfRelativeDimensionPspace
import Definitions.hex_e1.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IrreducibleOfIrreducibleMap
import Definitions.hex_dd.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeightIffOfDegreeEq
import Theorems.hex_e8.hex_74.Thm_GlobalTheory_Adelic_archSize_smul
import Theorems.hex_73.hex_37.Thm_GlobalTheory_Adelic_LinSys_exists_frame_change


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
open GlobalTheory GlobalTheory.Adelic
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.ChowHt
open GlobalTheory.Adelic.HermSys
variable {F : Type} [Field F] [NumberField F] (T : HermSys F)
variable {K : Type} [Field K] {φ : F →+* K} {σ : F →+* ℂ}
namespace GlobalTheory.Adelic.HermSys
theorem _root_.solution (x : T.PtOver σ) {m : ℤ} (f : (lbZPow T.L m).Sec) (i : T.L.ι)
    (hi : ptOf x.1 ∈ T.L.U i) : T.archNormPow x f =
      ‖valR x.1 _ (Twist.zfun f i)‖ / archSize (T.A σ) (fun j => valR x.1 _ ((T.b j).f i)) ^ m := by
  obtain ⟨c, hc, h₁, h₂⟩ := T.exists_frame_change x.1 i hi
  rw [h₂, show (fun j => valR x.1 _ ((T.b j).f i)) = c • T.coords x.1 from funext fun j => h₁ _, archSize_smul,
    norm_mul, norm_zpow, mul_zpow, mul_div_mul_left _ _ (zpow_ne_zero _ (norm_ne_zero_iff.2 hc)), archNormPow]
end GlobalTheory.Adelic.HermSys
