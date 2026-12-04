-- Prove2me | solution 1 for GlobalTheory.Adelic.HermSys.isHeight_iff_of_degree_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:02:04.591716+00:00
-- url     : https://prove2.me/submissions/e087e4d1-dd2a-4cde-aadf-d58e79b7fff5

import Mathlib
import Definitions.hex_69.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointHeight
import Definitions.hex_d2.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BlockSphereMeanLinForm
import Definitions.hex_0e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemSubPtsCutBaseChangeIff
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmoothOfRelativeDimensionPspace
import Definitions.hex_e1.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IrreducibleOfIrreducibleMap
import Definitions.hex_dd.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeightIffOfDegreeEq
import Theorems.hex_4e.hex_58.Thm_GlobalTheory_Adelic_HermSys_isHeight_iff
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_ff.hex_e2.Thm_GlobalTheory_ChowHt_IsChowForm_isChowFormInt
import Theorems.hex_47.hex_b6.Thm_GlobalTheory_Chow_IsBlockHomogeneous_unique
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique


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
namespace GlobalTheory.Adelic.HermSys
theorem _root_.solution {d : ℕ} {g : MvPolynomial (Fin (T.D + 1) × Fin T.N) F}
    (hg : IsChowForm T.imageIdeal T.D d g) (hd : (d : ℤ) = T.del) {h : ℝ} :
    T.IsHeight h ↔ ∃ f : MvPolynomial (Fin (T.D + 1) × Fin T.N) F, IsChowForm T.imageIdeal T.D d f ∧
      ((T.D : ℝ) + 1) * T.del * h = formHeight d T.w T.A f := by
  rw [isHeight_iff, ← hd, Int.cast_natCast]
  refine ⟨fun ⟨d', f, hf, e⟩ => ?_, fun ⟨f, hf⟩ => ⟨d, f, hf⟩⟩
  obtain rfl := (hf.isChowFormInt.unique hg.isChowFormInt).1
  exact ⟨f, hf, e⟩
end GlobalTheory.Adelic.HermSys
