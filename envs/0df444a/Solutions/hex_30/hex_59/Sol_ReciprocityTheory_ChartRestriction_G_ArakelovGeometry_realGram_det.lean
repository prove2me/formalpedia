-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.realGram_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:16:32.397862+00:00
-- url     : https://prove2.me/submissions/f35fad4c-1e44-4a0a-8085-4f991d9d1f06

import Definitions.hex_55.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_IsBergDensity
import Definitions.hex_06.hex_f6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_SectionModuleEqSpanPow
import Definitions.hex_01.hex_c6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_AParamSt
import Definitions.hex_0e.hex_48.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ABridgeStA
import Definitions.hex_d3.hex_26.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ABridgeStB
import Definitions.hex_74.hex_93.Def_ReciprocityTheory_GeometryOfNumbers_PluriharmonicAnalysis_BergmanDerivSt
import Definitions.hex_8d.hex_fb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ABridgeSt
import Theorems.hex_95.hex_f0.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_conj_bGram
import Theorems.hex_39.hex_d4.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_realGram_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.GeometryOfNumbersTheory MvPolynomial MeasureTheory Module Filter Asymptotics
open scoped ComplexOrder
variable {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ] {D : ℕ}
namespace ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
theorem _root_.solution {m : ConeMetric ℂ (Ix κ)} {μ : Measure (Ix κ → ℂ)} (hm : IsConjInvariant m)
    (hμ : μ.map conjPt = μ) (n : ℕ) {r : ℕ} (b : Fin r → MvPolynomial (Ix κ) ℚ) :
    (realGram (K := ℚ) (fun _ => m) (fun _ => μ) n b).det =
      (bGram μ (fun k => secFun (b k)) (wgt m n)).det.re := by
  have hmat : bGram μ (fun k => secFun (b k)) (wgt m n) =
      (realGram (K := ℚ) (fun _ => m) (fun _ => μ) n b).map Complex.ofRealHom := by
    ext i j
    rw [Matrix.map_apply, realGram_eq]
    exact ((Complex.conj_eq_iff_re.1 (conj_bGram hm hμ n b i j)).symm)
  rw [hmat, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  rfl
end ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
