-- Prove2me | solution 1 for GlobalTheory.GrassTop.RelVanish.numLin_relPoly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T05:21:08.200038+00:00
-- url     : https://prove2.me/submissions/e840603d-f664-41b3-bb4f-6b6084ab5722

import Mathlib
import Definitions.hex_e7.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootToFlag
import Definitions.hex_01.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagMapChernRootsX
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_28.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GrassmannProductIntegralEqZeroOfMemRelIdeal
import Theorems.hex_12.hex_98.Thm_GlobalTheory_GrassTop_RelVanish_numLin_apply
import Theorems.hex_0d.hex_01.Thm_Formalism_DegreeFormula_degreeEsymmMulEqZero
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_dc.hex_16.Thm_GlobalTheory_Schubert_RelKill_flagMap_relPoly
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.GoodMetric GlobalTheory.LieBase GlobalTheory.GrassTop
open Classical
open GlobalTheory GlobalTheory.GrassTop GlobalTheory.GrassTop.RelVanish
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.GrassTop.RelVanish
theorem _root_.solution (H : Host E) (Dw : Datum H) (τ : GlobalTheory.AllWt.Psi H) (k : ℕ) (hk : 1 ≤ k)
    (a : MvPolynomial ((E →+* ℂ) × ℕ) ℝ) : numLin H Dw (GlobalTheory.PointChern.relPoly τ k * a) = 0 := by
  rw [numLin_apply, map_mul (chernRoots Dw.mult), mul_assoc, map_mul, GlobalTheory.Schubert.RelKill.flagMap_relPoly]
  exact Formalism.DegreeFormula.degreeEsymmMulEqZero _ _ τ k _ hk
end GlobalTheory.GrassTop.RelVanish
