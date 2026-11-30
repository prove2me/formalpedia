-- Prove2me | solution 1 for GlobalTheory.ThFr.hermForm_Hm_rmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:03:43.033906+00:00
-- url     : https://prove2.me/submissions/dc472fb7-7257-4151-a521-aa8de6ac0565

import Mathlib
import Definitions.hex_46.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajorantOrthogonality
import Definitions.hex_48.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_PolyDerivSmulLetter
import Definitions.hex_79.hex_61.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MemIffConjugateNotMem
import Definitions.hex_6e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DetOfTriangular
import Definitions.hex_c4.hex_85.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DifferentiableOnLeftInverse
import Definitions.hex_59.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MajLactRmul
import Definitions.hex_02.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_DifferentiableOnDetHMat
import Theorems.hex_22.hex_1f.Thm_GlobalTheory_ThFr_hermForm_Hm
import Theorems.hex_2b.hex_55.Thm_GlobalTheory_ThFr_imInv_rmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex
open scoped ComplexConjugate
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (hermForm omegaStd)
open GlobalTheory GlobalTheory.ThFr
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r) {g : ℕ}
variable {X}
variable (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r)
variable (x : Frame X.Ψ r) {b : Frame X.Ψ r} (hb : b ∈ Bor X.Ψ r)
include hb
namespace GlobalTheory.ThFr
theorem _root_.solution (z w : Fin g → ℂ) :
    hermForm (Hm X bas idx (rmul x b)) ((borMat X b).submatrix idx idx *ᵥ z)
      ((borMat X b).submatrix idx idx *ᵥ w) = hermForm (Hm X bas idx x) z w := by
  rw [hermForm_Hm, hermForm_Hm, mulVec_mulVec, mulVec_mulVec, hMat_rmul_mul bas idx x hb,
    imInv_rmul bas idx x hb]
end GlobalTheory.ThFr
