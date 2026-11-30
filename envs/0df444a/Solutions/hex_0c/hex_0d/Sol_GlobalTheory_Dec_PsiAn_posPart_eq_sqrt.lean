-- Prove2me | solution 1 for GlobalTheory.Dec.PsiAn.posPart_eq_sqrt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:24:25.461497+00:00
-- url     : https://prove2.me/submissions/b0a2611e-c26f-4e08-a22f-f6f1aadc2710

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_eb.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiHolomorphicNearPositiveMatricesAtOneStatement
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_06.hex_9b.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IndefiniteUnitaryPreservesForm
import Definitions.hex_64.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiEntriesRealAnalytic
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_9a.hex_06.Thm_GlobalTheory_Dec_posPart_eq_of_sq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Formalism.MainNotions.S Formalism.REAL
open scoped InnerProductSpace ComplexOrder ContDiff Topology Matrix.Norms.L2Operator MatrixOrder
noncomputable section
open GlobalTheory GlobalTheory.Dec GlobalTheory.Dec.PsiAn
variable {n : ℕ}
namespace GlobalTheory.Dec.PsiAn
theorem _root_.solution {g : Matrix (Fin n) (Fin n) ℂ} (hg : IsUnit g) : posPart g = CFC.sqrt (gᴴ * g) := by
  have h0 : (0 : Matrix (Fin n) (Fin n) ℂ) ≤ gᴴ * g :=
    Matrix.nonneg_iff_posSemidef.2 (Matrix.posSemidef_conjTranspose_mul_self g)
  have hsq : CFC.sqrt (gᴴ * g) * CFC.sqrt (gᴴ * g) = gᴴ * g := CFC.sqrt_mul_sqrt_self _ h0
  have hgH : IsUnit gᴴ := by rw [← Matrix.star_eq_conjTranspose]; exact hg.star
  have hu : IsUnit (gᴴ * g) := hgH.mul hg
  have hsu : IsUnit (CFC.sqrt (gᴴ * g)) := (CFC.isUnit_sqrt_iff _ h0).2 hu
  have hpd : (CFC.sqrt (gᴴ * g)).PosDef :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg _)).posDef_iff_isUnit.2 hsu
  exact posPart_eq_of_sq hpd hsq
end GlobalTheory.Dec.PsiAn
