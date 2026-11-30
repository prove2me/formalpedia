-- Prove2me | solution 1 for GlobalTheory.Dec.PsiAn.continuousAt_posPart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:37:50.09921+00:00
-- url     : https://prove2.me/submissions/09ed92f2-8065-432a-b40f-608532fa1b89

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_eb.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiHolomorphicNearPositiveMatricesAtOneStatement
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_06.hex_9b.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IndefiniteUnitaryPreservesForm
import Definitions.hex_64.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiEntriesRealAnalytic
import Theorems.hex_0c.hex_0d.Thm_GlobalTheory_Dec_PsiAn_posPart_eq_sqrt
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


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
theorem _root_.solution {g : Matrix (Fin n) (Fin n) ℂ} (hg : IsUnit g) : ContinuousAt posPart g := by
  have hev : (fun x : Matrix (Fin n) (Fin n) ℂ => CFC.sqrt (star x * x)) =ᶠ[𝓝 g] posPart := by
    filter_upwards [Units.isOpen.mem_nhds hg] with x hx
    rw [Matrix.star_eq_conjTranspose]
    exact (posPart_eq_sqrt hx).symm
  refine ContinuousAt.congr ?_ hev
  have hc : Continuous (fun x : Matrix (Fin n) (Fin n) ℂ => star x * x) :=
    continuous_star.mul continuous_id
  have h0 : ∀ x : Matrix (Fin n) (Fin n) ℂ, star x * x ∈ {a : Matrix (Fin n) (Fin n) ℂ | 0 ≤ a} :=
    fun x => by
      show 0 ≤ star x * x
      rw [Matrix.star_eq_conjTranspose]
      exact Matrix.nonneg_iff_posSemidef.2 (Matrix.posSemidef_conjTranspose_mul_self x)
  exact (CFC.continuousOn_sqrt.comp_continuous hc h0).continuousAt
end GlobalTheory.Dec.PsiAn
