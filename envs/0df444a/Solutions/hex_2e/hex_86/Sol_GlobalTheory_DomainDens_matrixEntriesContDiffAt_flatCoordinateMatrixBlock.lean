-- Prove2me | solution 1 for GlobalTheory.DomainDens.matrixEntriesContDiffAt_flatCoordinateMatrixBlock
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:40:22.684787+00:00
-- url     : https://prove2.me/submissions/71a7e383-b227-456c-864c-31ff8835a3d1

import Mathlib
import Definitions.hex_8c.hex_1f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__InterPolyProdSum_e3635b4e67110d13
import Definitions.hex_95.hex_28.Def_Formalism_DegreeFormula_Statement
import Definitions.hex_ec.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurePreservingCompEquiv
import Definitions.hex_ac.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockSymApply
import Definitions.hex_f2.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CurvatureFormMatrixBoundedDomainModelMetricAtZer
import Theorems.hex_09.hex_85.Thm_GlobalTheory_DomainDens_flatCoordinateMatrixBlock_entry_eq_proj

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
open Matrix MvPolynomial Filter Topology ComplexConjugate
open GlobalTheory.HermFrame
open GlobalTheory GlobalTheory.DomainDens
variable {ι : Type} [Fintype ι] {p q n : ℕ} (h : Fintype.card (ι × Fin p × Fin q) = n) (τ : ι)
namespace GlobalTheory.DomainDens
theorem _root_.solution {k : WithTop ℕ∞} (x : ReciprocityTheory.L2DbarEstimates.V n) : MContDiffAt k (flatCoordinateMatrixBlock h τ) x :=
  fun i b => by
    rw [flatCoordinateMatrixBlock_entry_eq_proj]
    exact (ContinuousLinearMap.contDiff (𝕜 := ℂ) (n := k)
      (EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin n) (Fintype.equivFinOfCardEq h (τ, i, b)) : ReciprocityTheory.L2DbarEstimates.V n →L[ℂ] ℂ)).restrict_scalars ℝ |>.contDiffAt
end GlobalTheory.DomainDens
