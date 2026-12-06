-- Prove2me | solution 1 for GlobalTheory.WtClass.ptOf_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:02:28.755766+00:00
-- url     : https://prove2.me/submissions/b7ca0b96-4893-4a0b-9dce-81b8d555ca74

import Mathlib
import Definitions.hex_77.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgWeightHighestWeightExistsUniqueAntitoneStatement
import Definitions.hex_23.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraicWeightPolyMatrixMultiplicativeStatement
import Definitions.hex_12.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolynomialRepGLComplexAlgebraicWeightEvalPointStatement
import Definitions.hex_b5.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBorelEigenvectorOfPolynomialRepGLComplexStatement
import Definitions.hex_8d.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanRationalPointOrbitAlgebraicWeight
import Definitions.hex_54.hex_e3.Def_Formalism_LocalToGlobal_Columns_MtAdWtIrr
import Definitions.hex_f9.hex_7f.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HwFixEx
import Definitions.hex_41.hex_c9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HwFixLine
import Definitions.hex_7e.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_GLDense
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_86.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoFormsOff
import Definitions.hex_80.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SubsetTwistExceptionalPlaces
import Definitions.hex_92.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameEquivApply
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_86.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MulVecEqProdSmul
import Definitions.hex_4a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraicWeightDominantIsoExists
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WtClass
open Matrix Formalism.L2.NG ReciprocityTheory.Aut Formalism.AUTREP NumberField GlobalTheory.AlgWtHW Filter Topology
open Formalism.L2.Col
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  (emb : ι → L →+* ℂ) (hinj : Function.Injective emb)
  (hcm : ∀ τ τ', emb τ ≠ ComplexEmbedding.conjugate (emb τ'))
  (hall : ∀ σ : L →+* ℂ, ∃ t, σ = emb t ∨ σ = ComplexEmbedding.conjugate (emb t))
include hinj hcm
namespace GlobalTheory.WtClass
theorem _root_.solution (g : ι → GL (Fin n) ℂ) (τ : ι) :
    ptOf emb g (ComplexEmbedding.conjugate (emb τ)) = ((g τ)⁻¹).valᵀ := by
  ext i j; exact mtwPtOf_conj emb hinj hcm g τ i j
end GlobalTheory.WtClass
