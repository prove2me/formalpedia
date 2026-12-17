-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Ald.Asc.eq_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:43:32.970491+00:00
-- url     : https://prove2.me/submissions/f4739062-bed7-41b4-857a-a1504aa2fcf4

import Definitions.hex_ba.hex_dd.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_PartCharInv
import Definitions.hex_4b.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordinateChangeRealisedWithDoubleStatement
import Definitions.hex_b6.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterInvariantAdelicFormEqMulEvalZeroStatement
import Definitions.hex_28.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicSchwartzNeZeroAtOriginStatement
import Definitions.hex_70.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPlanePairConverse
import Definitions.hex_bb.hex_62.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_DiagonalColumnInclusion_IncMDiagCols
import Theorems.hex_b3.hex_f5.Thm_P2M_PositivityTheory_SiegelWeilFormula_Ald_Asc_incM_mul__9a838135f1f3
import Theorems.hex_bb.hex_28.Thm_P2M_PositivityTheory_SiegelWeilFormula_Ald_Asc_incM_one__3e058e8dc0da
import Theorems.hex_49.hex_12.Thm_PositivityTheory_SiegelWeilFormula_Ald_Asc_split_cols

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ald PositivityTheory.SiegelWeilFormula.Ald.Asc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace PositivityTheory.SiegelWeilFormula.Ald.Asc
theorem _root_.solution {m n : ℕ} (b : GL (Fin n ⊕ Fin n) E) (w : Matrix (Fin m) (Fin n ⊕ Fin n) (AE F E)) :
    ∃ Z X : Mx F E m n, w = Z * (incM F b.1.toCols₁)ᵀ + X * (incM F b.1.toCols₂)ᵀ := by
  refine ⟨(w * (incM F (b⁻¹).1)ᵀ).toCols₁, (w * (incM F (b⁻¹).1)ᵀ).toCols₂, ?_⟩
  rw [split_cols, Matrix.mul_assoc, ← Matrix.transpose_mul, ← incM_mul', Units.mul_inv, incM_one',
    Matrix.transpose_one, Matrix.mul_one]
end PositivityTheory.SiegelWeilFormula.Ald.Asc
