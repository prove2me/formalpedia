-- Prove2me | solution 1 for GlobalTheory.Mem.SingleQ.localZ_map
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:42:09.69674+00:00
-- url     : https://prove2.me/submissions/eec1d1a1-b514-487a-b805-7781ffcab707

import Definitions.hex_f6.hex_19.Def_Formalism_LocalToGlobal_Divisibility_QLocTied
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HostPins
import Definitions.hex_5f.hex_47.Def_Formalism_DoubleCosetMeasures_LatticeCoset
import Definitions.hex_e6.hex_a6.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_IsClosedLowUni
import Definitions.hex_89.hex_59.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TopoAF
import Definitions.hex_29.hex_29.Def_ReciprocityTheory_GeneralLinearIntegers_AlgebraMapIntMemOint
import Definitions.hex_60.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsNrm
import Definitions.hex_50.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLocalAtCompletionIntegersChosenUniformiserStatement
import Definitions.hex_33.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CardResidueRingCompletionChosenUniformiserStatement
import Definitions.hex_dc.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHaarGLCompletionIntegersVolOneStatement
import Definitions.hex_8c.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAddHaarCompletionIntegralMatricesVolOneStatement
import Definitions.hex_7f.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CardGLFiniteFieldEqPowMulProdStatement
import Definitions.hex_41.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SingleBlockDoublingIntegralValue
import Theorems.hex_f7.hex_23.Thm_GlobalTheory_Mem_SingleQ_rowEqM_apply
import Theorems.hex_63.hex_fd.Thm_GlobalTheory_Mem_SingleQ_rowEq_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DoubleCosetMeasures Formalism.L2.Host Formalism.L2.DIV Formalism.L2.DIV.QLoc GlobalTheory.Mem.HD
open scoped ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.SingleQ
variable {F : Type} [Field F] [MeasurableSpace F]
variable [TopologicalSpace F] [IsTopologicalRing F]
omit [IsTopologicalRing F]
theorem solution {r t : ℕ} (μ : Measure (GL (Fin r) F)) (m : Measure (Matrix (Fin r ⊕ Fin t) (Fin r) F))
    (χ : Fˣ →* ℂˣ) (nrm : AbsoluteValue F ℝ) (Φ : Matrix (Fin (r + t)) (Fin r) F → ℂ) (c : GL (Fin r) F → ℂ) :
    localZ μ (m.map (rowEqM r t)) χ nrm Φ Φ c = localZ μ m χ nrm (Φ ∘ rowEq r t) (Φ ∘ rowEq r t) c := by
  unfold localZ
  congr 1 with g
  congr 1
  unfold weilIP
  rw [integral_map_equiv]
  congr 1 with x
  simp only [omegaS, rowEqM_apply, Function.comp_apply, rowEq_mul, Fintype.card_sum, Fintype.card_fin]
