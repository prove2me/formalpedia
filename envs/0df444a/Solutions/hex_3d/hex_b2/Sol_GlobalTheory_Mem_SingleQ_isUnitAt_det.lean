-- Prove2me | solution 1 for GlobalTheory.Mem.SingleQ.isUnitAt_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:27:49.891879+00:00
-- url     : https://prove2.me/submissions/ce0acd3b-3c0f-4b4f-95db-8152c1c4de77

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
variable {L : Type} [Field L] [NumberField L] (P : HeightOneSpectrum (𝓞 L))
namespace GlobalTheory.Mem.SingleQ
theorem _root_.solution {r : ℕ} {k : GL (Fin r) (P.adicCompletion L)} (hk : k ∈ GLint (OP P) r) :
    IsUnitAt P (GeneralLinearGroup.det k) := by
  obtain ⟨h1, h2⟩ := hk
  have hdet : ∀ M : Matrix (Fin r) (Fin r) (P.adicCompletion L), IsInt (OP P) M → M.det ∈ OP P := by
    intro M hM
    have e : M = (OP P).subtype.mapMatrix (Matrix.of fun i j => (⟨M i j, hM i j⟩ : OP P)) := by
      ext i j; rfl
    rw [e, ← RingHom.map_det]
    exact Subtype.property _
  have a := (mem_adicCompletionIntegers_iff₂ P _).1 (hdet _ h1)
  have b := (mem_adicCompletionIntegers_iff₂ P _).1 (hdet _ h2)
  have hmul : (k : Matrix (Fin r) (Fin r) (P.adicCompletion L)).det * ((k⁻¹ : GL (Fin r) (P.adicCompletion L)) : Matrix (Fin r) (Fin r) (P.adicCompletion L)).det = 1 := by
    rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
  unfold IsUnitAt
  rw [Matrix.GeneralLinearGroup.val_det_apply]
  apply le_antisymm a
  calc (1 : _) = Valued.v (k : Matrix (Fin r) (Fin r) (P.adicCompletion L)).det *
        Valued.v ((k⁻¹ : GL (Fin r) (P.adicCompletion L)) : Matrix (Fin r) (Fin r) (P.adicCompletion L)).det := by rw [← map_mul, hmul, map_one]
    _ ≤ Valued.v (k : Matrix (Fin r) (Fin r) (P.adicCompletion L)).det * 1 := by
      first
      | exact mul_le_mul_left' b _
      | exact mul_le_mul_of_nonneg_left b (zero_le _)
      | gcongr
    _ = _ := mul_one _
end GlobalTheory.Mem.SingleQ
