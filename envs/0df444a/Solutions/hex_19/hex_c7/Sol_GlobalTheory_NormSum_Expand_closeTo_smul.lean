-- Prove2me | solution 1 for GlobalTheory.NormSum.Expand.closeTo_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:16:11.221355+00:00
-- url     : https://prove2.me/submissions/54dfd039-ffe7-4434-b429-37372b2defb0

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_2f.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPointStatement
import Definitions.hex_8f.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLineStatement
import Definitions.hex_43.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumUnderAdelicPairModulusOneStatement
import Definitions.hex_64.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DefiniteThetaPairTestVectorExpansion
import Theorems.hex_24.hex_97.Thm_GlobalTheory_NormSum_Expand_dif_smul
import Theorems.hex_df.hex_03.Thm_GlobalTheory_NormSum_Expand_IhE_mul
import Theorems.hex_25.hex_a2.Thm_GlobalTheory_NormSum_Expand_closeTo_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.Expand
variable {D : D7}
namespace GlobalTheory.NormSum.Expand
theorem _root_.solution {cc : Ideal (𝓞 D.host.K)} {N N' m : ℕ} {g : GL (Fin N) (AE D)} {g' : GL (Fin N') (AE D)}
    {z z' : Matrix (Fin N') (Fin N) D.host.E} (h : CloseTo D cc m g g' z z') (a : D.host.E)
    (ha : inc D a ∈ OhE D) : CloseTo D cc m g g' (a • z) (a • z') := by
  rw [closeTo_iff] at *
  intro i j
  obtain ⟨y, hy, e⟩ := h i j
  exact ⟨inc D a * y, IhE_mul ha hy, by rw [dif_smul, Matrix.smul_apply, e, smul_eq_mul]; ring⟩
end GlobalTheory.NormSum.Expand
