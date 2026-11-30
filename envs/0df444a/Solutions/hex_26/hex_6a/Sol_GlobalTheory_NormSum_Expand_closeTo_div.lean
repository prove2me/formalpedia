-- Prove2me | solution 1 for GlobalTheory.NormSum.Expand.closeTo_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:20:09.33598+00:00
-- url     : https://prove2.me/submissions/41bed9ed-9ea4-4c51-b102-337b61bc6187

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
theorem _root_.solution {cc : Ideal (𝓞 D.host.K)} {N N' m Q : ℕ} (hQ : 0 < Q) {g : GL (Fin N) (AE D)}
    {g' : GL (Fin N') (AE D)}
    {z z' : Matrix (Fin N') (Fin N) D.host.E} (h : CloseTo D cc (m * Q) g g' z z') :
    CloseTo D cc m g g' ((Q : D.host.E)⁻¹ • z) ((Q : D.host.E)⁻¹ • z') := by
  rw [closeTo_iff] at *
  intro i j
  obtain ⟨y, hy, e⟩ := h i j
  refine ⟨y, hy, ?_⟩
  have hQ0 : (Q : D.host.E) ≠ 0 := Nat.cast_ne_zero.2 hQ.ne'
  have h1 : inc D (Q : D.host.E)⁻¹ * (Q : AE D) = 1 := by
    rw [← map_natCast (inc D), ← map_mul, inv_mul_cancel₀ hQ0, map_one]
  rw [dif_smul, Matrix.smul_apply, e, smul_eq_mul, Nat.cast_mul]
  linear_combination (m * y) * h1
end GlobalTheory.NormSum.Expand
