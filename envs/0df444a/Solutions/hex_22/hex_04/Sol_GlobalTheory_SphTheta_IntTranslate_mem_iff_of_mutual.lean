-- Prove2me | solution 1 for GlobalTheory.SphTheta.IntTranslate.mem_iff_of_mutual
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:35:25.364566+00:00
-- url     : https://prove2.me/submissions/f50bf3a8-5bcd-4fc9-9ff8-89f57869014a

import Mathlib
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPairingSingleNe
import Definitions.hex_29.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSymmetricElementaryDivisorsUnitary
import Definitions.hex_f2.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SumDiagOrderEqOfIntegralTranslateIndicatorRelati
import Theorems.hex_32.hex_31.Thm_GlobalTheory_SphTheta_IntTranslate_int_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.UG GlobalTheory.Hk3 GlobalTheory.FinWeil GlobalTheory.SphTheta ValuativeRel Classical
open GlobalTheory.LFun (HasSatU IsSatVecU heckeVec)
open GlobalTheory.LGrp (bcParam extProd)
open GlobalTheory.WeilM (UG IsQuad Darboux symp sbClass SB IsWeilB IsWeilPair TestClass schr dbl diagCols)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalThetaInertPlace (str chi IsUnramAdd)
open scoped TensorProduct
open GlobalTheory GlobalTheory.SphTheta GlobalTheory.SphTheta.IntTranslate
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {m : ℕ}
theorem solution {A B : GL (Fin m) L} (h1 : (A⁻¹).1 * B.1 ∈ intMat L (Fin m) (Fin m))
    (h2 : (B⁻¹).1 * A.1 ∈ intMat L (Fin m) (Fin m)) (t : Matrix (Fin m) (Fin m) L) :
    t * B.1 ∈ intMat L (Fin m) (Fin m) ↔ t * A.1 ∈ intMat L (Fin m) (Fin m) := by
  constructor
  · intro h
    have e : t * A.1 = (t * B.1) * ((B⁻¹).1 * A.1) := by
      rw [mul_assoc, ← mul_assoc B.1, Units.mul_inv, one_mul]
    rw [e]
    exact int_mul h h2
  · intro h
    have e : t * B.1 = (t * A.1) * ((A⁻¹).1 * B.1) := by
      rw [mul_assoc, ← mul_assoc A.1, Units.mul_inv, one_mul]
    rw [e]
    exact int_mul h h1
