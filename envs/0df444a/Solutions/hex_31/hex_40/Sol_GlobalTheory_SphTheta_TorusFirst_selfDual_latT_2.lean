-- Prove2me | solution 2 for GlobalTheory.SphTheta.TorusFirst.selfDual_latT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T22:22:27.650031+00:00
-- url     : https://prove2.me/submissions/4ef0c319-8422-4210-b8fc-96dfd19dd46f

import Mathlib
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPairingSingleNe
import Definitions.hex_c8.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumOpTransversal
import Definitions.hex_72.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergQuotientOpSumVacuumCommensurableSelfDuStatement
import Definitions.hex_74.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHeisenbergInvariantLinearFormIsotropicVacuStatement
import Definitions.hex_5e.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedModelFormValueTorusGeneratorFirstGroup
import Theorems.hex_ca.hex_41.Thm_GlobalTheory_SphTheta_TorusFirst_dTor_mul
import Theorems.hex_6a.hex_67.Thm_GlobalTheory_SphTheta_TorusFirst_dInv_mul_dTor
import Theorems.hex_a5.hex_53.Thm_GlobalTheory_SphTheta_TorusFirst_pairing_mul_diagonal
import Theorems.hex_70.hex_92.Thm_GlobalTheory_SphTheta_TorusFirst_mem_latT
import Theorems.hex_1d.hex_36.Thm_Formalism_FrobeniusOrbits_Principal_pairing


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.UG GlobalTheory.Hk3 GlobalTheory.FinWeil GlobalTheory.SphTheta ValuativeRel Classical
open GlobalTheory.LFun (HasSatU IsSatVecU heckeVec)
open GlobalTheory.LGrp (bcParam extProd)
open GlobalTheory.WeilM (UG IsQuad Darboux symp sbClass SB IsWeilB IsWeilPair TestClass schr dbl diagCols)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalThetaInertPlace (str chi IsUnramAdd)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SphTheta GlobalTheory.SphTheta.TorusFirst
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
namespace GlobalTheory.SphTheta.TorusFirst
theorem _root_.solution {σ : L →+* L} {δ : L} {ψ : AddChar L ℂ} {ϖ : L} (hσϖ : σ ϖ = ϖ) (hϖ : ϖ ≠ 0) {n n' : ℕ}
    (k : Fin (n / 2)) (h : SelfDual (pairing σ δ ψ) (intMat L (Fin n') (Fin n))) :
    SelfDual (pairing σ δ ψ) (latT ϖ n n' k) := by
  intro x
  rw [mem_latT, h]
  constructor
  · intro hx b hb
    rw [← pairing_mul_diagonal _ (dTor_mul hσϖ hϖ k)]
    exact hx _ hb
  · intro hx a ha
    have hb : a * diagonal (dInv ϖ n k) ∈ latT ϖ n n' k := by
      rw [mem_latT, Matrix.mul_assoc, dInv_mul_dTor hϖ, Matrix.mul_one]; exact ha
    have := hx _ hb
    rw [← pairing_mul_diagonal _ (dTor_mul hσϖ hϖ k), Matrix.mul_assoc, dInv_mul_dTor hϖ, Matrix.mul_one] at this
    exact this
end GlobalTheory.SphTheta.TorusFirst
