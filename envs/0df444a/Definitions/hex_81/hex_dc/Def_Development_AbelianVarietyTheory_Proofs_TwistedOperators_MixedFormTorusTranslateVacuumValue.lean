-- Prove2me | Definitions.hex_81.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedFormTorusTranslateVacuumValue
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedFormTorusTranslateVacuumValue
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T02:50:33.952618+00:00
-- url     : https://prove2.me/theorems/81dca296-7888-5b7b-b2f1-43c802f565f2
-- title:
--   Mixed Form Torus Translate Vacuum Value
-- statement:
--   Definitions and structural lemmas for Mixed Form Torus Translate Vacuum Value, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MixedFormTorusTranslateVacuumValue.lean

import Mathlib
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPairingSingleNe
import Definitions.hex_72.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergQuotientOpSumVacuumCommensurableSelfDuStatement
import Definitions.hex_74.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHeisenbergInvariantLinearFormIsotropicVacuStatement
import Definitions.hex_29.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumOpTransversalStatement
import Definitions.hex_cb.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelIndexIntegralMatricesUnitaryDiagonalTranslate
import Definitions.hex_a9.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CayleyUnitaryTorusInvDetIntegralOrderStatement
import Theorems.hex_20.hex_41.Thm_GlobalTheory_InertThetaCompare_Good_rev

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
namespace GlobalTheory.SphTheta.TorusVac
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
def lmulI {n' n : ℕ} (A : Matrix (Fin n') (Fin n') L) : Matrix (Fin n') (Fin n) L →ₗ[intL L] Matrix (Fin n') (Fin n) L where
  toFun x := A * x
  map_add' := Matrix.mul_add A
  map_smul' r x := Matrix.mul_smul A r x
def ex (n' : ℕ) (k : Fin (n' / 2)) (i : Fin n') : ℤ :=
  if i = lo n' k then 1 else if i = (lo n' k).rev then -1 else 0
variable {σ : L →+* L} {δ : L} {ψ : AddChar L ℂ} {n n' : ℕ}
end GlobalTheory.SphTheta.TorusVac


