-- Prove2me | solution 2 for GlobalTheory.SphTheta.TorusFirst.ordL_of_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T19:45:29.520481+00:00
-- url     : https://prove2.me/submissions/6aeaf2de-4e04-4569-aca1-b13db2f8ee76

import Mathlib
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPairingSingleNe
import Definitions.hex_c8.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumOpTransversal
import Definitions.hex_72.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergQuotientOpSumVacuumCommensurableSelfDuStatement
import Definitions.hex_74.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHeisenbergInvariantLinearFormIsotropicVacuStatement
import Definitions.hex_5e.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedModelFormValueTorusGeneratorFirstGroup
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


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
theorem _root_.solution {x : L} (hx : Valued.v x = WithZero.exp (1 : ℤ)) : ordL x = -1 := by
  have key : ∀ (w : WithZero (Multiplicative ℤ)) (h : w ≠ 0), w = WithZero.exp (1 : ℤ) →
      -Multiplicative.toAdd (WithZero.unzero h) = -1 := by
    rintro _ h rfl; rfl
  unfold ordL
  rw [dif_neg (by rw [hx]; exact WithZero.exp_ne_zero)]
  exact key _ _ hx
end GlobalTheory.SphTheta.TorusFirst
