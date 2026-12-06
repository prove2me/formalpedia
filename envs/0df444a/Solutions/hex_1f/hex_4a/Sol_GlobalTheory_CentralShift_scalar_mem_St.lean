-- Prove2me | solution 1 for GlobalTheory.CentralShift.scalar_mem_St
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:01:18.45668+00:00
-- url     : https://prove2.me/submissions/9f858e37-0cae-44d0-9e89-a79a8db7c35c

import Mathlib
import Definitions.hex_ee.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadingsExistRow
import Definitions.hex_cf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExist
import Definitions.hex_6e.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormLiftFormsFiniteGroupAction
import Definitions.hex_7c.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InjectiveOfIndep
import Definitions.hex_9c.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameHeckeIntegralUnitsEqResidueCharProduct
import Definitions.hex_d2.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdempotentSumAuxiliaryPlaces
import Definitions.hex_91.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypePlacesNotPairwiseConjugate
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_08.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralShiftExists
import Theorems.hex_7b.hex_0b.Thm_GlobalTheory_CentralShift_map_smul_one
import Theorems.hex_f6.hex_c2.Thm_GlobalTheory_CentralShift_smul_one_comm
import Theorems.hex_2d.hex_cb.Thm_Formalism_L2_DIV_redFn_frGL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT
open GlobalTheory.IndefiniteRowSideFullHecke.WeilGramSignature
open scoped TensorProduct InnerProductSpace
open GlobalTheory.GalLift
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CentralShift
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
namespace GlobalTheory.CentralShift
theorem _root_.solution (β : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) {u v : Formalism.L2.Herm.intAf F E} (h : u * v = 1)
    {x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)}
    (hx : x.1 = (u : E ⊗[F] Formalism.L2.Herm.Af F) • (1 : Matrix (Fin n) (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))) :
    x ∈ St β ∧ ∀ P, (redFn β P x).1 = resS F P u • (1 : Matrix (Fin n) (Fin n) (kP P)) := by
  have e : frGL β (scal n h) = x := by
    apply Units.ext
    have e1 : ((frGL β (scal n h) : GL (Fin n) _) : Matrix (Fin n) (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) =
      β.1 * (u • (1 : Matrix (Fin n) (Fin n) _)).map (Formalism.L2.Herm.intAf F E).subtype * (β⁻¹).1 := rfl
    rw [e1, map_smul_one, smul_one_comm, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one, hx]
    rfl
  subst e
  refine ⟨⟨_, rfl⟩, fun P => ?_⟩
  rw [redFn_frGL]
  exact map_smul_one (resS F P) u
end GlobalTheory.CentralShift
