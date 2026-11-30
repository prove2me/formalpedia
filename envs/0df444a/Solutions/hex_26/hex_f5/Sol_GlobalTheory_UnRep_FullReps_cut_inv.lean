-- Prove2me | solution 1 for GlobalTheory.UnRep.FullReps.cut_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:42:03.729813+00:00
-- url     : https://prove2.me/submissions/05403d18-997f-4657-be1e-4712aefea549

import Mathlib
import Definitions.hex_3a.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_IsHermForm
import Definitions.hex_3e.hex_34.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClass
import Definitions.hex_29.hex_81.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CramerMemAdelicCompletionOfElementSet
import Definitions.hex_57.hex_18.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicHermitianFormGaloisMemOfMemCompletion
import Definitions.hex_11.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsDenominatorPrimesPrescribed
import Definitions.hex_77.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IdempotentAdelesAndSmallAdelicMatrices
import Definitions.hex_25.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StandardHermitianFormHostFieldInhabitant
import Definitions.hex_45.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryClassNumberDecomposition
import Definitions.hex_ba.hex_85.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUnitaryAdelicDecompositionSplitSupportStatement
import Definitions.hex_41.hex_75.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MovedOfSplitPl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.AdLat GlobalTheory.UnRep ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.UnRep GlobalTheory.UnRep.FullReps
open GlobalTheory.AdLat.Translate GlobalTheory.UnRep.SmallMat
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {n : ℕ}
variable [NumberField E]
omit [NumberField E]
namespace GlobalTheory.UnRep.FullReps
theorem _root_.solution (h : GL (Fin n) (RA F E)) (e : RA F E) (he : e • (h.1 - 1) = h.1 - 1) :
    e • ((h⁻¹).1 - 1) = (h⁻¹).1 - 1 := by
  have : (h⁻¹).1 - 1 = -((h⁻¹).1 * (h.1 - 1)) := by
    rw [mul_sub, Units.inv_mul, mul_one, neg_sub]
  rw [this, smul_neg, ← Matrix.mul_smul, he]
end GlobalTheory.UnRep.FullReps
