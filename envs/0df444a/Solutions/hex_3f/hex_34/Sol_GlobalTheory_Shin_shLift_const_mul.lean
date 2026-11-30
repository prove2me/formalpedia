-- Prove2me | solution 1 for GlobalTheory.Shin.shLift_const_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:17:57.866128+00:00
-- url     : https://prove2.me/submissions/6ee159de-0e18-47b5-b8fb-5d630e201c1c

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_85.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedVirtualCharacterNormOneSupportStatement
import Definitions.hex_59.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedHarishChandraInductionGLIsTwistedClassFunStatement
import Definitions.hex_52.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalCharacterGLIsCharacterNormOneOfRegularStatement
import Definitions.hex_d7.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCharacterHarishChandraProductCuspidalGLOfRegulStatement
import Definitions.hex_91.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShintaniLiftClassFunctionIsometryStatement
import Definitions.hex_0c.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVirtualCharacterShintaniPsiLiftStatement
import Definitions.hex_48.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftLDegRegStatement
import Definitions.hex_4b.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraProductShintaniLiftGaloisStatement
import Definitions.hex_20.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalGaloisPairingEqPmOnePrimeDegreeStatement
import Definitions.hex_99.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjoinCoordsArithVar
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
open GlobalTheory GlobalTheory.Shin
namespace GlobalTheory.Shin
theorem _root_.solution {F F' : Type} [Field F] [Field F'] [Algebra F F'] (s : F' ≃ₐ[F] F') {n : ℕ}
    (a : ℂ) (f : GL (Fin n) F → ℂ) (δ : GL (Fin n) F') :
    shLift s (fun x => a * f x) δ = a * shLift s f δ := by
  unfold shLift
  split_ifs <;> simp
end GlobalTheory.Shin
