-- Prove2me | solution 1 for GlobalTheory.PlaneSU.det_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:29:23.57171+00:00
-- url     : https://prove2.me/submissions/2ea12cb5-8d96-4e81-81c6-697065c2142b

import Mathlib
import Definitions.hex_a3.hex_60.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OneMemH0WeightZero
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_73.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_QuadraticExtNormFormOverAlgebra
import Definitions.hex_b9.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmExtensionConjugationInvolutiveFixedField
import Definitions.hex_71.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbUnitary
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped Quaternion
open GlobalTheory GlobalTheory.PlaneSU
open Formalism.UG
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.PlaneSU
theorem _root_.solution {A : Matrix n (Fin 2) R} {B : Matrix (Fin 2) n R} (hBA : B * A = 1)
    (X : Matrix (Fin 2) (Fin 2) R) : (emb A B X).det = X.det := by
  unfold emb
  rw [Matrix.mul_assoc, Matrix.det_one_add_mul_comm, Matrix.mul_assoc, hBA, Matrix.mul_one, add_sub_cancel]
end GlobalTheory.PlaneSU
