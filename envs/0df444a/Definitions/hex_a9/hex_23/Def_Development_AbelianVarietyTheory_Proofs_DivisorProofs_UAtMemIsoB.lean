-- Prove2me | Definitions.hex_a9.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UAtMemIsoB
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UAtMemIsoB
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T13:19:25.077159+00:00
-- url     : https://prove2.me/theorems/a92306cb-f7db-50a0-ad13-ae4b2f9bcfa6
-- title:
--   UAt Mem Iso B
-- statement:
--   Definitions and structural lemmas for UAt Mem Iso B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UAtMemIsoB.lean

import Mathlib
import Definitions.hex_ff.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeIntZero
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ConeSoB
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.VanishLoc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def liftT (v : Pl F) : Fv F v ⊗[F] E →ₗ[F] AE F E := (GlobalTheory.LatVac.liftV v).rTensor E
variable {n n₁ d d₁ : ℕ}
def uAt (H : Plane E n n₁) (H' : Plane E d d₁) (v : Pl F) (t : Fv F v ⊗[F] E) : Matrix (Fin n) (Fin d) (AE F E) :=
  Matrix.vecMulVec (incV F H.x) (liftT v t • incV F H'.y)
end GlobalTheory.VanishLoc


