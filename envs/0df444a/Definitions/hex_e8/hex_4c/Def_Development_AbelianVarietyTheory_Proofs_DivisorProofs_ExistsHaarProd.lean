-- Prove2me | Definitions.hex_e8.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarProd
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarProd
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T12:43:59.321242+00:00
-- url     : https://prove2.me/theorems/e84cefd5-28d0-5ce5-bec1-d142a90e578a
-- title:
--   Exists Haar Prod
-- statement:
--   Definitions and structural lemmas for Exists Haar Prod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHaarProd.lean

import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField MeasureTheory
open scoped TensorProduct ENNReal Pointwise
namespace GlobalTheory.TamUnf
section Fin
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
def finSU (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E) : Subgroup (HA (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af F) σ J) :=
  (Matrix.GeneralLinearGroup.det.comp (HR (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af F) σ J).subtype).ker
end Fin
end GlobalTheory.TamUnf


