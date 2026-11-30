-- Prove2me | Definitions.hex_3b.hex_03.Def_Formalism_WachLatticeTwists_TorsionLengthCounts_LengthHomCoker
-- name    : Formalism_WachLatticeTwists_TorsionLengthCounts_LengthHomCoker
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T18:45:55.245256+00:00
-- url     : https://prove2.me/theorems/3b032cb0-1328-47c7-8f81-5680321a6f33
-- title:
--   Length Hom Coker
-- statement:
--   Definitions and structural lemmas for Length Hom Coker, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/TorsionLengthCounts/LengthHomCoker.lean

import Definitions.hex_48.hex_b3.Def_Formalism_WachLatticeTwists_StatementDual
import Definitions.hex_9a.hex_a8.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_LengthKerOfDetEqZero
import Definitions.hex_b4.hex_ab.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_SingleEqSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module IsDiscreteValuationRing Formalism.NG
noncomputable section
namespace Formalism.RepresentationBoundsCohomology
namespace FlowLoadBounds
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
lemma mem_annKO {H : Type*} [AddCommGroup H] [Module O H] (S : Submodule O H)
    (φ : H →ₗ[O] KO O) : φ ∈ annKO O S ↔ ∀ x ∈ S, φ x = 0 := Iff.rfl
section Res
variable {H : Type*} [AddCommGroup H] [Module O H]
def resQ (I M : Submodule O H) : annKO O I →ₗ[O] ((M ⧸ I.comap M.subtype) →ₗ[O] KO O) where
  toFun φ := (I.comap M.subtype).liftQ ((φ : H →ₗ[O] KO O) ∘ₗ M.subtype)
    (fun x hx => LinearMap.mem_ker.mpr ((mem_annKO I φ.1).mp φ.2 (x : H) hx))
  map_add' φ ψ := by ext x; rfl
  map_smul' c φ := by ext x; rfl
end Res
end FlowLoadBounds
end Formalism.RepresentationBoundsCohomology


