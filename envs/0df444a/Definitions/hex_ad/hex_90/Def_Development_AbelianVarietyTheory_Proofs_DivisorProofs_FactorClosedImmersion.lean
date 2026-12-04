-- Prove2me | Definitions.hex_ad.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorClosedImmersion
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorClosedImmersion
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T13:05:54.090646+00:00
-- url     : https://prove2.me/theorems/ad908df2-6e90-5ab0-a10f-6dc9dc4baddd
-- title:
--   Factor Closed Immersion
-- statement:
--   Definitions and structural lemmas for Factor Closed Immersion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FactorClosedImmersion.lean

import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
noncomputable section
namespace GlobalTheory.PDivGroup
variable {p : ℕ} {k : Type} [CommRing k]
def liftClosed {K G H : PDivGroup p k} (i : K ⟶ G) (hi : ∀ n : ℕ, Function.Surjective (i.app n))
    (f : H ⟶ G) (hf : ∀ n : ℕ, RingHom.ker (i.app n) ≤ RingHom.ker (f.app n)) : H ⟶ K :=
  ⟨fun n => liftSurj (i.app n) (hi n) (f.app n) (hf n), fun n => BialgHom.ext fun b => by
    obtain ⟨a, rfl⟩ := hi (n + 1) b
    change H.res n (liftSurj (i.app (n + 1)) (hi (n + 1)) (f.app (n + 1)) (hf (n + 1))
        (i.app (n + 1) a)) =
      liftSurj (i.app n) (hi n) (f.app n) (hf n) (K.res n (i.app (n + 1) a))
    rw [liftSurj_apply, res_app, res_app, liftSurj_apply]⟩
end GlobalTheory.PDivGroup


