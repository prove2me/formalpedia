-- Prove2me | Definitions.hex_70.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasureLeCardMul
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasureLeCardMul
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T13:32:48.366958+00:00
-- url     : https://prove2.me/theorems/70d0320d-fc58-55ff-b354-a6a0b4a07a04
-- title:
--   Measure Le Card Mul
-- statement:
--   Definitions and structural lemmas for Measure Le Card Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasureLeCardMul.lean

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_5e.hex_a9.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlobApprox
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S NumberField Matrix
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.CongIndex
section Lift
variable {O A L n : Type} [CommRing O] [CommRing A] [Algebra O A] [Fintype n] [DecidableEq n]
  [AddCommGroup L] [Module O L] (S : Subring A) (ι : L →ₗ[O] (n → A)) (a : A)
end Lift
section Rank
variable {E : Type} [Field E] [NumberField E] {n : ℕ} (L : Submodule (𝓞 E) (Fin n → E))
end Rank
end GlobalTheory.CongIndex


