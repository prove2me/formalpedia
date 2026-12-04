-- Prove2me | Definitions.hex_30.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousPhiPrV
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousPhiPrV
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T15:23:53.713933+00:00
-- url     : https://prove2.me/theorems/30b748ad-035d-5baf-a63f-c8925171d328
-- title:
--   Continuous Phi Pr V
-- statement:
--   Definitions and structural lemmas for Continuous Phi Pr V, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ContinuousPhiPrV.lean

import Mathlib
import Definitions.hex_47.hex_9d.Def_Formalism_LocalToGlobal_HermitianForms_DefsGH
import Definitions.hex_c4.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
namespace GlobalTheory.LevelCharOpen
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {gp : Fin 2 → ℕ}
end GlobalTheory.LevelCharOpen


