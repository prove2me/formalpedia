-- Prove2me | Definitions.hex_25.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicFormValuesNearPointSpec
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicFormValuesNearPointSpec
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T19:11:06.44068+00:00
-- url     : https://prove2.me/theorems/25a2b02c-c8ec-53fe-a6c7-0bfce707fbe5
-- title:
--   Adelic Form Values Near Point Spec
-- statement:
--   Definitions and structural lemmas for Adelic Form Values Near Point Spec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AdelicFormValuesNearPointSpec.lean

import Mathlib
import Definitions.hex_36.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlESymmApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2.Forms Formalism.UG Formalism.L2.GlobalTheoryTheory.LocalLatticeBases NumberField IsDedekindDomain Matrix GlobalTheory.LevelHecke
open scoped TensorProduct
namespace GlobalTheory.LevelHecke.ValAt
section
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
end
end GlobalTheory.LevelHecke.ValAt


