-- Prove2me | Definitions.hex_d0.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitPlaceDualQuotientComponentsIff
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitPlaceDualQuotientComponentsIff
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T11:36:49.149053+00:00
-- url     : https://prove2.me/theorems/d07bd89a-e9a3-59df-a96b-af006226fb8a
-- title:
--   Split Place Dual Quotient Components Iff
-- statement:
--   Definitions and structural lemmas for Split Place Dual Quotient Components Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SplitPlaceDualQuotientComponentsIff.lean

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_43.hex_8d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitIntLoc
import Definitions.hex_58.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DualLatticeLocalCharacterization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
namespace GlobalTheory.St.G.DualComp
section Form
variable {A : Type} [CommRing A] {n : ℕ} (σ : A →+* A) (J : Matrix (Fin n) (Fin n) A)
end Form
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
  (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E)
end GlobalTheory.St.G.DualComp
namespace GlobalTheory.St.G
end GlobalTheory.St.G


