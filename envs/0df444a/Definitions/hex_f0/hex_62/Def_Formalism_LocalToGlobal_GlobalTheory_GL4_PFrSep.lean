-- Prove2me | Definitions.hex_f0.hex_62.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrSep
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL4_PFrSep
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T16:42:14.64527+00:00
-- url     : https://prove2.me/theorems/f062a1f9-cb7d-5743-a593-205ee6019c23
-- title:
--   PFr Sep
-- statement:
--   Definitions and structural lemmas for PFr Sep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PFrSep.lean

import Definitions.hex_c6.hex_60.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrLoc
import Definitions.hex_cf.hex_b2.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieSep
import Definitions.hex_f9.hex_d9.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieIdx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr
open Formalism.UG Formalism.UG.CS Formalism.UG.P Formalism.BasicNotions Formalism.L2.GlobalTheoryTheory.Comp Formalism.L2.Herm
def GenMod {E : Type} [Field E] [NumberField E] {r : ℕ} (Λ : Submodule (𝓞 E) (Fin r → E)) (M : ℕ) : Prop :=
  ∃ b : Fin r → Fin r → E, (∀ a, b a ∈ Λ) ∧
    ∀ x ∈ Λ, ∃ c : Fin r → 𝓞 E, ∃ z ∈ Λ, x = ∑ a, c a • b a + (M : E) • z
section Gen
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
def matOf (S : HSpace E) (γ : S.V ≃ₗ[E] S.V) : GL (Fin S.rank) E :=
  Matrix.GeneralLinearGroup.toLin.symm
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv E (Fin S.rank → E)).symm
      (((crd S).symm.trans γ).trans (crd S)))
end Gen
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr
end


