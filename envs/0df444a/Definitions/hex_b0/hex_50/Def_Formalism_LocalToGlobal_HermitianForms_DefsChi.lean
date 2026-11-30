-- Prove2me | Definitions.hex_b0.hex_50.Def_Formalism_LocalToGlobal_HermitianForms_DefsChi
-- name    : Formalism_LocalToGlobal_HermitianForms_DefsChi
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T17:31:28.537437+00:00
-- url     : https://prove2.me/theorems/b050de47-96d4-4cca-ae0d-2c7d1f3052b9
-- title:
--   Defs Chi
-- statement:
--   Definitions and structural lemmas for Defs Chi, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/DefsChi.lean

import Definitions.hex_9c.hex_a7.Def_Formalism_LocalToGlobal_HermitianForms_PsiZeroNontrivialCharacter
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
namespace Formalism.L2.Forms
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {gp : Fin 2 → ℕ}
structure CharacterCompatible (G : GLoc F E σ gp) (m : ℕ) : Prop where

  dist : ∀ i v h a b, a < m → b < m → G.chiB i v h a = G.chiB i v h b → a = b

  same : ∀ i v h v' h' a (n : ℤ), a < m → G.chiB i v h a (n : kv F v) = G.chiB i v' h' a (n : kv F v')

  pow : ∀ i, ∃ om : MulChar (ZMod (gp i)) ℂ, orderOf om = gp i - 1 ∧
    ∀ v h a (n : ℤ), a < m → G.chiB i v h a (n : kv F v) = (om ^ (2 * (a + 1))) (n : ZMod (gp i))
end Formalism.L2.Forms
end


