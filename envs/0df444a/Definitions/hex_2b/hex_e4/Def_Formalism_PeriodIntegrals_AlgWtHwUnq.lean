-- Prove2me | Definitions.hex_2b.hex_e4.Def_Formalism_PeriodIntegrals_AlgWtHwUnq
-- name    : Formalism_PeriodIntegrals_AlgWtHwUnq
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T03:24:06.482465+00:00
-- url     : https://prove2.me/theorems/2be45ab3-3f3f-405f-a9bc-0e3e792d1638
-- title:
--   Alg Wt Hw Unq
-- statement:
--   Definitions and structural lemmas for Alg Wt Hw Unq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/AlgWtHwUnq.lean

import Definitions.hex_8f.hex_39.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsAut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace PI.AlgWtHwUnq
open NumberField IsDedekindDomain Formalism.L2.NG ReciprocityTheory.Aut
variable (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ)
def Stmt : Prop :=
  ∀ (a : AlgWt L n) (τ : L →+* ℂ) (lam lam' : Fin n → ℤ), a.HWAt τ lam → a.HWAt τ lam' → lam = lam'
end PI.AlgWtHwUnq


