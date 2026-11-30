-- Prove2me | Definitions.hex_7e.hex_5f.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SChainPf
-- name    : Development_EtaleCohomology_CyclotomicDiscriminants_SChainPf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T15:34:40.500721+00:00
-- url     : https://prove2.me/theorems/7e5f566d-72df-52e3-b29b-4fe4fbfe0b6b
-- title:
--   SChain Pf
-- statement:
--   Definitions and structural lemmas for SChain Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CyclotomicDiscriminants/SChainPf.lean

import Definitions.hex_e1.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LemmaKOfSteps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory.V.ZK
namespace LateralTheory.Q.SChainPf
variable {A : Type} [CommRing A]
def S (n : ℕ) : A := ∑ j : Fin n, (-1 : A) ^ ((j : ℕ) + 1)
end LateralTheory.Q.SChainPf


