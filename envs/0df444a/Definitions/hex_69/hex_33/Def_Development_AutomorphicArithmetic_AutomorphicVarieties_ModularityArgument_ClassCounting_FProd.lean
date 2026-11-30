-- Prove2me | Definitions.hex_69.hex_33.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_FProd
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_FProd
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T15:39:20.487256+00:00
-- url     : https://prove2.me/theorems/6933be04-6b9a-4255-b113-a42240027ede
-- title:
--   FProd
-- statement:
--   Definitions and structural lemmas for FProd, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ClassCounting/FProd.lean

import Definitions.hex_e1.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LemmaKOfSteps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain UpperTheory.V UpperTheory.V.KL UpperTheory.V.ZK
noncomputable section
namespace UpperTheory.V.ZK.Coc
variable {A K : Type} [CommRing A] [CommGroup K]
def F (u : K → K → A) (v : K → A) : (n : ℕ) → (Fin n → K) → A
  | 0, _ => 1
  | 1, g => v (g 0)
  | n + 2, g => u (g 0) (g 1) * F u v n fun i => g i.succ.succ
end UpperTheory.V.ZK.Coc
end


