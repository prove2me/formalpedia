-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.typed_factor_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:41:11.467152+00:00
-- url     : https://prove2.me/submissions/0c7e1c60-61c3-4d64-83cd-bfdd8cd1320a

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Theorems.hex_0a.hex_24.Thm_Formalism_MainNotions_BridgeLemma_finprod_typedPl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S NumberField IsDedekindDomain
variable (D : D7)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (h0 : SplitsE D (D.host.g 0)) (h1 : SplitsE D (D.host.g 1)) : HostFactorProductPowerIdentity D := by
  unfold HostFactorProductPowerIdentity f3G
  rw [finprod_typedPl D h0 h1 (fun x : ℝ => 1 + 3 / x), Fin.prod_univ_two, mul_pow]
end Formalism.MainNotions.BridgeLemma
