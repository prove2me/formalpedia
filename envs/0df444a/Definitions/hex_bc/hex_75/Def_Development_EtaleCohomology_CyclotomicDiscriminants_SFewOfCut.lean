-- Prove2me | Definitions.hex_bc.hex_75.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SFewOfCut
-- name    : Development_EtaleCohomology_CyclotomicDiscriminants_SFewOfCut
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T15:32:12.24349+00:00
-- url     : https://prove2.me/theorems/bc75e049-5924-5244-9af1-a8c50a442673
-- title:
--   SFew Of Cut
-- statement:
--   Definitions and structural lemmas for SFew Of Cut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CyclotomicDiscriminants/SFewOfCut.lean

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
open NumberField NumberField.InfinitePlace IsDedekindDomain UpperTheory.V.KL UpperTheory.V.ZK
namespace LateralTheory.Q.SFewOfCut
section Res
variable {F : Type} [Field F] {k : Type} [Field k] {r : 𝓞 F →+* k}
end Res
end LateralTheory.Q.SFewOfCut
end


