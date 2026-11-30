-- Prove2me | Definitions.hex_bd.hex_44.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_GmIApply
-- name    : Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_GmIApply
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T01:36:23.847901+00:00
-- url     : https://prove2.me/theorems/bd4423ac-4124-5278-a953-e0266cea3ef1
-- title:
--   Gm IApply
-- statement:
--   Definitions and structural lemmas for Gm IApply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/SandwichH1Classes/SandwichH1Proofs/GmIApply.lean

import Definitions.hex_c1.hex_0e.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_SandwichCompositeOnH1
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
open Matrix Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic Polynomial
variable {ℓ : ℕ} [Fact ℓ.Prime] (Tt : TateTr ℓ) {r : ℕ}
end Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology


