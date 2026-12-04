-- Prove2me | Definitions.hex_1f.hex_b2.Def_Formalism_PeriodIntegrals_XgCTieBr
-- name    : Formalism_PeriodIntegrals_XgCTieBr
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T02:37:12.878156+00:00
-- url     : https://prove2.me/theorems/1fb24048-bd11-597c-b2ba-66310d8dbfc7
-- title:
--   Xg CTie Br
-- statement:
--   Definitions and structural lemmas for Xg CTie Br, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/XgCTieBr.lean

import Definitions.hex_a6.hex_84.Def_Formalism_LocalToGlobal_Columns_GoodXgTie
import Definitions.hex_f1.hex_fc.Def_Formalism_PeriodIntegrals_XgNamed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace PI
def XgCTieBr : Prop :=
  PI.XgNamed.BrauerSplit →
  ∀ {X : Formalism.L2.Col.Fields} (Pr : Formalism.L2.Col.Primes X) {m : ℕ} (Ch : Formalism.L2.Col.Chars X Pr m) (r : ℕ)
    [∀ i, Fact (Pr.g i).Prime] (σ : X.K →+* ℂ) (teich : ∀ i : Fin 2, Formalism.CyclotomicNorms.Fbar (Pr.g i) →* ℂ)
    (ζ : ∀ i : Fin 2, ℕ → Formalism.CyclotomicNorms.Fbar (Pr.g i)),
    Formalism.L2.Col.XgCTie Pr Ch r σ teich ζ
end PI


