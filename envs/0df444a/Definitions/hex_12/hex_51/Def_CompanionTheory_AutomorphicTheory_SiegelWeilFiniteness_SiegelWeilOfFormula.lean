-- Prove2me | Definitions.hex_12.hex_51.Def_CompanionTheory_AutomorphicTheory_SiegelWeilFiniteness_SiegelWeilOfFormula
-- name    : CompanionTheory_AutomorphicTheory_SiegelWeilFiniteness_SiegelWeilOfFormula
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T14:36:43.0165+00:00
-- url     : https://prove2.me/theorems/12514ee8-3778-53d3-b42d-4de8b1d18d5f
-- title:
--   Siegel Weil Of Formula
-- statement:
--   Definitions and structural lemmas for Siegel Weil Of Formula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/SiegelWeilFiniteness/SiegelWeilOfFormula.lean

import Definitions.hex_bd.hex_04.Def_CompanionTheory_AutomorphicTheory_SiegelWeilFiniteness_AdelicCovolumeFinite
import Definitions.hex_0e.hex_70.Def_CompanionTheory_AutomorphicTheory_SiegelWeilFiniteness_Bridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace CompanionTheory.SWFin
open HeckeCharacterZeroLocus.SiegelWeilU
def SiegelFormula : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J →
      SiegelDensities F E σ M J
end CompanionTheory.SWFin


