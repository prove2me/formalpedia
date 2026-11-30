-- Prove2me | Definitions.hex_37.hex_43.Def_Development_WeilBound_CoreStatements_ProjectiveValuations_NV
-- name    : Development_WeilBound_CoreStatements_ProjectiveValuations_NV
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T11:26:40.435427+00:00
-- url     : https://prove2.me/theorems/3743381c-2117-5e1b-8639-b1994402bf26
-- title:
--   NV
-- statement:
--   Definitions and structural lemmas for NV, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ProjectiveValuations/NV.lean

import Mathlib
import Definitions.hex_09.hex_c4.Def_Formalism_LocalToGlobal_ProjectiveLattices_PetersonNormSubspace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
namespace DifferentiableLines
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
def NV (Xo : Moduli D l) (c : Coeff l) (σ : c.F →+* ℂ) (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ y : FrPt Xo c (CAt σ), ∃ (a' : (E →+* ℂ) × ℕ → ℕ) (n' : ℕ), Dom a' n' ∧ ∃ g ∈ sec Xo c a' n',
    ∃ f ∈ sec Xo c (a + a') (n + n'), evR Xo c g y ≠ 0 ∧ evR Xo c f y ≠ 0
end DifferentiableLines


