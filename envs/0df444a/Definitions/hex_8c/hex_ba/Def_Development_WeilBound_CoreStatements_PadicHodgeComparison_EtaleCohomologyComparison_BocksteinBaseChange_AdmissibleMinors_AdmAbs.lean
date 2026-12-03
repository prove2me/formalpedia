-- Prove2me | Definitions.hex_8c.hex_ba.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdmissibleMinors_AdmAbs
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdmissibleMinors_AdmAbs
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-02T23:44:30.441991+00:00
-- url     : https://prove2.me/theorems/8cbae08f-0c14-5875-b360-ba9b5a094641
-- title:
--   Adm Abs
-- statement:
--   Definitions and structural lemmas for Adm Abs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AdmissibleMinors/AdmAbs.lean

import Mathlib
import Definitions.hex_09.hex_6b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsTailAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
namespace CrystallineSemistableComparison.AdmAbs
variable {F : Type*} [Field F] {Γ : Type*} (σ : Γ → F →+* F) (S : Subring F) {X : Type*}
def Indep {r : ℕ} (w : Fin r → X → F) : Prop :=
  ∀ μ : Fin r → F, (∀ i, μ i ∈ S) → (∀ i g, σ g (μ i) = μ i) → (∀ x, ∑ i, μ i * w i x = 0) → μ = 0
end CrystallineSemistableComparison.AdmAbs


