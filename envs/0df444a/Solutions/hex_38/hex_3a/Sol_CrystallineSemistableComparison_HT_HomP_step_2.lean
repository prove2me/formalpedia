-- Prove2me | solution 2 for CrystallineSemistableComparison.HT.HomP.step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T17:47:11.436135+00:00
-- url     : https://prove2.me/submissions/ff1862f2-d423-47a8-a7b2-f51b27a7dffb

import Mathlib
import Definitions.hex_58.hex_0f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_SmulMorPull
import Definitions.hex_a5.hex_3e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_NmAMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison.HT
namespace HomP
theorem _root_.solution {A A' : Type} [CommRing A] [CommRing A'] {s : A →+* A'} {P P' : Type 1} [AddCommGroup P] [Module A P]
    [AddCommGroup P'] [Module A' P'] (f : P →ₛₗ[s] P') (l e : ℕ) {a b : P} {a' b' : P'} (h : a = (l : A) ^ e • b) (ha : a' = f a)
    (hb : f b = b') : a' = (l : A') ^ e • b' := by
  rw [ha, h, LinearMap.map_smulₛₗ, map_pow, map_natCast, hb]
end HomP
end CrystallineSemistableComparison.HT
