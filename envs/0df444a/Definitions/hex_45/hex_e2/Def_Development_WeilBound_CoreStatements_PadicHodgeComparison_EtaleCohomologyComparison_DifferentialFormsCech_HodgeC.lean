-- Prove2me | Definitions.hex_45.hex_e2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_HodgeC
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_HodgeC
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T20:37:07.51521+00:00
-- url     : https://prove2.me/theorems/45e26c21-b3a6-55a6-b35e-dc3622878fbf
-- title:
--   Hodge C
-- statement:
--   Definitions and structural lemmas for Hodge C, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/DifferentialFormsCech/HodgeC.lean

import Mathlib
import Definitions.hex_00.hex_a7.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsDlogFirstChernClass
import Definitions.hex_68.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_CoeEqAlgebraMapZeroEquiv
import Definitions.hex_8e.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_InstFintypeHodgeBidegree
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
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace CrystallineSemistableComparison.Om
section
variable {K : Type} [Field K] {X Y : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K))
abbrev HodgeC (a j : ℕ) : Type := GlobalTheory.HodgeCoh.hodgeH q a j
variable {q} in

def pullC {p : Y ⟶ Spec (CommRingCat.of K)} (u : Y ⟶ X) (hu : u ≫ q = p) (a j : ℕ) : HodgeC q a j →ₗ[K] HodgeC p a j :=
  GlobalTheory.HodgeCoh.hodgePull hu a j
end
end CrystallineSemistableComparison.Om


