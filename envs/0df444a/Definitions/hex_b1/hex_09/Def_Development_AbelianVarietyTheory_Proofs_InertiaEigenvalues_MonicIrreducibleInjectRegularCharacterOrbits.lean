-- Prove2me | Definitions.hex_b1.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonicIrreducibleInjectRegularCharacterOrbits
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonicIrreducibleInjectRegularCharacterOrbits
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T19:02:12.951538+00:00
-- url     : https://prove2.me/theorems/b10989dc-2fe9-59ba-af39-3994b5ac430e
-- title:
--   Monic Irreducible Inject Regular Character Orbits
-- statement:
--   Definitions and structural lemmas for Monic Irreducible Inject Regular Character Orbits, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MonicIrreducibleInjectRegularCharacterOrbits.lean

import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_13.hex_d4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenRegularCharacters_7e37b0d3a96055e0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq GlobalTheory.Published Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
noncomputable section
namespace GlobalTheory.PrimeLabOrbit
variable {g : ℕ} [hg : Fact g.Prime]
section adjoin
variable {d : ℕ} {P : (ZMod g)[X]} (hP : IsPrimeLab d P)
include hP
end adjoin
variable {K : Type} [Field K] [Algebra (ZMod g) K]
end GlobalTheory.PrimeLabOrbit
end


