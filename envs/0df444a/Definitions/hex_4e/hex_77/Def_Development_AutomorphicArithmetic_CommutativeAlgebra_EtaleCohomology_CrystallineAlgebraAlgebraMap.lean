-- Prove2me | Definitions.hex_4e.hex_77.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_CrystallineAlgebraAlgebraMap
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_CrystallineAlgebraAlgebraMap
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T00:09:02.376698+00:00
-- url     : https://prove2.me/theorems/4e77f9e6-1609-5852-b0f8-c5fe9b80164f
-- title:
--   Crystalline Algebra Algebra Map
-- statement:
--   Definitions and structural lemmas for Crystalline Algebra Algebra Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/CrystallineAlgebraAlgebraMap.lean

import Definitions.hex_cf.hex_a6.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_TestFacts
import Definitions.hex_80.hex_67.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_FiltrationSpanDividedPowers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
namespace UpperTheory.Ru.crystallineComparison
variable {l : ℕ} [Fact l.Prime]
section Ring
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] {T : ι → Type} [∀ i, CommRing (T i)]
  (f : ∀ i, R →+* T i)
end Ring
section Acr
variable {A : PAlg l} {ι : Type} [Fintype ι] {B : ι → PAlg l} (f : ∀ i, A ⟶ B i)
end Acr
end UpperTheory.Ru.crystallineComparison


