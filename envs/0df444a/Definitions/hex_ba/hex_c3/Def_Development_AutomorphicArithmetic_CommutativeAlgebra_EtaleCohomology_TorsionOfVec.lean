-- Prove2me | Definitions.hex_ba.hex_c3.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_TorsionOfVec
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_TorsionOfVec
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-02T23:46:32.350585+00:00
-- url     : https://prove2.me/theorems/bac386b8-d70b-5543-994b-6789500153a8
-- title:
--   Torsion Of Vec
-- statement:
--   Definitions and structural lemmas for Torsion Of Vec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/TorsionOfVec.lean

import Definitions.hex_25.hex_24.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_VecZero
import Definitions.hex_02.hex_43.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ZASmul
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
open TensorProduct
namespace UpperTheory.Ru.crystallineComparison
section Abstract
variable {R F A C T N ι : Type*} [CommRing R] [CommRing F] [Algebra R F] [CommRing A] [Algebra R A]
  [CommRing C] [Algebra F C] [AddCommGroup T] [Module R T] [AddCommGroup N] [Module A N] [Fintype ι]
end Abstract
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.E GlobalTheory.EtC GroundTheory.PAdicHodge
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
def levAdd (e : EtFam l K) (M : Model l K) (n j : ℕ) : M.T j →+ M.MH n j :=
  AddMonoidHom.mk' (fun w => e M n j (w.lev n)) fun w w' => map_add (e M n j) (w.lev n) (w'.lev n)
end UpperTheory.Ru.crystallineComparison


