-- Prove2me | Definitions.hex_ff.hex_33.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_DescIsoOfPb
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_DescIsoOfPb
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-02T10:41:37.808702+00:00
-- url     : https://prove2.me/theorems/ff33b69b-e861-563d-be60-999683043b65
-- title:
--   Desc Iso Of Pb
-- statement:
--   Definitions and structural lemmas for Desc Iso Of Pb, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/DescIsoOfPb.lean

import Definitions.hex_b5.hex_ed.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_HkOfPush
import Definitions.hex_bb.hex_aa.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_SplitsOfSplitOn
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
open CategoryTheory Limits AlgebraicGeometry CrystallineSemistableComparison
namespace UpperTheory.Ru.crystallineComparison
open UpperTheory.Gal.crystallineComparison
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
abbrev G {M N : Model l K} (u : M.X ⟶ N.X) (hu : u ≫ N.p = M.p) : E.gb M ⟶ E.gb N :=
  GlobalTheory.Et.geomMap (PadicAlgCl l) M.q (Model.genMap u hu) (Model.genMap_q u hu)
abbrev gX (M : Model l K) : E.gb M ⟶ M.X := pullback.fst _ _ ≫ pullback.fst _ _
end UpperTheory.Ru.crystallineComparison


