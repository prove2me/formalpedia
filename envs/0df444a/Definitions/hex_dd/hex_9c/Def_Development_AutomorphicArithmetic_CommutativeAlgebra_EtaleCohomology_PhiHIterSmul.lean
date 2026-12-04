-- Prove2me | Definitions.hex_dd.hex_9c.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_PhiHIterSmul
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_PhiHIterSmul
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T03:18:30.459611+00:00
-- url     : https://prove2.me/theorems/dd9c808c-e0f2-5a02-a3fd-78dec094abcf
-- title:
--   Phi HIter Smul
-- statement:
--   Definitions and structural lemmas for Phi HIter Smul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/PhiHIterSmul.lean

import Definitions.hex_b1.hex_63.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_PhiIterPull
import Definitions.hex_ba.hex_c3.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_TorsionOfVec
import Definitions.hex_7c.hex_e4.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_SplitOnOfDisj
import Definitions.hex_fc.hex_61.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_SplitPointGeneric
import Definitions.hex_d4.hex_bd.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_MapUSharp
import Definitions.hex_e7.hex_24.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_AveragingTransferKills
import Definitions.hex_5e.hex_11.Def_Development_AutomorphicArithmetic_EtaleIdempotents_ExistsCrystallineLatticeExpansion
import Definitions.hex_f0.hex_f5.Def_Development_AutomorphicArithmetic_EtaleIdempotents_HeckeCorrespondenceProduct
import Definitions.hex_57.hex_15.Def_Development_AutomorphicArithmetic_EtaleIdempotents_LinearCombinationTransferOfProjectorRelations
import Definitions.hex_81.hex_ec.Def_Development_AutomorphicArithmetic_EtaleIdempotents_CrystallineExpansionRelationOfScaledEndomorphism
import Definitions.hex_cd.hex_26.Def_Development_AutomorphicArithmetic_EtaleIdempotents_NatCastPrimeNeZeroAndNotIsUnitIntegers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GroundTheory.PAdicHodge CrystallineSemistableComparison TensorProduct
namespace UpperTheory.Ru.crystallineComparison
open UpperTheory.Gal.crystallineComparison
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
def eLev (e : E.EtFam l K) (M : Model l K) (j lev : ℕ) : M.T j →+ M.MH lev j :=
  AddMonoidHom.mk' (fun x => e M lev j (x.lev lev)) fun x y => map_add (e M lev j) (x.lev lev) (y.lev lev)
end UpperTheory.Ru.crystallineComparison


