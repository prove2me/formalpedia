-- Prove2me | Definitions.hex_3e.hex_2b.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_PhiAIter
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_PhiAIter
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T23:24:46.628474+00:00
-- url     : https://prove2.me/theorems/3e2ba97c-2702-5233-9316-b9ebb29506af
-- title:
--   Phi AIter
-- statement:
--   Definitions and structural lemmas for Phi AIter, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/PhiAIter.lean

import Definitions.hex_54.hex_98.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_PhiAZero
import Definitions.hex_ba.hex_c3.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_TorsionOfVec
import Definitions.hex_d7.hex_d7.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_NatCastQb
import Definitions.hex_91.hex_8b.Def_Development_AutomorphicArithmetic_EtaleIdempotents_GaloisEquivariantTensorDescentOfPrimePowerUnits
import Definitions.hex_53.hex_de.Def_Development_AutomorphicArithmetic_EtaleIdempotents_IntegersResidueEqZeroOfNotIsUnit
import Definitions.hex_3c.hex_ac.Def_Development_AutomorphicArithmetic_EtaleIdempotents_CrisFrobeniusIterateEvalEtaleFamily
import Definitions.hex_6b.hex_8b.Def_Development_AutomorphicArithmetic_EtaleIdempotents_GaloisActionEvalEtaleFamilyExistsDenominator
import Definitions.hex_07.hex_65.Def_Development_AutomorphicArithmetic_EtaleIdempotents_EvalEtaleFamilyMemLimitOfReduced
import Definitions.hex_b1.hex_51.Def_Development_AutomorphicArithmetic_EtaleIdempotents_IntegersResidueEqThetaCoeffPowOfTeichmuller
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GroundTheory.PAdicHodge CrystallineSemistableComparison TensorProduct GlobalTheory.LogCris DividedPowers
namespace UpperTheory.Ru.crystallineComparison
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
def bl (M : Model l K) (j n : ℕ) : (M.HS true j).lim →ₗ[Acris l] M.MH n j :=
  (B.β (B.schFn M.p) (okToOC l K) true n j).comp ((LinearMap.proj n).comp (M.HS true j).lim.subtype)
end UpperTheory.Ru.crystallineComparison


