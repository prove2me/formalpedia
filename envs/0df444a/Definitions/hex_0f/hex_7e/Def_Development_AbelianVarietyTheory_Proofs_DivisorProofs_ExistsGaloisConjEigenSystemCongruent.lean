-- Prove2me | Definitions.hex_0f.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGaloisConjEigenSystemCongruent
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGaloisConjEigenSystemCongruent
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T13:39:30.519478+00:00
-- url     : https://prove2.me/theorems/0f7e25dd-0d07-5e1f-bcb7-b2315f328d08
-- title:
--   Exists Galois Conj Eigen System Congruent
-- statement:
--   Definitions and structural lemmas for Exists Galois Conj Eigen System Congruent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGaloisConjEigenSystemCongruent.lean

import Mathlib
import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBlockOfOccurs
import Definitions.hex_43.hex_2e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChebotarevDegreeOneIffCheb_897d6ff5a2cb8115
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_f2.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGaloisLiftResidueCongruencePadicStatement
import Definitions.hex_7f.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemilinearActionDualWeylTensorStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.DIV GlobalTheory.ExpFrame Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LogSmallConstantBounds Formalism.CohomologicalDescent.ShortWeightBounds Formalism.CohomologicalDescent.LD Formalism.RankGapBounds.FormsTensorLocalization
namespace GlobalTheory.ExpFrame.Conj
end GlobalTheory.ExpFrame.Conj


