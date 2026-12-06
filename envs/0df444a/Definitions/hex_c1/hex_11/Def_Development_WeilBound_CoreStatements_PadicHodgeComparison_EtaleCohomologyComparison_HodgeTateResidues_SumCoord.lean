-- Prove2me | Definitions.hex_c1.hex_11.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_SumCoord
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_SumCoord
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T06:34:11.133306+00:00
-- url     : https://prove2.me/theorems/c11107ab-e280-589d-8cc3-047fb3842c8f
-- title:
--   Sum Coord
-- statement:
--   Definitions and structural lemmas for Sum Coord, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/SumCoord.lean

import Mathlib
import Definitions.hex_67.hex_21.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsEtaleFirstChernUntwisted
import Definitions.hex_30.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_KProps
import Definitions.hex_7d.hex_ef.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdmissibleMinors_ConnAbs
import Definitions.hex_b6.hex_97.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdmissibleMinors_RedAbs
import Definitions.hex_89.hex_c2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_IsFirstChernDeRhamUnique
import Definitions.hex_89.hex_94.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_RSubOneMem
import Definitions.hex_f1.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPrimitiveCl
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
open CategoryTheory Limits AlgebraicGeometry TensorProduct
namespace CrystallineSemistableComparison.HT
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
def Pure (P : HTPre l K) (M : Model l K) (a n : ℕ) (v : M.T n) (c : Hdg M.q a n) : Prop :=
  (∀ φ, P.h M a n (M.toV n v) φ = kC K (φ c)) ∧ ∀ a', a' ≠ a → ∀ φ, P.h M a' n (M.toV n v) φ = 0
def hb (P : HTPre l K) {M : Model l K} (hM : M.Sm) (n a : ℕ) :
    Module.Basis (Fin (Module.finrank K (Hdg M.q a n))) K (Hdg M.q a n) :=
  haveI := (P.fin M hM a n).1
  Module.finBasis _ _
end CrystallineSemistableComparison.HT


