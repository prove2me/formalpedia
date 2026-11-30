-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.superDiag_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T04:01:41.201321+00:00
-- url     : https://prove2.me/submissions/838e04c4-262e-4362-89cc-de8b33b293c0

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_01.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__NotIsGenericDetRepTwo_461173a5118a9903
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_3e.hex_e7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenMat
import Theorems.hex_ca.hex_63.Thm_DiscreteGroups_sglob_DzType_mul_apply_super

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.SplitWeil ValuativeRel Matrix
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
variable {R : Type} [CommRing R] {m : ℕ}
namespace DiscreteGroups.sglob.DzType
theorem _root_.solution {u c : GL (Fin m) R} (hu : u ∈ unipB R (Fin m)) (hc : c ∈ unipB R (Fin m)) :
    superDiag (u * c) = superDiag u + superDiag c := by
  simp only [superDiag, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  exact mul_apply_super hu hc (Finset.mem_filter.1 hj).2
end DiscreteGroups.sglob.DzType
