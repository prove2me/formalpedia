-- Prove2me | solution 1 for GlobalTheory.FundSeq.surjective_half_of_onto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:09:33.151478+00:00
-- url     : https://prove2.me/submissions/2ddfc6cb-9cf1-437e-9172-a496f73a0b59

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_f1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusIsDomainBdRIsField
import Definitions.hex_ca.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CanonicalAcrisToBdRPlusUniqueEquivariantApprox
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_fb.hex_d5.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisIncl
import Definitions.hex_15.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsCrisPOfIsCrisDR
import Theorems.hex_7c.hex_50.Thm_GlobalTheory_FundSeq_pair_onto_of_tied

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.FundSeq
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.FundSeq
theorem _root_.solution (h : ∀ (l : ℕ) [Fact l.Prime], OntoAt l) (D : Formalism.BasicNotions.D7) : Formalism.MainNotions.LocalSituation.adm1 D :=
  fun l _ K u w => pair_onto_of_tied (D.locT l) (h l) K u w
end GlobalTheory.FundSeq
