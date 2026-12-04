-- Prove2me | solution 1 for GlobalTheory.UnramifiedCrys.norm_lt_one_of_mk_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:53:15.715515+00:00
-- url     : https://prove2.me/submissions/daf85758-2848-4c6e-b933-78833115238f

import Mathlib
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_8c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMemWpNormSubLtOne
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_f5.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormSubLtOneOfFix
import Theorems.hex_43.hex_e6.Thm_GlobalTheory_UnramifiedCrys_mem_OC
import Theorems.hex_39.hex_35.Thm_GlobalTheory_ResidueRoot_norm_p_lt_one
import Theorems.hex_07.hex_81.Thm_GlobalTheory_RingBasics_mem_OC
import Theorems.hex_12.hex_3b.Thm_IntegralComplexMem_Bridge_RingBasics_mem_OC


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.UnramifiedCrys
variable {l : ℕ} [hl : Fact l.Prime] {P : LocPrime l} (AI : LocAinf l P)
namespace GlobalTheory.UnramifiedCrys
theorem _root_.solution {a b : OC l}
    (h : Ideal.Quotient.mk (Ideal.span {((l : ℕ) : OC l)}) a =
      Ideal.Quotient.mk (Ideal.span {((l : ℕ) : OC l)}) b) : ‖(a : ℂ_[l]) - b‖ < 1 := by
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 h)
  have h1 := congrArg (fun t : OC l => (t : ℂ_[l])) hw
  push_cast at h1
  rw [h1, norm_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) GlobalTheory.ResidueRoot.norm_p_lt_one
    (mem_OC.1 w.2)
end GlobalTheory.UnramifiedCrys
