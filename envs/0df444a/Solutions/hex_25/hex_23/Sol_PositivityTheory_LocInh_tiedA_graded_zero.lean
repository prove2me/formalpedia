-- Prove2me | solution 1 for PositivityTheory.LocInh.tiedA_graded_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:12:46.123196+00:00
-- url     : https://prove2.me/submissions/a55aae9e-71ad-467f-bc41-9a1d99a76c94

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_8b.hex_2e.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_NonemptyThetaLOfTied
import Definitions.hex_cc.hex_fa.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FilQuot
import Definitions.hex_91.hex_1b.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InvRestrictScalarsMem
import Definitions.hex_b2.hex_7f.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_TiedAInvOfTheta
import Theorems.hex_4f.hex_ed.Thm_PositivityTheory_LocInh_tiedA_grMap_mem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_6b.hex_f8.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_mem_fil_zero_iff
import Theorems.hex_a4.hex_1d.Thm_GroundTheory_PAdicHodge_algebraMap_intermediateField_cp
import Theorems.hex_48.hex_60.Thm_GroundTheory_PAdicHodge_grMap_zero_algebraMap
import Theorems.hex_ea.hex_86.Thm_GroundTheory_PAdicHodge_maximalIdeal_eq_span_tBdR
import Theorems.hex_fd.hex_ca.Thm_GroundTheory_PAdicHodge_thetaAlgHom_algClToBdR


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct
open scoped Formalism.Per6
open GroundTheory.PAdicHodge
variable {l : ℕ} [Fact l.Prime]
variable {P : LocPrime l} {AI : LocAinf l P}
variable (K : IntermediateField ℚ_[l] (PadicAlgCl l))
variable [FiniteDimensional ℚ_[l] K]
namespace PositivityTheory.LocInh
theorem _root_.solution {x : Per6.BdR l}
    (hxi : x ∈ IsPerfectoidField.fil ℂ_[l] l 0)
    (hx : ∀ σ : Gal(PadicAlgCl l/K), σ • x - x ∈ IsPerfectoidField.fil ℂ_[l] l (0 + 1)) :
    ∃ k : K, x - algebraMap (Per6.BdRp l) (Per6.BdR l) (algClToBdR l k) ∈
      IsPerfectoidField.fil ℂ_[l] l (0 + 1) := by
  have hinv := tiedA_grMap_mem K ⟨x, hxi⟩ hx
  rw [cpTwistRep_invariants_zero K] at hinv
  obtain ⟨k, hk⟩ := hinv
  refine ⟨k, ?_⟩
  have hk0 : algebraMap (Per6.BdRp l) (Per6.BdR l) (algClToBdR l k) ∈
      IsPerfectoidField.fil ℂ_[l] l 0 :=
    (IsPerfectoidField.mem_fil_zero_iff ℂ_[l] l).2 ⟨_, rfl⟩
  have hgr0 := grMap_zero_algebraMap (algClToBdR l k) hk0
  rw [thetaAlgHom_algClToBdR] at hgr0
  have hgr : IsPerfectoidField.grMap maximalIdeal_eq_span_tBdR 0
      ((⟨x, hxi⟩ : IsPerfectoidField.fil ℂ_[l] l 0) - ⟨_, hk0⟩) = 0 := by
    rw [map_sub, hgr0, ← hk, Algebra.linearMap_apply, algebraMap_intermediateField_cp, sub_self]
  exact (IsPerfectoidField.grMap_eq_zero_iff maximalIdeal_eq_span_tBdR _).1 hgr
end PositivityTheory.LocInh
