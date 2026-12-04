-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LatOKElem.sub_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T15:29:48.432266+00:00
-- url     : https://prove2.me/submissions/c6e7f13d-6607-44a9-a496-71ae8e85063b

import Mathlib
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_9a.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegerMemLatticeSubBound
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_56.hex_44.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_maximalIdeal_bDeRhamPlus_eq_span
import Theorems.hex_28.hex_1b.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_thetaBDeRhamPlusField_wittToBDeRhamPlus
import Theorems.hex_22.hex_41.Thm_GroundTheory_PAdicHodge_maximalIdeal_bDeRhamPlus_eq_span
import Theorems.hex_fd.hex_ca.Thm_GroundTheory_PAdicHodge_thetaAlgHom_algClToBdR
import Theorems.hex_19.hex_66.Thm_GroundTheory_PAdicHodge_thetaAlgHom_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
open Polynomial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatOKElem
variable (l : ℕ) [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.LatOKElem
theorem _root_.solution (k : ℕ) (xa : PadicAlgCl l) (a : Ainf l)
    (ha : ((theta0 l a : OC l) : ℂ_[l]) = (xa : ℂ_[l])) :
    pk l k (algClToBdR l xa) - fk l k a ∈ Ideal.span {fk l k (xi0 l)} := by
  have hξ := IsPerfectoidField.maximalIdeal_bDeRhamPlus_eq_span (K := ℂ_[l]) (ker_theta0 (l := l))
  have h1 : algClToBdR l xa - wittToBDeRhamPlus (normInteger ℂ_[l]) l a ∈
      IsLocalRing.maximalIdeal (BDeRhamPlus (normInteger ℂ_[l]) l) := by
    rw [IsPerfectoidField.maximalIdeal_bDeRhamPlus, RingHom.mem_ker, map_sub,
      IsPerfectoidField.thetaBDeRhamPlusField_wittToBDeRhamPlus, ← thetaAlgHom_apply,
      thetaAlgHom_algClToBdR, ha, sub_self]
  rw [hξ] at h1
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.1 h1
  refine Ideal.mem_span_singleton.2 ⟨pk l k r, ?_⟩
  have h2 := congrArg (pk l k) hr
  rwa [map_sub, map_mul] at h2
end GlobalTheory.CompanionTheory.LatOKElem
