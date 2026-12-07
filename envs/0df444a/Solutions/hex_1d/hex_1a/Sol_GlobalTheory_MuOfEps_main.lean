-- Prove2me | solution 1 for GlobalTheory.MuOfEps.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:40:55.451629+00:00
-- url     : https://prove2.me/submissions/95b13834-a3e6-4359-a72a-be615d8da38b

import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_f8.hex_36.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormLeOneOfMemOL
import Definitions.hex_d4.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTeichmullerTiltMinusOnePowDivEnvelope
import Definitions.hex_69.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WittVectorDvdOfSaturatedIdealStatement
import Definitions.hex_a6.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EpsilonSubOneDvdAinfCoeffZeroOfThetaVanishingStatement
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b3.hex_24.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisLoc
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_bf.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichmullerSubOneAinfPropertiesCompatibleRoots
import Theorems.hex_c5.hex_09.Thm_GlobalTheory_MuOfEps_root_eq
import Theorems.hex_52.hex_c0.Thm_GlobalTheory_MuOfEps_coeff_zero_muOf
import Theorems.hex_b8.hex_3b.Thm_GlobalTheory_MuOfEps_theta_muOf
import Theorems.hex_dc.hex_ef.Thm_GlobalTheory_MuOfEps_isEps_mem
import Theorems.hex_cb.hex_3a.Thm_GlobalTheory_MuOfEps_ne_one
import Theorems.hex_bb.hex_b6.Thm_GlobalTheory_MuOfEps_muOf_dvd
import Theorems.hex_b6.hex_21.Thm_GlobalTheory_MuOfEps_exists_isEps
import Theorems.hex_d7.hex_40.Thm_P2M_GlobalTheory_MuOfEps_units__A_ce03be590b5d
import Theorems.hex_29.hex_a8.Thm_Formalism_BasicNotions_HNeZero_ne_one
import Theorems.hex_6d.hex_3f.Thm_GlobalTheory_CrisLoc_unit_of_root
import Theorems.hex_e7.hex_22.Thm_GlobalTheory_MemLoc_BdRField_exists_isEps
import Theorems.hex_48.hex_b5.Thm_GlobalTheory_MemLoc_CrisMap_exists_isEps
import Theorems.hex_30.hex_ec.Thm_GlobalTheory_MemLoc_CrisUnique_exists_isEps
import Theorems.hex_a0.hex_4c.Thm_GlobalTheory_MemLoc_Model_exists_isEps
import Theorems.hex_a0.hex_18.Thm_GlobalTheory_MemLoc_SecUniq_root_eq
import Theorems.hex_13.hex_1c.Thm_GlobalTheory_MemLoc_ker_theta_eq_span_xi
import Theorems.hex_85.hex_af.Thm_UnitOfRootAlt_Bridge_CrisLoc_unit_of_root


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.MuOfEps
variable {l : ℕ} [hl : Fact l.Prime]
namespace GlobalTheory.MuOfEps
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime], (∃ ε : OCb l, IsEps ε) ∧ ∀ ε δ : OCb l, IsEps ε → δ ^ l = ε → (∃ ξ : Ainf l, Ideal.span {ξ} = RingHom.ker (Per.θ l) ∧ muOf ε = ξ * muOf δ) ∧ WittVector.frobenius (muOf δ) = muOf ε ∧ Per.θ l (muOf δ) ≠ 0 ∧ IsUnit (acrisToBcris l (ainfToAcris l (muOf ε))) ∧ IsUnit (inclW l (muOf ε)) ∧ (∀ g : GQ l, ∃ u : (Ainf l)ˣ, Per.σA g (muOf ε) = u * muOf ε) ∧ ∀ x : OCb l, x.untilt = 1 → muOf ε ∣ muOf x := by
  intro l _
  refine ⟨exists_isEps l, fun ε δ hε hδ => ?_⟩
  have hr := root_eq hδ
  have hE := isEps_mem hε
  refine ⟨⟨GlobalTheory.MemLoc.xi ε, (GlobalTheory.MemLoc.ker_theta_eq_span_xi hE).symm, ?_⟩, ?_, ?_, ?_, ?_, units_σA hε,
    fun x hx => muOf_dvd hε hx⟩
  · rw [GlobalTheory.MemLoc.xi, ← hr, muOf, muOf, geom_sum_mul, ← map_pow, hδ]
  · rw [muOf, muOf, map_sub, map_one, WittVector.frobenius_eq_map_frobenius, WittVector.map_teichmuller,
      frobenius_def, hδ]
  · rw [theta_muOf, sub_ne_zero]
    obtain ⟨-, δ', hδ', hδ'1⟩ := hε
    rwa [root_eq hδ', ← hr] at hδ'1
  · exact GlobalTheory.CrisLoc.unit_of_root l ε hε.1 (ne_one hε)
  · refine WittVector.isUnit_of_coeff_zero_ne_zero _ fun h => ?_
    have h0 : (muOf ε).coeff 0 = 0 :=
      IsFractionRing.injective (OCb l) (Cb l) (h.trans (map_zero _).symm)
    rw [coeff_zero_muOf] at h0
    exact ne_one hε (sub_eq_zero.1 h0)
end GlobalTheory.MuOfEps
