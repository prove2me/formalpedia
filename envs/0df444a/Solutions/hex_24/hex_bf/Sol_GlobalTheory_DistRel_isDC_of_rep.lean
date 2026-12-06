-- Prove2me | solution 1 for GlobalTheory.DistRel.isDC_of_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:37:48.382477+00:00
-- url     : https://prove2.me/submissions/2392f408-8464-4427-b2e4-8aaac354fe90

import Mathlib
import Definitions.hex_e7.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIsScalar
import Definitions.hex_bf.hex_50.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VacuumVectorDropAuxiliaryPlaces
import Definitions.hex_f0.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulAddOneSubInverse
import Definitions.hex_ba.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardInversePrimeRepsIntegralRightMulHecke
import Definitions.hex_d6.hex_67.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaVacuumHeckeIdentitySplitPlace
import Definitions.hex_8b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumHeckeIndicatorIntegralEqPrimitiveStatement
import Definitions.hex_d7.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlaceChartFiniteAdeleTensorLevelsStatement
import Definitions.hex_b1.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumUniversalDeterminantDatumCoeffEqPrimitiveStatement
import Definitions.hex_35.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ArtinMapSplitPlaceUniformiserEqFrobeniusInvStatement
import Definitions.hex_89.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModulusUnramifiedCharDetHeckeDoubleCosetSplitStatement
import Definitions.hex_fb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryGroupCharacterOfHeckeChar
import Definitions.hex_d4.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergCombinationCommFockPolynomialVectors
import Definitions.hex_8a.hex_07.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VacuumVectorDropAuxiliaryPlacesStatement
import Definitions.hex_33.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvNatPowRpowNegHalfEvenEqPow
import Definitions.hex_87.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDetRootOfDetAt
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_4f.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffHeckePolyOfComplex
import Definitions.hex_36.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjPlNeOfSplit
import Definitions.hex_cd.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChosenPlacesAdmissibleGoodSetup
import Definitions.hex_2b.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleConjugatePairPlacesEqSelfOfGoodCharsStatement
import Definitions.hex_c2.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UniversalCharSpreadCommutesWithRestrictionStatement
import Definitions.hex_c1.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnivCharWithUnivChar
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_5b.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UniversalTwistedSeriesDistributionOfCompatibilit
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_de.hex_a0.Thm_GlobalTheory_ChoiceAdm_cnj_coe
import Theorems.hex_c1.hex_e0.Thm_GlobalTheory_ChoiceAdm_isConjPl_of_lev
import Theorems.hex_41.hex_4c.Thm_GlobalTheory_ChoiceAdm_star_eq_conj
import Theorems.hex_4b.hex_7b.Thm_GlobalTheory_HeckeParts_isDC_of_splits
import Theorems.hex_d8.hex_88.Thm_GlobalTheory_NormSum_AdLattice_star_eq_conj
import Theorems.hex_fa.hex_31.Thm_GlobalTheory_SplitIdem_star_eq_conj
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix GlobalTheory.ExportSeries
open Formalism.L2.NTheta (IsIdemAt IsHeckeElt)
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.SeriesTie
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.DistRel
open Classical
variable {D : D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
namespace GlobalTheory.DistRel
theorem _root_.solution {ρ : Setup X} (hρ : ρ.Good) {i : X.Tw} (j : Fin D.R.m) (b : Bool) {k : ℕ} {P : Pl D.host.E}
    (hk : Formalism.MainNotions.IntegralHeckeForms.HkIdx i k P) {e : AE D} (he : IsIdemAt e P) {α : GA D (Links.Wc D j)} {R : Finset (GA D (Links.Wc D j))}
    (hαs : SuppAt e (Links.Wc D j) α) (hR : ∀ γ ∈ R, SuppAt e (Links.Wc D j) γ)
    (hc : Mult.IsCosetRep (Links.Wc D j) (Mult.locPart (Links.Wc D j) (KsphC (Links.Wc D j) ∅) e) α R) :
    Bridge.IsDC (ρ.levK i j b) α R ∧ (1 : GA D (Links.Wc D j)) ∈ Mult.locPart (Links.Wc D j) (KsphC (Links.Wc D j) ∅) e := by
  have hoff : GlobalTheory.HeckeParts.OffLevel (V := Links.Wc D j) (Lev.flag1L (ρ.B i j b).G.levT) 1 P := by
    refine ⟨?_, ?_, ?_⟩
    · intro hP
      obtain ⟨x, hx, hy⟩ := hk.2.2.1
      refine hy (GlobalTheory.ChoiceAdm.cnj D x) rfl ?_
      rw [← hP]
      exact Ideal.subset_span ⟨x, hx, by
        change ((GlobalTheory.ChoiceAdm.cnj D x : 𝓞 D.host.E) : D.host.E) = star (x : D.host.E)
        rw [GlobalTheory.ChoiceAdm.cnj_coe, GlobalTheory.ChoiceAdm.star_eq_conj]⟩
    · rw [Nat.cast_one]
      exact fun h1 => P.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
    · rintro PP (hPP | hPP)
      · have hS : PP ∈ X.S0 i := by
          obtain ⟨k', hk'⟩ := hρ.Pg i j b PP hPP
          exact Finset.mem_coe.1 (X.placesOver_subset_exceptional i k' hk')
        exact ⟨fun e => hk.2.2.2 (e ▸ hS), fun hc => hk.2.2.2 (hρ.goodSetup_badPlaces_conj i PP hS P (GlobalTheory.ChoiceAdm.isConjPl_of_lev hc))⟩
      · exact absurd hPP (Finset.notMem_empty _)
  obtain ⟨Lp, hLp, -, hs, hK⟩ := GlobalTheory.HeckeParts.loc_package (hρ.latT i j b) hoff he
  exact ⟨GlobalTheory.HeckeParts.isDC_of_splits hs GlobalTheory.HeckeParts.levG_le_flag ((hLp α).2 hαs) (fun a ha => (hLp a).2 (hR a ha)) hK
    (fun γ hγ => (hc.1 γ hγ).2) hc.2, (hK 1).2 ⟨one_mem _, one_mem _⟩⟩
end GlobalTheory.DistRel
