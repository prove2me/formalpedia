-- Prove2me | solution 1 for GlobalTheory.HTW.Rec.wordBase_of_jumpIn
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:14:58.602806+00:00
-- url     : https://prove2.me/submissions/e131ce73-d72f-48b8-aeed-00367ffd2e82

import Definitions.hex_39.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NotDvdCondN
import Definitions.hex_f5.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EmbeddingMapsIntoGoodExtension
import Definitions.hex_5c.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitsOfConjugatesMem
import Definitions.hex_28.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalFieldDegreeEqRamificationMulInertiaStatement
import Definitions.hex_49.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PlaceCompletionLeMaxUnramifiedAway2qdStatement
import Definitions.hex_3e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeInSumTwistedDualsFitsWordStatement
import Definitions.hex_73.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeTwistedDualFitsWordFewSmallJumpsStatement
import Definitions.hex_9f.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualSizeWordParametersNumbersStatement
import Definitions.hex_4e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WachFunctorLettersInverseFrobeniusOrbitStatement
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_51.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WordConditionsAtPlaceOfFrobeniusOrbit
import Theorems.hex_e5.hex_03.Thm_GlobalTheory_T_lattice_in_sum_twisted_duals_fits_word
import Theorems.hex_5e.hex_46.Thm_GlobalTheory_T_lattice_twisted_dual_fits_word_few_small_jumps
import Theorems.hex_7c.hex_7c.Thm_GlobalTheory_T_localFieldDegree_eq_ramification_mul_inertia
import Theorems.hex_03.hex_64.Thm_GlobalTheory_T_placeCompletion_le_maxUnramified_away_2qd
import Theorems.hex_37.hex_96.Thm_GlobalTheory_T_wachFunctor_letters_inverseFrobenius_orbit
import Theorems.hex_e1.hex_1d.Thm_GlobalTheory_T_wordNum_recWord
import Theorems.hex_ff.hex_bd.Thm_GlobalTheory_good_conjugates_mem
import Theorems.hex_28.hex_3d.Thm_GlobalTheory_splits_of_conjugates_mem
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.HTW GlobalTheory.HTW.Rec Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.FrobeniusOrbits
open GlobalTheory GlobalTheory.HTW GlobalTheory.HTW.Rec
theorem solution : ∀ {D : D7} (L : SizeData₂ D) (C₀ : ℝ) (HW : HWOf D.loc) (i : D.nd.Loc) (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i)) (C : Enl D i w hw) (hG : Good (D.nbr i w hw).Kw 1 C.LL) r ρ π (ε : ℤˣ) (κ : D.host.E →+* ↥C.LL.1), Roomy L C₀ → Formalism.MainNotions.LocalSituation.adm7 D → D.nd.l i ∉ D.host.small → D.nd.l i ≠ D.host.q → D.nd.l i ≠ D.host.d → JumpIn (D.loc (D.nd.l i)) (K := (D.nbr i w hw).Kw) D (liftIdx D i) ε (Br.cEw D.nbr i w hw) κ (fun x => C.loc (rDuO D.nd i r x)) (C.loc (T2O D.nd i ρ π)) → ∃ g, IsOrbit g (DV.frobG D (D.nd.l i))⁻¹ ∧ C.WordBase r ρ π L HW hG (recWord L (liftIdx D i) ε g) := by
  intro D L C₀ HW i w hw C hG r ρ π ε κ hR hA h2 hq hd hI
  have hU : (D.nbr i w hw).Kw.1 ≤ MaximalUnramifiedExtension (D.nd.l i) :=
    GlobalTheory.T.placeCompletion_le_maxUnramified_away_2qd D.nbr i w hw h2 hq hd
  have hF : Formalism.MainNotions.LocalSituation.fontCore ((D.loc (D.nd.l i)).PD (D.nbr i w hw).Kw) := hA _ _
  obtain ⟨g, hg, hread⟩ := GlobalTheory.T.wachFunctor_letters_inverseFrobenius_orbit D (D.loc (D.nd.l i)) (D.nbr i w hw).Kw C.LL
    ((HW (D.nd.l i)).W (D.nbr i w hw).Kw 1 C.LL hG) (Br.cEw D.nbr i w hw) κ h2 hq hd
    (D.nbr i w hw).j_dense hU
  refine ⟨g, hg, GlobalTheory.T.localFieldDegree_eq_ramification_mul_inertia D.nbr i w hw, ?_, GlobalTheory.T.wordNum_recWord L C₀ (liftIdx D i) ε g _ hR hg⟩
  exact
    { unram := hU
      split := fun ft => GlobalTheory.splits_of_conjugates_mem _ _ _
        (GlobalTheory.good_conjugates_mem _ _ _ 1 hG) ft
      t1 := GlobalTheory.T.lattice_in_sum_twisted_duals_fits_word L C₀ (liftIdx D i) ε (D.loc (D.nd.l i)) (D.nbr i w hw).Kw C.LL
        ((HW (D.nd.l i)).W (D.nbr i w hw).Kw 1 C.LL hG) (Br.cEw D.nbr i w hw) κ _ _ g hR hF hI hread
      t2 := GlobalTheory.T.lattice_twisted_dual_fits_word_few_small_jumps L C₀ (liftIdx D i) ε (D.loc (D.nd.l i)) (D.nbr i w hw).Kw C.LL
        ((HW (D.nd.l i)).W (D.nbr i w hw).Kw 1 C.LL hG) (Br.cEw D.nbr i w hw) κ _ _ g hR hF hU hI hread }
