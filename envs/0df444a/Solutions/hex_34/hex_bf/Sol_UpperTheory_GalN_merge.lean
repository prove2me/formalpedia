-- Prove2me | solution 1 for UpperTheory.GalN.merge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:16:13.48948+00:00
-- url     : https://prove2.me/submissions/93377121-6480-4f91-a4d0-858647b68ca7

import Definitions.hex_53.hex_68.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_WeightsConj
import Definitions.hex_c9.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PstAndWdAtOfIsRegAlg_127de3d2cd85db43
import Definitions.hex_62.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PowFinrankEqZeroOfIsNilpotent
import Definitions.hex_a1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RankOneUnitary
import Definitions.hex_e7.hex_fc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_OfTempered
import Theorems.hex_01.hex_34.Thm_UpperTheory_GalN_Sz_of_tempered
import Theorems.hex_a4.hex_9d.Thm_UpperTheory_GalN_IsGalU_of_old
import Theorems.hex_a2.hex_02.Thm_UpperTheory_GalN_wt_eq
import Theorems.hex_3f.hex_bb.Thm_CrisAway_Bridge_CrisLoc_CrisAwayLemmas_away
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_4e.hex_a3.Thm_Formalism_L2_Col_GFam_wt_eq
import Theorems.hex_27.hex_e5.Thm_Formalism_L2_Col_GSD_wt_eq
import Theorems.hex_4d.hex_72.Thm_Formalism_ResultantValuation_AdjugateJacobi_key
import Theorems.hex_1a.hex_ab.Thm_GlobalTheory_CuspRep_LocEx_exists_isLocComp
import Theorems.hex_74.hex_bf.Thm_GlobalTheory_CuspRep_ParLaws_isRec_locRec
import Theorems.hex_76.hex_8a.Thm_GlobalTheory_GalOfCusp_IsGalRepOf_tempered_wdOf
import Theorems.hex_3f.hex_8b.Thm_GlobalTheory_GalOfCusp_IsGalRepOf_wdOf_eq
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_b1.hex_a8.Thm_GlobalTheory_LvT_Shared_of_eq
import Theorems.hex_e8.hex_70.Thm_GlobalTheory_Published_GaloisRepOfPolarizedCuspidal_of_isCsd
import Theorems.hex_06.hex_21.Thm_GlobalTheory_nonempty_padicAlgCl_ringEquiv_complex
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_13.hex_69.Thm_UpperTheory_GalN_Ab_of_eq
import Theorems.hex_97.hex_59.Thm_UpperTheory_GalN_Aw_of_eq
import Theorems.hex_36.hex_1b.Thm_UpperTheory_GalN_CuspU_of_isCsd
import Theorems.hex_7c.hex_65.Thm_UpperTheory_Lit_Car_CQ_of_eq
import Theorems.hex_a4.hex_42.Thm_UpperTheory_Lit_Car_Cusp_of_eq
import Theorems.hex_d9.hex_95.Thm_UpperTheory_Lit_Car_RelA_of_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory UpperTheory.GalN
namespace UpperTheory.GalN
theorem _root_.solution (hF : GlobalTheory.Published.AutomorphicFormsFiniteGL) (hL : GlobalTheory.Published.LocalLanglandsGL)
    (hG : GlobalTheory.Published.GaloisRepOfPolarizedCuspidal) (hC : GlobalTheory.GalOfCusp.LocalGlobalAboveL) : CarU := by
  intro E Ω _ _ _ _ _ _ l _ ι a ha π hc hr
  obtain ⟨r, wt, HT, H⟩ := hG.of_isCsd Ω ι (by omega) hr hc
  refine ⟨r, wt, HT, .of_old H, fun P AI T w hw A h O _ _ _ Bw hj => ⟨fun _ => ?_, fun σ hσ rc hrc =>
    Ab.of_eq (hC E Ω l ι a ha π hc hr r wt HT H P AI T w hw A h O Bw hj σ hσ rc hrc)⟩⟩
  obtain ⟨σ, hσ, -⟩ := LocEx.exists_isLocComp hF E a π w
  have hrc := ParLaws.isRec_locRec hL h
  rw [hC E Ω l ι a ha π hc hr r wt HT H P AI T w hw A h O Bw hj σ hσ _ hrc]
  have key : ∀ (p : ℕ) [Fact p.Prime], ((p : ℕ) : 𝓞 E) ∉ w.asIdeal →
      Sz ((ParLaws.locRec hL h (algNorm σ)).lpTw ((wt : ℝ) / 2)) := fun p _ hp => by
    obtain ⟨ι'⟩ : Nonempty (Qbar p ≃+* ℂ) := GlobalTheory.nonempty_padicAlgCl_ringEquiv_complex p
    obtain ⟨r', wt', HT', H'⟩ := hG.of_isCsd Ω ι' (by omega) hr hc
    rw [wt_eq (by omega) (IsGalU.of_old H) (IsGalU.of_old H'), ← (H'.away w hp A h _ hrc σ hσ).wdOf_eq hp]
    exact Sz.of_tempered (H'.tempered_wdOf hp h)
  by_cases h2 : ((2 : ℕ) : 𝓞 E) ∈ w.asIdeal
  · refine key 3 fun h3 => w.isPrime.ne_top ?_
    rw [Ideal.eq_top_iff_one]
    have e : ((3 : ℕ) : 𝓞 E) - ((2 : ℕ) : 𝓞 E) = 1 := by push_cast; ring
    rw [← e]
    exact w.asIdeal.sub_mem h3 h2
  · exact key 2 h2
end UpperTheory.GalN
