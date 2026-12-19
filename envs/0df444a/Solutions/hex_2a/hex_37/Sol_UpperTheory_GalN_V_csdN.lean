-- Prove2me | solution 1 for UpperTheory.GalN.V.csdN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T17:40:37.66136+00:00
-- url     : https://prove2.me/submissions/87e606af-08cd-4d18-8ccc-24600e3db194

import Definitions.hex_1b.hex_1d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_IsAutomorphicOverImagQuad
import Definitions.hex_a9.hex_d6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_CharpolyConjugation_Wold
import Definitions.hex_d5.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SemisimpleLevels_CountRankThree
import Definitions.hex_b8.hex_3f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_UpperTriangularPlaces_SafeUGap
import Definitions.hex_2f.hex_dc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AdTransfer
import Definitions.hex_c7.hex_ef.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_BaseChangeUnits_CentralResidueGroups_UnderCPl
import Definitions.hex_ad.hex_39.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_AdmissibleRankThreeStrengthen
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_52.hex_38.Thm_GlobalTheory_ContraPair_dualIsConjBy_one
import Theorems.hex_bb.hex_dd.Thm_GlobalTheory_GalOfCusp_compNorm_quadChar
import Theorems.hex_36.hex_9a.Thm_GlobalTheory_GalOfCusp_quadChar_locInf
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_83.hex_53.Thm_UpperTheory_GalN_V_L_wold


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.Bc
open UpperTheory UpperTheory.GalN UpperTheory.GalN.V
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] {l : ℕ} [Fact l.Prime] {n : ℕ}
namespace UpperTheory.GalN.V
theorem _root_.solution [IsCMField F] [IsAlgClosure F Ω] (P : Hypotheses₂) (hn : 1 ≤ n) {ι : Qbar l ≃+* ℂ} {r : G F Ω →* GL (Fin n) (Qbar l)}
    (h : IsAutCsd ι r) : IsAutCsdN ι r := by
  refine ⟨h, fun hc => ?_⟩
  obtain ⟨π, hreg, hd, ha⟩ := h
  refine L.wold P F Ω l ι n hn r π hc hreg ⟨quadChar F ^ n, fun v => ?_, ?_⟩ ha
  · have e : (quadChar F ^ n).locInf v (-1) = (quadChar F).locInf v (-1) ^ n := rfl
    rw [e, quadChar_locInf]
  · rw [map_pow, compNorm_quadChar, one_pow]
    exact (GlobalTheory.ContraPair.dualIsConjBy_one π).2 hd
end UpperTheory.GalN.V
