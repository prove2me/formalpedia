-- Prove2me | solution 1 for GlobalTheory.NRows.Parts.h41
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:33:20.380865+00:00
-- url     : https://prove2.me/submissions/dbff164a-ccd9-4e44-92f7-49ba8402a066

import Mathlib
import Definitions.hex_aa.hex_46.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodIdempotentFixesOfOnlySeriesOfLabelActs
import Definitions.hex_9f.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSemisimpleGaloisRepWeightsStatement
import Definitions.hex_4c.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeGaloisOfUnramifiedMatchStatement
import Definitions.hex_2d.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeGaloisRepQbarConjugateUniqueStatement
import Definitions.hex_05.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsHeckeGaloisQOfIsHeckeGaloisStatement
import Definitions.hex_47.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnramifiedMatchOfHeckeGaloisStatement
import Definitions.hex_28.hex_04.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeGaloisLocalWeightsStatement
import Definitions.hex_69.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeGaloisLocalWeightsDeRhamStatement
import Definitions.hex_02.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedMuPartInBaseChangeStatement
import Definitions.hex_0a.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RowParamOfThetaLiftBaseChangeStatement
import Definitions.hex_d5.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PartsGiveDimension
import Theorems.hex_dd.hex_45.Thm_GlobalTheory_NRows_Parts_lgc
import Theorems.hex_59.hex_bd.Thm_Formalism_DivisionValues_GluingInclusion_lg
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_96.hex_75.Thm_GlobalTheory_T_exists_semisimple_galois_rep_weights
import Theorems.hex_ee.hex_52.Thm_GlobalTheory_T_hecke_galois_local_weights
import Theorems.hex_5c.hex_22.Thm_GlobalTheory_T_hecke_galois_local_weights_de_rham
import Theorems.hex_93.hex_1c.Thm_GlobalTheory_T_hecke_galois_of_unramified_match
import Theorems.hex_7a.hex_73.Thm_GlobalTheory_T_unramified_match_of_hecke_galois
import Theorems.hex_c1.hex_0b.Thm_P2M_GlobalTheory_T_isHeckeGaloisQ_of_isHeckeGalois__33f234ee3d6a
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial
open GlobalTheory GlobalTheory.NRows GlobalTheory.NRows.Parts
namespace GlobalTheory.NRows.Parts
theorem _root_.solution (D : D7) (a : SumRepresentations.AdmAt D) : SumRepresentations.ReducedFamilyProposition D := by
  obtain ⟨⟨t0, hO, a1, a2, a3, a4, a5⟩, a7⟩ := a
  have ex : ∀ (i : D.nd.Loc) (x : D.nd.X i), ∃ ρ, SumRepresentations.At.IsHeckeGaloisQ D.nd D.naut i x ρ := fun i x => by
    obtain ⟨P, hP⟩ := D.naut.pt_surj i x
    obtain ⟨Pa, hPa⟩ := a1 i P
    obtain ⟨ρ, hc, hs, hw, -⟩ := GlobalTheory.T.exists_semisimple_galois_rep_weights D t0 a2 i P Pa hPa
    exact ⟨ρ, GlobalTheory.T.hecke_galois_of_unramified_match D i x P Pa hP hPa ρ hc hs hw⟩
  have lg := lgc D t0 a2 a5
  intro i
  refine ⟨⟨fun x => (ex i x).choose, fun x => (ex i x).choose_spec⟩, GlobalTheory.T.unramified_match_of_hecke_galois D a1 a5 ex lg i, fun r hr => ?_⟩
  have he := fun x => GlobalTheory.T.isHeckeGaloisQ_of_isHeckeGalois' D i x (r x) (hr x)
  exact ⟨(GlobalTheory.T.hecke_galois_local_weights D t0 a1 lg i r he).1, GlobalTheory.T.hecke_galois_local_weights_de_rham D t0 a1 lg i r he, (GlobalTheory.T.hecke_galois_local_weights D t0 a1 lg i r he).2⟩
end GlobalTheory.NRows.Parts
