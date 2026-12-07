-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RsWhittaker.wh_continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:24:38.871571+00:00
-- url     : https://prove2.me/submissions/6284cba2-611d-4c86-b61e-a47d519f4ca0

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_43.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftWhittakerExpansion
import Theorems.hex_d3.hex_e5.Thm_GlobalTheory_CompanionTheory_RsWhittaker_continuous_unipotentGL2
import Theorems.hex_eb.hex_cc.Thm_GlobalTheory_CompanionTheory_RsWhittaker_isCompact_box
import Theorems.hex_dd.hex_7f.Thm_GlobalTheory_CompanionTheory_RsWhittaker_fundamentalSet_subset_box
import Theorems.hex_d7.hex_6e.Thm_GlobalTheory_CompanionTheory_RsWhittaker_continuous_setIntegral_of_compact
import Theorems.hex_1b.hex_07.Thm_GroundTheory_Automorphic_GodementSectionLocal_isCompact_box
import Theorems.hex_65.hex_5c.Thm_GroundTheory_Automorphic_Measures_isCompact_box
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_d4.hex_46.Thm_GroundTheory_Automorphic_Spherical_Bdd_neg
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_a6.hex_df.Thm_GroundTheory_Global_continuous_adelicChar
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt)
open GroundTheory.Automorphic.GL2Classical
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RsWhittaker
open Ad3 Ad3.R
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
namespace GlobalTheory.CompanionTheory.RsWhittaker
theorem _root_.solution {φ : G2 → ℂ} (hφ : Continuous φ) : Continuous (Wh φ) := by
  have hHc : Continuous (fun p : G2 × 𝔸[ℚ] => φ (uni2 p.2 * p.1) * (adelicChar ℚ (-p.2) : ℂ)) := by
    refine (hφ.comp ((continuous_unipotentGL2.comp continuous_snd).mul continuous_fst)).mul ?_
    exact continuous_induced_dom.comp ((continuous_adelicChar (K := ℚ)).comp continuous_snd.neg)
  exact continuous_setIntegral_of_compact (adeleMeasure ℚ) hHc isCompact_box fundamentalSet_subset_box
end GlobalTheory.CompanionTheory.RsWhittaker
