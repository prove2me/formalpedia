-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSUnfold.measurable_pt_full
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:04:19.337179+00:00
-- url     : https://prove2.me/submissions/b74fcb46-208d-44c8-8dcf-389758983229

import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_96.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnfoldingMirabolicCosetsStatement
import Theorems.hex_de.hex_63.Thm_GlobalTheory_CompanionTheory_RSUnfold_continuous_pt
import Theorems.hex_82.hex_c9.Thm_GlobalTheory_CompanionTheory_RSUnfold_measurable_wt
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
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
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
open scoped Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSUnfold
namespace GlobalTheory.CompanionTheory.RSUnfold
theorem _root_.solution {F : G2 → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun q : ((KA × Jd) × Jd) × 𝔸[ℚ] => F (pt q.2 q.1.2 q.1.1.2 q.1.1.1.1) * wt q.1.2 := by
  have h : Continuous fun q : ((KA × Jd) × Jd) × 𝔸[ℚ] => pt q.2 q.1.2 q.1.1.2 q.1.1.1.1 :=
    continuous_pt continuous_snd continuous_fst.snd continuous_fst.fst.snd
      (continuous_subtype_val.comp continuous_fst.fst.fst)
  exact (hF.comp h.measurable).mul (measurable_wt.comp (measurable_fst.snd))
end GlobalTheory.CompanionTheory.RSUnfold
