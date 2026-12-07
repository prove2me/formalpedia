-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinStepC.val_of_ord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:37:42.925341+00:00
-- url     : https://prove2.me/submissions/658124aa-57a5-488c-b9dd-7a1dab76af3d

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_2b.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CongruenceSubgroupCosetDecomposition
import Theorems.hex_73.hex_1d.Thm_GroundTheory_LocalField_normalizedValuation_eq_exp_ord


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GLnLocal (integralGL mem_integralGL_iff uniformizer irreducible_uniformizer)
open ValuativeRel IsLocalRing
open scoped ValuativeRel
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinStepC
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.RankinStepC
theorem _root_.solution {ϖ : Fˣ} (h : ord (ϖ : F) = 1) : valuation F (ϖ : F) = Pv F := by
  unfold Pv
  apply (normalizedValuation_eq_iff).1
  rw [normalizedValuation_eq_exp_ord ϖ.ne_zero, h,
    normalizedValuation_uniformizer (irreducible_uniformizer F)]
end GlobalTheory.CompanionTheory.RankinStepC
