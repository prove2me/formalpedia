-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LFCoords.modulus_unif_zpow_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:13:14.028487+00:00
-- url     : https://prove2.me/submissions/b776333e-4613-42e6-ba5a-dee5102c9c4d

import Mathlib
import Definitions.hex_10.hex_91.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_GTorus
import Definitions.hex_98.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaCoordinatesBoundedRegion
import Theorems.hex_c8.hex_90.Thm_GlobalTheory_CompanionTheory_LFCoords_modulus_unif_zpow
import Theorems.hex_c1.hex_07.Thm_GroundTheory_LocalField_modulus_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFCoords
open Ad3
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.LFCoords
theorem _root_.solution (m : ℤ) :
    (modulus (((unifUnit F ^ m)⁻¹ : Fˣ) : F) : ℝ) = (residueCard F : ℝ) ^ m := by
  rw [Units.val_inv_eq_inv_val, modulus_inv, NNReal.coe_inv, modulus_unif_zpow, _root_.zpow_neg, inv_inv]
end GlobalTheory.CompanionTheory.LFCoords
