-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DampedZetaMajorant.Iter.weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:31:47.629495+00:00
-- url     : https://prove2.me/submissions/84437baa-aef3-451e-ab73-b034f2415428

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_60.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Th
import Definitions.hex_5f.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZetaIntegrandEqIteratedIntegral
import Theorems.hex_39.hex_46.Thm_GlobalTheory_CompanionTheory_DampedZetaMajorant_Iter_mp_add
import Theorems.hex_7c.hex_0d.Thm_GlobalTheory_CompanionTheory_DampedZetaMajorant_Iter_mp_mul
import Theorems.hex_de.hex_d5.Thm_GlobalTheory_CompanionTheory_DampedZetaMajorant_Iter_mp_inv
import Theorems.hex_c1.hex_a3.Thm_GlobalTheory_CompanionTheory_DampedZetaMajorant_Iter_mp_det_hI

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.DampedZetaMajorant
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DampedZetaMajorant GlobalTheory.CompanionTheory.DampedZetaMajorant.Iter
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
omit [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.DampedZetaMajorant.Iter
theorem _root_.solution (p : Fˣ × Fˣ × GL (Fin 2) F) (hp : p.2.2 ∈ K2 F) (t : Fˣ) (s : ℂ) :
    ((wR p : ℝ) : ℂ) * mp (t * GeneralLinearGroup.det (hI p)) (s + 1 / 2) * mp t⁻¹ (s - 1 / 2) =
      mp (GeneralLinearGroup.det (hI p)) (1 / 2) * mp t 1 * mp p.1 (s - 1) * mp p.2.1 (2 * s) := by
  have hw : ((wR p : ℝ) : ℂ) = mp p.1 (-1) := by
    rw [wR, mp, Complex.cpow_neg_one]
    push_cast
    rfl
  have ea : mp p.1 (1 / 2) * mp p.1 (s - 1) = mp p.1 (-1) * mp p.1 (s + 1 / 2) := by
    rw [← mp_add, ← mp_add]; congr 1; ring
  have eb : mp p.2.1 (2 * (1 / 2)) * mp p.2.1 (2 * s) = mp p.2.1 (2 * (s + 1 / 2)) := by
    rw [← mp_add]; congr 1; ring
  have et : mp t (s + 1 / 2) * mp t (-(s - 1 / 2)) = mp t 1 := by
    rw [← mp_add]; congr 1; ring
  rw [hw, mp_mul, mp_inv, mp_det_hI p hp, mp_det_hI p hp, ← eb, ← et]
  linear_combination (-(mp p.2.1 (2 * (1 / 2)) * mp p.2.1 (2 * s) * mp t (s + 1 / 2) * mp t (-(s - 1 / 2)))) * ea
end GlobalTheory.CompanionTheory.DampedZetaMajorant.Iter
