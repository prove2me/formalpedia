-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DualHol.IwMeas.measurable_dual_iwasawa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:04:35.241483+00:00
-- url     : https://prove2.me/submissions/83886971-f359-4fdb-a5b9-3bfbad8e5292

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_57.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedBoundGL2
import Definitions.hex_95.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetThreePointsEqExpansion
import Definitions.hex_cc.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableDualRankinSelbergIntegrand
import Theorems.hex_55.hex_50.Thm_GlobalTheory_CompanionTheory_DualHol_IwMeas_continuous_diag_torus_GL2
import Theorems.hex_56.hex_96.Thm_GlobalTheory_CompanionTheory_DualHol_IwMeas_continuous_tinv
import Theorems.hex_b1.hex_ad.Thm_GlobalTheory_CompanionTheory_DualHol_IwMeas_continuous_em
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
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.DualHol
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DualHol GlobalTheory.CompanionTheory.DualHol.IwMeas
namespace GlobalTheory.CompanionTheory.DualHol.IwMeas
theorem _root_.solution : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (W : GL (Fin 3) F → ℂ) (W' : GL (Fin 2) F → ℂ), Continuous W → Measurable W' → Measurable (fun p : Fˣ × Fˣ × GL (Fin 2) F => GL2LocalData.dW3 W (GL2LocalData.em (dg2 (p.1 * p.2.1) p.2.1 * p.2.2)) * GL2LocalData.dW2 W' (dg2 (p.1 * p.2.1) p.2.1 * p.2.2)) := by
  intro F _ _ _ _ _ _ W W' hW hW'
  have hΦ : Continuous (fun p : Fˣ × Fˣ × GL (Fin 2) F => (dg2 (p.1 * p.2.1) p.2.1 * p.2.2 : GL (Fin 2) F)) :=
    (continuous_diag_torus_GL2.comp
      ((continuous_fst.mul (continuous_fst.comp continuous_snd)).prodMk
        (continuous_fst.comp continuous_snd))).mul (continuous_snd.comp continuous_snd)
  have h3 : Continuous (fun g : GL (Fin 2) F => GL2LocalData.dW3 W (GL2LocalData.em g)) :=
    hW.comp (continuous_const.mul (continuous_tinv.comp continuous_em))
  have h2 : Continuous (fun g : GL (Fin 2) F => (GL2LocalData.w2 * GL2LocalData.tinv g : GL (Fin 2) F)) :=
    continuous_const.mul continuous_tinv
  have m3 := (h3.comp hΦ).measurable
  have m2 : Measurable (fun g : GL (Fin 2) F => GL2LocalData.dW2 W' g) := hW'.comp h2.measurable
  exact m3.mul (m2.comp hΦ.measurable)
end GlobalTheory.CompanionTheory.DualHol.IwMeas
