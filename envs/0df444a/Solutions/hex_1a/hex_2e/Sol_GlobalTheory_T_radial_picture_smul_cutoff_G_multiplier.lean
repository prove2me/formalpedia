-- Prove2me | solution 1 for GlobalTheory.T.radial_picture_smul_cutoff_G_multiplier
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:42:25.585188+00:00
-- url     : https://prove2.me/submissions/c9c93022-adef-4a18-8aa2-c9a5597340f6

import Mathlib
import Definitions.hex_b6.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RadialPictureSmulCutoffGMultiplier
import Definitions.hex_d2.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_Jets_BasicLiftAll
import Definitions.hex_bc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RadialPictureSmulCutoffGMultiplierStatement
import Theorems.hex_2c.hex_5a.Thm_GlobalTheory_HatNF_radial_mulG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
set_option maxHeartbeats 1000000
theorem solution : ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par) (Bs : B.RealPlaceData P.k P.r Wp Wq), ∀ (φ : ℝ → ℝ) (f : B.Mat P.k P.r → (Wq →L[ℂ] Wp)), (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → LE.SmoothLog φ ∧ (KB.CptCoef Bs f → KB.CptCoef Bs (mulG Bs φ f))) ∧ ∀ (W : ℕ → Module.End ℂ (Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π')) (Φ : Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π'), IsMulG P Bs φ W → Top.IsRadOf P Bs Φ f → Top.IsRadOf P Bs (W 0 Φ) (mulG Bs φ f) := by
  first | exact @GlobalTheory.HatNF.radial_mulG | exact GlobalTheory.HatNF.radial_mulG | (intros; apply GlobalTheory.HatNF.radial_mulG <;> assumption)
