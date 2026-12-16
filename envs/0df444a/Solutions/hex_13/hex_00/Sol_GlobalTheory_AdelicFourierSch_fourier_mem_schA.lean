-- Prove2me | solution 1 for GlobalTheory.AdelicFourierSch.fourier_mem_schA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:23:50.915287+00:00
-- url     : https://prove2.me/submissions/d386b959-6f69-405a-bbf7-2761421aba8f

import Mathlib
import Definitions.hex_04.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsWeilFormulas
import Definitions.hex_a4.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicPoissonSummationAnyHaar
import Definitions.hex_96.hex_06.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FourierInversion
import Definitions.hex_82.hex_30.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsAdelesHaarMeasureCovolumeOne
import Definitions.hex_b5.hex_15.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RationalVectorsAdelesFundamentalDomainMassOne
import Definitions.hex_ae.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicRapidDecayOfMemAdelicSchwartzSpace
import Definitions.hex_9f.hex_c0.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_NullOfFiniteCurve
import Definitions.hex_2c.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeylElementOperatorBijective
import Definitions.hex_8e.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordsGoodModel
import Definitions.hex_44.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerIntertwinerScalar
import Definitions.hex_a1.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicFourierMemSchwartzTotallyReal
import Theorems.hex_67.hex_21.Thm_GlobalTheory_AdelicFourierSch_fourier_mem_schA_std
import Theorems.hex_f6.hex_6e.Thm_GlobalTheory_AdelicFourierSch_dilate_mem_schA
import Theorems.hex_3d.hex_5f.Thm_GlobalTheory_AbLaw_ExtProd_exists_mul_eq
import Theorems.hex_3d.hex_51.Thm_GlobalTheory_AdeleCharTwist_exists_mul_eq
import Theorems.hex_d9.hex_fe.Thm_GlobalTheory_LatticeMinuscule_exists_mul_eq
import Theorems.hex_6f.hex_2a.Thm_GlobalTheory_StdCharFromIsStd_isCharAF
import Theorems.hex_b0.hex_41.Thm_GlobalTheory_StdCharWeilDatum_isCharAF
import Theorems.hex_b5.hex_2a.Thm_GlobalTheory_SubstIntertw_isStd_stdChar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling
open GlobalTheory.SWLit
noncomputable section
open GlobalTheory GlobalTheory.AdelicFourierSch
open Filter GlobalTheory.WeylFourier GlobalTheory.RatWeilOp GlobalTheory.WeylBij
namespace GlobalTheory.AdelicFourierSch
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → ∀ ψ : AddChar (AF F) ℂ, IsCharAF F ψ → ∀ (κ : Type) [Fintype κ] [MeasurableSpace (κ → AF F)] [BorelSpace (κ → AF F)] (μ : Measure (κ → AF F)), μ.IsAddHaarMeasure → ∀ Φ ∈ schA F κ, (fun y : κ → AF F => ∫ x, Φ x * ψ (x ⬝ᵥ y) ∂μ) ∈ schA F κ := by
  intro F _ _ hF ψ hψ κ _ _ _ μ hμ Φ hΦ
  have h0 := GlobalTheory.SubstIntertw.isStd_stdChar F
  obtain ⟨a, ha, hψa⟩ := GlobalTheory.AdeleCharTwist.exists_mul_eq F _ ψ (GlobalTheory.StdCharFromIsStd.isCharAF h0) hψ
  have h := dilate_mem_schA ha (fourier_mem_schA_std F _ h0 κ μ Φ hΦ)
  convert h using 4 with y x
  rw [hψa, dotProduct_smul, smul_eq_mul]
end GlobalTheory.AdelicFourierSch
