-- Prove2me | solution 2 for GlobalTheory.ThetaKInv.cA_eq_sigR
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:19:00.066294+00:00
-- url     : https://prove2.me/submissions/1719c6f8-f4a8-4830-b139-affcbe6f502e

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_26.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicUnitaryLocallyCompactHausdorff
import Definitions.hex_16.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdelicUnitaryGroupStabilisersUnimodular
import Definitions.hex_7d.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralCompactInvariant
import Theorems.hex_65.hex_d5.Thm_GlobalTheory_ImaginaryModulus_cA_eq_sigR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.ThetaKInv
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem _root_.solution (σ : E →ₐ[F] E) (x : AE F E) : cA σ x = sigR (AF F) σ x := by
  first
  | exact (GlobalTheory.ImaginaryModulus.cA_eq_sigR σ x)
  | (intros; exact (GlobalTheory.ImaginaryModulus.cA_eq_sigR σ x))
  | (apply GlobalTheory.ImaginaryModulus.cA_eq_sigR <;> first | assumption | infer_instance)
