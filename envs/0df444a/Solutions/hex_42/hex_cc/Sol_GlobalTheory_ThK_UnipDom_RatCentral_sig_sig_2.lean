-- Prove2me | solution 2 for GlobalTheory.ThK.UnipDom.RatCentral.sig_sig
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T12:08:06.595126+00:00
-- url     : https://prove2.me/submissions/fc6a6df6-86a7-45aa-ad15-780f94b6c032

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_61.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalCentralUnipotentTranslate
import Theorems.hex_fa.hex_57.Thm_PositivityTheory_ThKG_Tow_Pln_sigma_sigma
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.UnipDom
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.UnipDom GlobalTheory.ThK.UnipDom.RatCentral
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem _root_.solution {σ : E →ₐ[F] E} (h : IsCMExt F E σ) (x : E) : σ (σ x) = x := by
  first
  | exact (PositivityTheory.ThKG.Tow.Pln.sigma_sigma h x)
  | (intros; exact (PositivityTheory.ThKG.Tow.Pln.sigma_sigma h x))
  | (apply PositivityTheory.ThKG.Tow.Pln.sigma_sigma <;> first | assumption | infer_instance)
