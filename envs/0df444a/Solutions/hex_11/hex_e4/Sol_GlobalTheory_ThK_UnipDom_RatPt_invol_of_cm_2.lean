-- Prove2me | solution 2 for GlobalTheory.ThK.UnipDom.RatPt.invol_of_cm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T12:09:09.481826+00:00
-- url     : https://prove2.me/submissions/4c16f2b5-e364-4552-8d13-657b2bdef73a

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_d5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalUnipotentCoordinateSurjective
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
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.UnipDom GlobalTheory.ThK.UnipDom.RatPt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation "fm" => GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.form
theorem _root_.solution {σ : E →ₐ[F] E} (h : IsCMExt F E σ) (e : E) : σ (σ e) = e := by
  first
  | exact (PositivityTheory.ThKG.Tow.Pln.sigma_sigma h e)
  | (intros; exact (PositivityTheory.ThKG.Tow.Pln.sigma_sigma h e))
  | (apply PositivityTheory.ThKG.Tow.Pln.sigma_sigma <;> first | assumption | infer_instance)
