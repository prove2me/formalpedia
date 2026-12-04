-- Prove2me | solution 1 for GlobalTheory.HeisThetaF.sndA_mul_idem
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T16:55:36.115337+00:00
-- url     : https://prove2.me/submissions/fc129fcc-54a1-480e-b79e-bfb326e1562b

import Mathlib
import Definitions.hex_ad.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfPartFPlaceIdem
import Definitions.hex_68.hex_e8.Def_GroundTheory_GlobalFields_TateThesis_NoSmallSubgroups
import Definitions.hex_e1.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFunctionHeisenbergInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
noncomputable section
open GlobalTheory GlobalTheory.HeisThetaF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem solution (a : AF F) : sndA F (pairA F 0 1 * a) = sndA F a := by
  rw [map_mul]
  have h1 : sndA F (pairA F 0 1) = 1 := rfl
  rw [h1, one_mul]
