-- Prove2me | solution 1 for GlobalTheory.T.heisenberg_derivative_extension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:58:42.006825+00:00
-- url     : https://prove2.me/submissions/fbec4d23-7f0b-4da4-bd1b-11370aca7c88

import Mathlib
import Definitions.hex_c1.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergDerivativeExtension
import Mathlib
import Definitions.hex_b9.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordinatesInsertZero
import Definitions.hex_22.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergDerivativeExtensionStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_68.hex_d3.Thm_GlobalTheory_ThK_PlaneEv_ei_dH
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.PlaneEv
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (n d d₁ : ℕ) (hd : d = d₁ + 2) (a b : Fin n × Fin d₁ → mixedEmbedding.mixedSpace F)
    (f g : SInf F (Fin n × Fin d)), ⇑g = dH (ins0 hd a) (ins0 hd b) ⇑f → ⇑(ei F hd g) = dH a b ⇑(ei F hd f) := by
  first | exact @GlobalTheory.ThK.PlaneEv.ei_dH | exact GlobalTheory.ThK.PlaneEv.ei_dH | (intros; apply GlobalTheory.ThK.PlaneEv.ei_dH <;> assumption)
end _root_.GlobalTheory.T
