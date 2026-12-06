-- Prove2me | solution 1 for GlobalTheory.T.eq_zero_of_plane_derivative_vanishing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:03:52.074906+00:00
-- url     : https://prove2.me/submissions/6d3faddc-d992-4667-bca6-06c17027bc11

import Mathlib
import Definitions.hex_ca.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfPlaneDerivativeVanishing
import Mathlib
import Definitions.hex_b9.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordinatesInsertZero
import Definitions.hex_03.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfPlaneDerivativeVanishingStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_4b.hex_61.Thm_GlobalTheory_ThK_PlaneEv_eq_zero_of_dH_plane_of_ins0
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
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (n d d₁ : ℕ) (hd : d = d₁ + 2) (f₀ : SInf F (Fin n × Fin d)),
    (∀ γ : Fin n × Fin d → mixedEmbedding.mixedSpace F, IsPl hd γ →
      ∃ β : Fin n × Fin d → mixedEmbedding.mixedSpace F, IsPl hd β ∧ ∃ c : ℂ, ∀ x, dH γ 0 ⇑f₀ x = c * dH 0 β ⇑f₀ x) →
    (∀ x₁, f₀ (ins0 hd x₁) = 0) → f₀ = 0 := by
  first | exact @GlobalTheory.ThK.PlaneEv.eq_zero_of_dH_plane_of_ins0 | exact GlobalTheory.ThK.PlaneEv.eq_zero_of_dH_plane_of_ins0 | (intros; apply GlobalTheory.ThK.PlaneEv.eq_zero_of_dH_plane_of_ins0 <;> assumption)
end _root_.GlobalTheory.T
