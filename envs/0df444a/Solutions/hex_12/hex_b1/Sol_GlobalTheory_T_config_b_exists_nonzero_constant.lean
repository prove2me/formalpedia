-- Prove2me | solution 1 for GlobalTheory.T.config_b_exists_nonzero_constant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T03:32:36.46806+00:00
-- url     : https://prove2.me/submissions/47f1978d-c9d8-4468-8b64-2685ea65e9e2

import Mathlib
import Definitions.hex_80.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBExistsNonzeroConstant
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_dc.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBExistsNonzeroConstantStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_f4.hex_6d.Thm_GlobalTheory_ThKFirstV_firstV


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
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a b : ℕ) (G : Geo σ a (b + 2)) (G₁ : Geo σ a b) (H : Plane E (b + 2) b) (H' : Plane E (a + (b + 2)) (a + b)), CfgB B G G₁ H H' → ∀ e, IsEv B G.M G₁.M 1 H'.ι (iso0 a H') e → ∃ κ : ℂ, κ ≠ 0 ∧ ∀ X om om' om₁ om₁', IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' → ∀ Φ ∈ PolData B G.M, ∀ h, IntegrableOn (fun g => thetaSum F (e (om (g, h) Φ))) G.M.dom G.M.μ ∧ ∫ g in G.M.dom, thetaSum F (e (om (g, h) Φ)) ∂G.M.μ = κ * G₁.M.I om₁ (e (om (1, h) Φ)) 1 := by
  first | exact @GlobalTheory.ThKFirstV.firstV | exact GlobalTheory.ThKFirstV.firstV | (intros; apply GlobalTheory.ThKFirstV.firstV <;> assumption)
end _root_.GlobalTheory.T
