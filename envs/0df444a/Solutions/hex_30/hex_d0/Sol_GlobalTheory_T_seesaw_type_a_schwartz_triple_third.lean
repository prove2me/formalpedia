-- Prove2me | solution 1 for GlobalTheory.T.seesaw_type_a_schwartz_triple_third
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:20:49.977749+00:00
-- url     : https://prove2.me/submissions/d6a705f7-4dc6-48fd-a632-17c215f873c7

import Mathlib
import Definitions.hex_8e.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeASchwartzTripleThird
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DecayNonneg
import Definitions.hex_6c.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeASchwartzTripleThirdStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_ef.hex_85.Thm_GlobalTheory_ConeArchDecay_norm_ev_shift_arch_le
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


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
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (b a' : ℕ) (G : Geo σ (b + 2) a') (G₁ : Geo σ b a')
    (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' →
    ∀ e, IsEv B G.M G₁.M H.ι H'.ι (isoA H H') e → ∀ X om om' om₁ om₁', IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
    ∀ g ∈ SB (Fin (b + 2) × Fin (b + 2 + a') → FiniteAdeleRing (𝓞 F) F), ∀ S : Set (SInf F (Fin (b + 2) × Fin (b + 2 + a'))), IsCompact S → ∀ N : ℕ, ∃ C : ℝ,
      ∀ f ∈ S, ∀ t : AE F E, (pairA F 1 0 : AF F) • t = t → ∀ y : Fin b × Fin (b + a') → AF F,
        ‖e (G.M.co.rho B.ψ (t • Matrix.vecMulVec (incV F H.x) (incV F H'.y)) (pureA F f g)) y‖ ≤
          C * ((1 + GlobalTheory.IdeleDecay.size F E t) ^ N)⁻¹ := by
  first | exact @GlobalTheory.ConeArchDecay.norm_ev_shift_arch_le | exact GlobalTheory.ConeArchDecay.norm_ev_shift_arch_le | (intros; apply GlobalTheory.ConeArchDecay.norm_ev_shift_arch_le <;> assumption)
end _root_.GlobalTheory.T
