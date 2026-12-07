-- Prove2me | solution 1 for GlobalTheory.T.stabilizer_fixes_isotropic_vector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:24:50.140135+00:00
-- url     : https://prove2.me/submissions/9a1846b1-096f-4698-a4f9-639e082b0216

import Mathlib
import Definitions.hex_1a.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerFixesIsotropicVector
import Mathlib
import Definitions.hex_c7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeEvFun
import Definitions.hex_2a.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerFixesIsotropicVectorStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_3c.hex_14.Thm_GlobalTheory_ThK_LemF_StabDec_stab_decomp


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (b a' : ℕ)
    (G : Geo σ (b + 2) a') (G₁ : Geo σ b a') (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' →
    ∀ X om om' om₁ om₁', IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
    ∀ (v : Pl F) (q : UA σ G.V.J), q ∈ UAt σ G.V (evFin F v) → mat q *ᵥ incV F H.x = incV F H.x →
      ∃ u ∈ unip σ G.V H, u ∈ UAt σ G.V (evFin F v) ∧ ∃ (g₀ : UA σ G₁.V.J) (g : UA σ G.V.J), IsLevi H 1 g₀ g ∧
        g ∈ UAt σ G.V (evFin F v) ∧ g₀ ∈ UAt σ G₁.V (evFin F v) ∧ q = u * g := by
  first | exact @GlobalTheory.ThK.LemF.StabDec.stab_decomp | exact GlobalTheory.ThK.LemF.StabDec.stab_decomp | (intros; apply GlobalTheory.ThK.LemF.StabDec.stab_decomp <;> assumption)
end _root_.GlobalTheory.T
