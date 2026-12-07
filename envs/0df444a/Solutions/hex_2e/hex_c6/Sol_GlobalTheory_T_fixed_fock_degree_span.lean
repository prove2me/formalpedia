-- Prove2me | solution 1 for GlobalTheory.T.fixed_fock_degree_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:13:54.932773+00:00
-- url     : https://prove2.me/submissions/d996a4f1-4430-4fe6-b904-42a22697eee9

import Mathlib
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixedFockDegreeSpan
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_59.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KStab
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_99.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KEqOnId
import Definitions.hex_f3.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixPartEqBotOfLt
import Definitions.hex_47.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixedFockDegreeSpanStatement
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_96.hex_63.Thm_GlobalTheory_FixGen_fix_gen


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W)
    (R : RealMaps F a a') (Rf : FinMaps F a a'), IsMatched B G X om om' R Rf →
      ∀ m : ℕ, fixDeg B G.M om ≤ m → ∀ f ∈ fockDeg G.M B.ψ B.emb (m + 1), IsKFix B om f →
        f ∈ Submodule.span ℂ ({g | g ∈ fockDeg G.M B.ψ B.emb m ∧ IsKFix B om g} ∪
          {f₁ | ∃ γ ∈ Lines σ G.W, ∃ g ∈ fockDeg G.M B.ψ B.emb m, IsKFix B om g ∧
            ActsD (evI F) (fun t => om (1, γ (Multiplicative.ofAdd t))) g f₁}) := by
  first | exact @GlobalTheory.FixGen.fix_gen | exact GlobalTheory.FixGen.fix_gen | (intros; apply GlobalTheory.FixGen.fix_gen <;> assumption)
end _root_.GlobalTheory.T
