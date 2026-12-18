-- Prove2me | solution 1 for GlobalTheory.IndLine.h1A
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T03:26:55.513222+00:00
-- url     : https://prove2.me/submissions/fa97d007-f2b5-4b77-891c-398eff0494ad

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_06.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_H1SplitConfigBIntegralStatement
import Definitions.hex_29.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_H1SplitConfigBRealPlacesStatement
import Definitions.hex_a5.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_H1SplitConfigBFiniteStatement
import Definitions.hex_2b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_H1SplitConfigAStatement
import Definitions.hex_2d.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_H1SplitConfigAIntegralStatement
import Definitions.hex_a0.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_H1SplitConfigARealStatement
import Definitions.hex_4e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_H1A
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_b5.hex_dd.Thm_GlobalTheory_T_indLineFin_alpha_of_isMatched_of_isEmpty_algHom
import Theorems.hex_d5.hex_00.Thm_GlobalTheory_T_indLineFin_alpha_of_isMatched_of_nonempty_algHom
import Theorems.hex_e1.hex_f8.Thm_GlobalTheory_T_indLineInf_alpha_of_isMatched


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndLine
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
namespace GlobalTheory.IndLine
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (b a' : ℕ) (G : Geo σ (b + 2) a') (G₁ : Geo σ b a') (H : Plane E (b + 2) b)
    (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' →
    ∀ (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (R : RealMaps F (b + 2) a') (Rf : FinMaps F (b + 2) a')
      (om₁ : Rep σ G₁.V G₁.W) (om₁' : Rep σ G₁.V' G₁.W) (R₁ : RealMaps F b a') (Rf₁ : FinMaps F b a'),
      IsMatched B G X om om' R Rf → IsMatched B G₁ X om₁ om₁' R₁ Rf₁ →
      (∀ v : Pl F, IndLineFin v om om₁ (Rf.p v) (Rf₁.p v) H' X.α ((a' : ℝ) / 2)) ∧
        IndLineInf B G.M G₁.M om om₁ R.p R₁.p H' X.α ((a' : ℝ) / 2) := by
  intro hKP F E _ _ _ _ _ σ B b a' G G₁ H H' hc X om om' R Rf om₁ om₁' R₁ Rf₁ hm hm₁
  refine ⟨fun v => ?_, GlobalTheory.T.indLineInf_alpha_of_isMatched hKP F E σ B b a' G G₁ H H' hc X om om' R Rf om₁ om₁' R₁ Rf₁ hm hm₁⟩
  rcases isEmpty_or_nonempty (E →ₐ[F] Fv F v) with h | h
  · exact GlobalTheory.T.indLineFin_alpha_of_isMatched_of_isEmpty_algHom hKP F E σ B b a' G G₁ H H' hc X om om' R Rf om₁ om₁' R₁ Rf₁ hm hm₁ v h
  · exact GlobalTheory.T.indLineFin_alpha_of_isMatched_of_nonempty_algHom hKP F E σ B b a' G G₁ H H' hc X om om' R Rf om₁ om₁' R₁ Rf₁ hm hm₁ v h
end GlobalTheory.IndLine
