-- Prove2me | solution 1 for GlobalTheory.IndLine.h1B
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T03:39:50.571349+00:00
-- url     : https://prove2.me/submissions/ab6b99aa-bccd-4b9e-821a-f5c78243614e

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
import Theorems.hex_6a.hex_ad.Thm_GlobalTheory_T_indLineFin_beta_half_a_of_isMatched_of_nonempty_algHom
import Theorems.hex_56.hex_4d.Thm_GlobalTheory_T_indLineFin_beta_of_isMatched_of_isEmpty_algHom
import Theorems.hex_f0.hex_5b.Thm_GlobalTheory_T_indLineInf_beta_half_a_of_isMatched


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
    (B : Base F E) (a b : ℕ) (G : Geo σ a (b + 2)) (G₁ : Geo σ a b) (H : Plane E (b + 2) b)
    (H' : Plane E (a + (b + 2)) (a + b)), CfgB B G G₁ H H' →
    ∀ (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (R : RealMaps F a (b + 2)) (Rf : FinMaps F a (b + 2))
      (om₁ : Rep σ G₁.V G₁.W) (om₁' : Rep σ G₁.V' G₁.W) (R₁ : RealMaps F a b) (Rf₁ : FinMaps F a b),
      IsMatched B G X om om' R Rf → IsMatched B G₁ X om₁ om₁' R₁ Rf₁ →
      (∀ v : Pl F, IndLineFin v om om₁ (Rf.p v) (Rf₁.p v) H' X.β ((a : ℝ) / 2)) ∧
        IndLineInf B G.M G₁.M om om₁ R.p R₁.p H' X.β ((a : ℝ) / 2) := by
  intro hKP F E _ _ _ _ _ σ B a b G G₁ H H' hc X om om' R Rf om₁ om₁' R₁ Rf₁ hm hm₁
  refine ⟨fun v => ?_, GlobalTheory.T.indLineInf_beta_half_a_of_isMatched hKP F E σ B a b G G₁ H H' hc X om om' R Rf om₁ om₁' R₁ Rf₁ hm hm₁⟩
  rcases isEmpty_or_nonempty (E →ₐ[F] Fv F v) with h | h
  · exact GlobalTheory.T.indLineFin_beta_of_isMatched_of_isEmpty_algHom hKP F E σ B a b G G₁ H H' hc X om om' R Rf om₁ om₁' R₁ Rf₁ hm hm₁ v h
  · exact GlobalTheory.T.indLineFin_beta_half_a_of_isMatched_of_nonempty_algHom hKP F E σ B a b G G₁ H H' hc X om om' R Rf om₁ om₁' R₁ Rf₁ hm hm₁ v h
end GlobalTheory.IndLine
