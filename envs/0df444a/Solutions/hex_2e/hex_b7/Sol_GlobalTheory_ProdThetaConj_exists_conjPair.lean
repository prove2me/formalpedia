-- Prove2me | solution 1 for GlobalTheory.ProdThetaConj.exists_conjPair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:35:41.467128+00:00
-- url     : https://prove2.me/submissions/e800f4a1-fa51-465f-baf1-dff1ac050694

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_58.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LineDerivListCompForm
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_7d.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutesStatement
import Definitions.hex_b3.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeilPairingGaloisEquivariantCmTorsionStatement
import Definitions.hex_67.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjugateCurveDatumLatticeIsCurveLatticeStatement
import Definitions.hex_6d.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalStarComplexMultiplicationPointsStatement
import Definitions.hex_6d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisConjTaylorThetaTranslateStatement
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmQuadraticPhaseEquivariantEmbeddingsStatement
import Definitions.hex_7d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisConjTorsionTranslatesOddThetaProduct
import Theorems.hex_92.hex_f5.Thm_GlobalTheory_ProdThetaConj_differentiable_U1
import Theorems.hex_87.hex_0a.Thm_GlobalTheory_ProdThetaConj_cj_topHom
import Theorems.hex_18.hex_c5.Thm_GlobalTheory_ProdThetaConj_exists_adp
import Theorems.hex_be.hex_b4.Thm_GlobalTheory_ProdThetaConj_sgStar_law
import Theorems.hex_1b.hex_97.Thm_GlobalTheory_ProdThetaConj_sgStar_conj_law
import Theorems.hex_fe.hex_f7.Thm_GlobalTheory_ProdThetaConj_coef_translate
import Theorems.hex_00.hex_5b.Thm_P2M_GlobalTheory_ProdThetaConj_coef_translate__8e5cdb4ec260
import Theorems.hex_72.hex_3c.Thm_GlobalTheory_ProdThetaConj_coordB_sum
import Theorems.hex_0a.hex_0b.Thm_GlobalTheory_ProdThetaConj_U_prod
import Theorems.hex_e4.hex_18.Thm_GlobalTheory_ProdThetaConj_wdPh_sum
import Theorems.hex_85.hex_0c.Thm_GlobalTheory_ProdThetaConj_exists_of_nsmul_mem_LaB
import Theorems.hex_16.hex_7d.Thm_GlobalTheory_ProdThetaConj_U_comb
import Theorems.hex_3e.hex_f1.Thm_GlobalTheory_ProdThetaConj_frameCoordinate_orthonormal_baseTorus
import Theorems.hex_5f.hex_90.Thm_GlobalTheory_ProdThetaConj_ortho_torConj
import Theorems.hex_20.hex_32.Thm_GlobalTheory_ProdThetaConj_conjPair_prod
import Theorems.hex_cf.hex_55.Thm_GlobalTheory_JetConj_differentiable_U1
import Theorems.hex_ce.hex_dc.Thm_GlobalTheory_ProdThetaConj_ConjPair_const_mul
import Theorems.hex_0d.hex_2b.Thm_GlobalTheory_ProdThetaConj_ConjPair_sum
import Theorems.hex_a5.hex_80.Thm_GlobalTheory_T_cmQuadraticPhase_equivariant_embeddings


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.ProdThetaConj
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {s : ℂ →+* ℂ} {N N' r : ℕ}
  {b : Fin r → Matrix (Fin N') (Fin N) D.host.E}
namespace GlobalTheory.ProdThetaConj
theorem _root_.solution (hc : Crv D cc δ) (hK : FixK D ⊤ (topHom s)) (hb : OnB D b) {k : ℕ}
    (c : Fin k → ℂ) (t : Fin k → VC D N N') (u u' : Fin r → ℂ) {m : ℕ} (hm : 0 < m)
    (hx : m • (∑ j, u j • embV D (tor0 D cc δ) (b j)) ∈ LaB D (tor0 D cc δ) b)
    (ht : ∀ i, m • t i ∈ LaB D (tor0 D cc δ) b)
    (hu : ∀ j, Adp1 ⊤ (topHom s) (lamOf D cc δ) (2 * m) (u j) (u' j)) :
    (∃ G', ConjPair D s (comb D (tor0 D cc δ) c t (pullB D (tor0 D cc δ) b (sgStar (lamOf D cc δ)))) G' ∧
      ConjPair D s (U D (tor0 D cc δ) (∑ j, u j • embV D (tor0 D cc δ) (b j))
          (comb D (tor0 D cc δ) c t (pullB D (tor0 D cc δ) b (sgStar (lamOf D cc δ)))))
        (U D (torConj D (tor0 D cc δ) ⊤ (topHom s))
          (∑ j, u' j • embV D (torConj D (tor0 D cc δ) ⊤ (topHom s)) (b j)) G')) ∧
    s (wdPh D (tor0 D cc δ) (∑ j, u j • embV D (tor0 D cc δ) (b j))) =
      wdPh D (torConj D (tor0 D cc δ) ⊤ (topHom s))
        (∑ j, u' j • embV D (torConj D (tor0 D cc δ) ⊤ (topHom s)) (b j)) := by
  have hum : ∀ j, (m : ℂ) * u j ∈ lamOf D cc δ := fun j => by
    obtain ⟨w, hw, h⟩ := exists_of_nsmul_mem_LaB hm hx
    have := congrArg (coordB D (tor0 D cc δ) b j) h
    rw [coordB_sum (frameCoordinate_orthonormal_baseTorus hb), coordB_sum (frameCoordinate_orthonormal_baseTorus hb)] at this
    rw [this]
    exact hw j
  choose w hw htw using fun i => exists_of_nsmul_mem_LaB hm (ht i)
  choose w' hw' using fun i j => exists_adp hc hK hm (hw i j) (n := 2 * (2 * m)) (by positivity)
  have hd := (sgStar_law hc).1
  have hd' := (sgStar_conj_law hc hK).1
  have hG : comb D (tor0 D cc δ) c t (pullB D (tor0 D cc δ) b (sgStar (lamOf D cc δ))) =
      fun z => ∑ i, c i * ∏ j, U1 (lamOf D cc δ) (w i j) (sgStar (lamOf D cc δ))
        (coordL (tor0 D cc δ) b j z) := by
    funext z
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [htw i]
    exact congrArg (c i * ·)
      (congrFun (U_prod (frameCoordinate_orthonormal_baseTorus hb) (w i) fun _ => sgStar (lamOf D cc δ)) z)
  refine ⟨⟨fun z => ∑ i, s (c i) * ∏ j, U1 (lamConj ⊤ (topHom s) (lamOf D cc δ)) (w' i j)
    (sgStar (lamConj ⊤ (topHom s) (lamOf D cc δ)))
      (coordL (torConj D (tor0 D cc δ) ⊤ (topHom s)) b j z), ?_, ?_⟩, ?_⟩
  · rw [hG]
    exact ConjPair.sum fun i => (conjPair_prod (fun j => differentiable_U1 _ _ hd)
      (fun j => differentiable_U1 _ _ hd')
      fun j n => coef_translate hc hK hm (hw i j) (hw' i j) n).const_mul (c i)
  · rw [hG, U_comb, U_comb]
    refine ConjPair.sum fun i => ConjPair.const_mul ?_ (c i)
    rw [U_prod (frameCoordinate_orthonormal_baseTorus hb), U_prod (ortho_torConj hb)]
    exact conjPair_prod (fun j => differentiable_U1 _ _ (differentiable_U1 _ _ hd))
      (fun j => differentiable_U1 _ _ (differentiable_U1 _ _ hd'))
      fun j n => coef_translate₂ hc hK hm (hum j) (hw i j) (hu j) (hw' i j) n
  · rw [wdPh_sum (frameCoordinate_orthonormal_baseTorus hb), wdPh_sum (ortho_torConj hb), map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← cj_topHom]
    exact (GlobalTheory.T.cmQuadraticPhase_equivariant_embeddings D cc δ hc).2 ⊤ _ hK trivial trivial _ _ m hm (hum j) (hu j) trivial
end GlobalTheory.ProdThetaConj
