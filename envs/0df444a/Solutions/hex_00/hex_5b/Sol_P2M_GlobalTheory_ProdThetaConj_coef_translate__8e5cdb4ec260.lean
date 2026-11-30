-- Prove2me | solution 1 for P2M_GlobalTheory_ProdThetaConj_coef_translate__8e5cdb4ec260
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:10:47.68815+00:00
-- url     : https://prove2.me/submissions/065d158d-0f04-4114-bef9-8a3ce9a7df97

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
import Theorems.hex_76.hex_0c.Thm_GlobalTheory_ProdThetaConj_thetaTranslation_comp_eq_cocycle_mul
import Theorems.hex_46.hex_42.Thm_GlobalTheory_ProdThetaConj_taylorCoeffAtZero_const_mul
import Theorems.hex_39.hex_31.Thm_GlobalTheory_ProdThetaConj_OddLaw_doubleTranslate_shift_lattice_mod_two_mul
import Theorems.hex_87.hex_0a.Thm_GlobalTheory_ProdThetaConj_cj_topHom
import Theorems.hex_18.hex_c5.Thm_GlobalTheory_ProdThetaConj_exists_adp
import Theorems.hex_c3.hex_c8.Thm_GlobalTheory_ProdThetaConj_adp_add
import Theorems.hex_12.hex_e8.Thm_GlobalTheory_ProdThetaConj_adp_half
import Theorems.hex_b0.hex_f5.Thm_GlobalTheory_ProdThetaConj_adp_mem
import Theorems.hex_1b.hex_97.Thm_GlobalTheory_ProdThetaConj_sgStar_conj_law
import Theorems.hex_fe.hex_f7.Thm_GlobalTheory_ProdThetaConj_coef_translate
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_18.hex_86.Thm_GlobalTheory_JetConj_JetRel_congr
import Theorems.hex_ae.hex_15.Thm_GlobalTheory_T_galStar_complexMultiplication_points
import Theorems.hex_9f.hex_5d.Thm_GlobalTheory_T_weilPairing_galois_equivariant_cm_torsion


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
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {s : ℂ →+* ℂ}
namespace GlobalTheory.ProdThetaConj
theorem _root_.solution (hc : Crv D cc δ) (hK : FixK D ⊤ (topHom s)) {m : ℕ} (hm : 0 < m)
    {x x' t t' : ℂ} (hx : (m : ℂ) * x ∈ lamOf D cc δ) (ht : (m : ℂ) * t ∈ lamOf D cc δ)
    (hxa : Adp1 ⊤ (topHom s) (lamOf D cc δ) (2 * m) x x')
    (ha : Adp1 ⊤ (topHom s) (lamOf D cc δ) (2 * (2 * m)) t t')
    (n : ℕ) : s (coef1 (U1 (lamOf D cc δ) x (U1 (lamOf D cc δ) t (sgStar (lamOf D cc δ)))) n) =
      coef1 (U1 (lamConj ⊤ (topHom s) (lamOf D cc δ)) x' (U1 (lamConj ⊤ (topHom s) (lamOf D cc δ)) t'
        (sgStar (lamConj ⊤ (topHom s) (lamOf D cc δ))))) n := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  obtain ⟨y, hy⟩ := exists_adp hc hK hm hx (n := 2 * (2 * m)) (by positivity)
  have hμ := ((GlobalTheory.T.galStar_complexMultiplication_points D cc δ hc ⊤ _ hK trivial trivial).2.1 _ _ _ (adp_half hc hK hy)).1 hxa
  have hsh := (sgStar_conj_law hc hK).2.doubleTranslate_shift_lattice_mod_two_mul (adp_mem hc hK (by positivity) hxa hx)
    (adp_mem hc hK (by positivity) ha ht) hμ
  rw [show x' + 2 * m * (y / ((2 * m : ℕ) : ℂ) - x' / ((2 * m : ℕ) : ℂ)) = y by
    push_cast; field_simp; ring] at hsh
  rw [← hsh, thetaTranslation_comp_eq_cocycle_mul, thetaTranslation_comp_eq_cocycle_mul, taylorCoeffAtZero_const_mul, taylorCoeffAtZero_const_mul, map_mul,
    coef_translate hc hK hm (by rw [mul_add]; exact AddSubgroup.add_mem _ hx ht) (adp_add hc hK hy ha),
    ← cj_topHom]
  congr 1
  refine GlobalTheory.T.weilPairing_galois_equivariant_cm_torsion D cc δ hc ⊤ _ hK trivial trivial t (x / 2) t' (y / 2) (2 * m) (by positivity)
    ?_ ?_ (adp_half hc hK ha) ?_ trivial
  · rw [show ((2 * m : ℕ) : ℂ) * t = m * t + m * t by push_cast; ring]
    exact AddSubgroup.add_mem _ ht ht
  · rwa [show ((2 * m : ℕ) : ℂ) * (x / 2) = m * x by push_cast; ring]
  · have e : ∀ w : ℂ, w / 2 / ((2 * m : ℕ) : ℂ) = w / ((2 * (2 * m) : ℕ) : ℂ) := fun w => by
      rw [div_div]; push_cast; rfl
    rwa [Adp1, e, e]
end GlobalTheory.ProdThetaConj
