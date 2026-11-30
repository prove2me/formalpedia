-- Prove2me | solution 1 for GlobalTheory.ProdThetaConj.sgStar_conj_law
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:18:37.393512+00:00
-- url     : https://prove2.me/submissions/a2b1f7e9-d55f-412b-8451-c5432d26ed47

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
import Theorems.hex_be.hex_b4.Thm_GlobalTheory_ProdThetaConj_sgStar_law
import Theorems.hex_ac.hex_f4.Thm_GlobalTheory_T_conjugate_curveDatum_lattice_isCurveLattice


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
theorem _root_.solution (hc : Crv D cc δ) (hK : FixK D ⊤ (topHom s)) :
    Differentiable ℂ (sgStar (lamConj ⊤ (topHom s) (lamOf D cc δ))) ∧
      OddLaw (lamConj ⊤ (topHom s) (lamOf D cc δ)) (sgStar (lamConj ⊤ (topHom s) (lamOf D cc δ))) := by
  obtain ⟨cc', δ', hc', -, h⟩ := GlobalTheory.T.conjugate_curveDatum_lattice_isCurveLattice D cc δ hc ⊤ _ hK trivial trivial 1 one_pos
  rw [h]
  exact sgStar_law hc'
end GlobalTheory.ProdThetaConj
