-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.cap_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:47:55.749797+00:00
-- url     : https://prove2.me/submissions/511eace4-57f4-4931-9256-69730e0006c3

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_16.hex_4a.Thm_Formalism_MainNotions_G_CountingStatementReduction_coarseA_le
import Theorems.hex_1e.hex_a6.Thm_Formalism_MainNotions_G_CountingStatementReduction_base_exponent_le_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CountingStatementReduction
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial Finset
variable {s r p : ℕ} (S : SegData s) (aTop : Fin s → ℕ) (b : SegBlock s r)
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution (hp : 1 ≤ p) (hE0 : 0 ≤ S.E0) (B : ℝ) (hB : ∀ i, (S.bTop i : ℝ) ≤ B) (l : ℕ) :
    (cap p S b l : ℝ) ≤ S.a + s * B := by
  have hB0 : ∀ i : Fin s, (0 : ℝ) ≤ B := fun i => le_trans (Nat.cast_nonneg _) (hB i)
  unfold cap
  push_cast
  have h1 : (∑ i : Fin s, (if (i : ℕ) < l then ((coarseA p S b i : ℝ) - (oEff S b i : ℝ)) else 0)) ≤
      ∑ _i : Fin s, B := by
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs
    · have h2 : ((coarseA p S b i : ℕ) : ℝ) ≤ S.bTop i := by exact_mod_cast coarseA_le S b i
      have h3 : (0 : ℝ) ≤ (oEff S b i : ℝ) := Nat.cast_nonneg _
      linarith [hB i]
    · exact hB0 i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have := base_exponent_le_a (p := p) S hp hE0
  linarith
end Formalism.MainNotions.G.CountingStatementReduction
