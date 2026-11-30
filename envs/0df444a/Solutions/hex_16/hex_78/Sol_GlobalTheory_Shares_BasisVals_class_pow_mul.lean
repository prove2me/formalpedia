-- Prove2me | solution 1 for GlobalTheory.Shares.BasisVals.class_pow_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:16:03.78263+00:00
-- url     : https://prove2.me/submissions/a2fd5272-eb2c-43fc-8853-8ce594d9644b

import Mathlib
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_17.hex_ec.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfReducedInputs
import Definitions.hex_a2.hex_10.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_CombBound4Of
import Definitions.hex_3c.hex_ae.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_DescentStatementPf
import Definitions.hex_6a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_GenericSectionsPolynomialDictionaryStatement
import Definitions.hex_5a.hex_18.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IndepSpanRankTransferLargeFieldComplexStatement
import Definitions.hex_0b.hex_df.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_InBasisIffPointValuesLinearIndependentSpan
import Theorems.hex_7a.hex_b2.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_coe_toHK
import Theorems.hex_e0.hex_c2.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_coe_toHK0
import Theorems.hex_d9.hex_11.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_frac_pow_mul
import Theorems.hex_b5.hex_21.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_frac_zero
import Theorems.hex_96.hex_6b.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_restriction_apply_eq_reduction


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps GlobalTheory.Shares
open GlobalTheory GlobalTheory.Shares GlobalTheory.Shares.BasisVals
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : PJ D B P j) (R : Rdg X)
  (la : HeightOneSpectrum (𝓞 B.KO)) {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL) (t : Idx D j N → ℂ)
namespace GlobalTheory.Shares.BasisVals
theorem _root_.solution (u : WeightFamilies.Wt D j) (k : ℕ) (g : ↥(Vw X la N u)) :
    toA0K X la w u (toHK X la w u k ⟨sec X la w 0 ^ k * g, pow_mul_mem X la w u k g⟩) = rho0 X la w u g := by
  rw [restriction_apply_eq_reduction]
  congr 1
  apply Subtype.ext
  rw [coe_toHK, coe_toHK0, ← frac_zero]
  have := frac_pow_mul X la w 0 k g
  rwa [zero_add] at this
end GlobalTheory.Shares.BasisVals
