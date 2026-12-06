-- Prove2me | solution 2 for GlobalTheory.MetricTest.pos_of_isMetric
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T19:44:54.90758+00:00
-- url     : https://prove2.me/submissions/de420c18-65dd-497a-926a-6339f5144e86

import Mathlib
import Definitions.hex_6f.hex_59.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IntegralOf
import Definitions.hex_12.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_UniversalTripleFibreKeyDataNonemptyField
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RigidifiedSectionCorrespondenceExistsUniqueNonva
import Definitions.hex_d9.hex_64.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_TangentVectorExistsUniqueUniformisingVector
import Definitions.hex_c1.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ThetaSectionNormAndHermitianFormIndepUniformisat
import Definitions.hex_c7.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsIsFramePolynomialOfRuleNumberField
import Definitions.hex_b1.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_FramePolynomialEquivariantAndNeZero
import Definitions.hex_15.hex_71.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FibreSectionNowhereZeroOfGenerates
import Definitions.hex_d6.hex_be.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LieBasisIffTangentBasisPullbackUniversal
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_da.hex_e3.Def_Development_AbelianVarietyTheory_Counterexamples_MetricPositivity_PosSemidefOfIsMetric
import Theorems.hex_ad.hex_f7.Thm_GlobalTheory_MetricTest_posSemidef_of_isMetric
import Theorems.hex_a2.hex_41.Thm_GlobalTheory_LamT_existsUnique_isDiff_and_linear
import Theorems.hex_7e.hex_62.Thm_GlobalTheory_SecRingIso_FnCorresp_exists
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_d0.hex_8c.Thm_GlobalTheory_keyFormulaPow_and_keyDegree


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.LamCM Formalism.L2.Pj
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CM GlobalTheory.Frames GlobalTheory.LamT
open GlobalTheory GlobalTheory.MetricTest
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
namespace GlobalTheory.MetricTest
theorem _root_.solution {σ : c.F →+* ℂ} {y : FrPt Xo c (CAt σ)} {N : ℝ}
    {Gr : ∀ b : E →+* ℂ, Matrix (Fin (Dw.mult b)) (Fin (Dw.mult b)) ℂ} (h : IsMetric y N Gr) : 0 < N := by
  refine lt_of_le_of_ne (posSemidef_of_isMetric h).1 fun h0 => ?_
  obtain ⟨Φ, u, Hm, χ, θ, Fd, w, W, -, hAH, hR, hθ, hD, hN, -, -⟩ := h
  obtain ⟨n, hn, κ, -, -, -, -, hK⟩ := keyFormulaPow_and_keyDegree.1
  choose V hV using fun i => ((GlobalTheory.LamT.existsUnique_isDiff_and_linear Φ.key u).1 _ (Φ.key.basis.1 i)).exists
  have k := hK Φ.key u Hm (Matrix.of V) χ θ Fd N _ hAH hR hθ hV hD hN rfl
  rw [← h0, zero_pow (Nat.mul_ne_zero (by norm_num) (Nat.one_le_iff_ne_zero.1 (hn _))), MulZeroClass.mul_zero, MulZeroClass.zero_mul] at k
  exact absurd k (ne_of_lt (by positivity))
end GlobalTheory.MetricTest
