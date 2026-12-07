-- Prove2me | solution 1 for GlobalTheory.LocalData.laws_of_factorsFin
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-07T02:47:41.563711+00:00
-- url     : https://prove2.me/submissions/a59a9492-d7d0-424e-88fa-9bc86efd3f3c

import Mathlib
import Definitions.hex_9b.hex_db.Def_Formalism_LocalToGlobal_ProjectiveLattices_HasDataCondition
import Definitions.hex_c6.hex_66.Def_Formalism_LocalToGlobal_ProjectiveLattices_LatPAddRight
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_22.hex_b1.Def_Formalism_LocalToGlobal_ProjectiveLattices_ParCanon
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_da.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepLaws
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_f0.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LevelGoodAndHalfEqPrimeProductStatement
import Definitions.hex_2e.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFlagModelBaseChangeIntegralFramedPointStatement
import Definitions.hex_2c.hex_42.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsDegenerationDataAlgebraicPointModelStatement
import Definitions.hex_6e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PeriodFormAdditiveBalancedPosDefBoundedRankStatement
import Definitions.hex_3c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLocalDataPrescribedPointsFlagStatement
import Definitions.hex_4c.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsTower
import Definitions.hex_9f.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DegenerationDataCoordsNeZeroLatticesIsomorphicStatement
import Definitions.hex_24.hex_17.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LocalDataAtConcretePointsExist
import Theorems.hex_c1.hex_32.Thm_GlobalTheory_LocalData_bar_eq_of_conj
import Theorems.hex_63.hex_cc.Thm_GlobalTheory_LocalData_half_degree
import Theorems.hex_c6.hex_3a.Thm_GlobalTheory_T_periodForm_additive_balanced_posDef_boundedRank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain IsLocalRing ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.MainNotions.DIV.Cons
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocalData
theorem solution (D : D7) (Q : Par D) (hQ : Q.Pins) {j : ℕ} (hj : 1 ≤ j) (hm : j < D.R.m) {p : ℕ}
    (hp : p.Prime) {O : Type} [CommRing O] {β : O →+* Q.c.F} {Y : Model (Q.Xo j) Q.c β} {C : SCF p}
    {P : PointsOfFlagModel.PtC Y C} (hf : FactorsFin Y P) (A : DatAt Y P) :
    (∀ a b, A.toLatB.beta a b = A.toLatB.beta b a) ∧
    (∀ a a' b, A.toLatB.beta (a + a') b = A.toLatB.beta a b + A.toLatB.beta a' b) ∧
    (∀ (x x' : 𝓞 D.host.E), (x' : D.host.E) = D.host.conj (x : D.host.E) →
      ∀ a b, A.toLatB.beta (x • a) b = A.toLatB.beta a (x' • b)) ∧
    (∃ (ι : Type) (_ : Fintype ι) (b : Module.Basis ι ℤ A.toLatB.Y), ∀ x : ι → ℝ, x ≠ 0 →
      0 < ∑ i, ∑ k, x i * x k * A.toLatB.beta (b i) (b k)) ∧
    ∃ ρ : ℕ, Module.finrank ℤ A.toLatB.Y = 2 * D.R.f * ρ ∧ ρ ≤ (D.R.sigW j).1 ∧ ρ + (D.R.sigW j).1 ≤ D.R.r := by
  obtain ⟨T, g, ιT, h1, h2, h3, h4⟩ := hf
  obtain ⟨ha, hb, hc, ρ, hr1, hr2, hr3⟩ := GlobalTheory.T.periodForm_additive_balanced_posDef_boundedRank D.host.E Q.H (Q.Dw j) Q.l (Q.Xo j) Q.c O β Y p C
    P hp T g ιT h1 h2 h3 h4 A
  obtain ⟨hp1, hq1, -⟩ := hQ.2.2.2 j ⟨hj, hm.le⟩
  rw [hp1] at hr2
  rw [hq1] at hr3
  rw [half_degree D] at hr1
  refine ⟨A.beta_symm, ha, fun x x' hx a b => ?_, hc, ρ, hr1, hr2, ?_⟩
  · rw [← bar_eq_of_conj D Q.H x x' hx]
    exact hb x a b
  · simp only [Ranks.sigW, Ranks.r] at hr3 ⊢
    omega
