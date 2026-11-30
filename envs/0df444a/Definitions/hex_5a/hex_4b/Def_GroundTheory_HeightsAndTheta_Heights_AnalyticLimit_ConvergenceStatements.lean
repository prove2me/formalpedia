-- Prove2me | Definitions.hex_5a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceStatements
-- name    : GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceStatements
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T10:53:06.966006+00:00
-- url     : https://prove2.me/theorems/5a4baefa-1871-5723-862e-36d8598105c6
-- title:
--   Convergence Statements
-- statement:
--   Definitions and structural lemmas for Convergence Statements, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/ConvergenceStatements.lean

import Mathlib
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_02.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceRate
import Definitions.hex_46.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_EnergySum
import Definitions.hex_ea.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Telescoping
import Theorems.hex_33.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_projectiveLine_borelSpace_a19509eb7328
import Theorems.hex_0d.hex_02.Thm_ReciprocityTheory_AnForm_M_existsPartition
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_67.hex_ae.Thm_ReciprocityTheory_AnForm_M_projLine_isSmoothPotential
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_c1.hex_b3.Thm_ReciprocityTheory_AnForm_fsDens_pos
import Theorems.hex_29.hex_fc.Thm_ReciprocityTheory_AnForm_maDens_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Filter Topology Set
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential mInt ChartPartition locDens chartPartMeasure
  existsPartition)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData ell errE)
noncomputable section
section Objects
variable {D : ℕ} {X : Type*} [TopologicalSpace X] {A : FinHolAtlas D X}
def Family.coefWeight (F : Family A) (x : Option (Fin F.m) → ℝ) (t : ℝ) : X → ℝ :=
  fun p => ∑ i, x (some i) * (F.sys i).ph t p
def Family.coefForm (F : Family A) (a : LocPot X) (x : Option (Fin F.m) → ℝ) (t : ℝ) : LocPot X :=
  F.chernForm (fun i => x (some i)) t + LocPot.rsmul (x none) a
def Family.coefRefForm (F : Family A) (a : LocPot X) (x : Option (Fin F.m) → ℝ) : LocPot X :=
  lincomb F.m (fun i => x (some i)) (fun i => (F.R i).θ) + LocPot.rsmul (x none) a
def Family.weightEnergy (F : Family A) (a : LocPot X) (x : Option (Fin F.m) → ℝ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (D + 1), mInt A
    (fun i : Fin D => if (i : ℕ) < k then F.coefForm a x t else F.coefRefForm a x) (F.coefWeight x t)
def Family.arithSelfInt (F : Family A) (a : LocPot X) (a₀ : MvPolynomial (Option (Fin F.m)) ℝ)
    (δ : ℝ) (x : Option (Fin F.m) → ℝ) (t : ℝ) : ℝ :=
  (MvPolynomial.eval x a₀ + F.weightEnergy a x t) / δ
def Family.mixedProduct (F : Family A) (a : LocPot X) (x : Option (Fin F.m) → ℝ) (t t' : ℝ)
    (k : ℕ) : Fin D → LocPot X :=
  fun i => if (i : ℕ) < k then F.coefForm a x t else F.coefForm a x t'
def Family.Admissible (F : Family A) (t : ℝ) : Prop :=
  0 < t ∧ ∀ i, (F.sys i).ell₀ ≤ ell t
end Objects
section Potentials
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X}
end Potentials
def Convergence.TVHyp {D : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {A : FinHolAtlas D X} (F : Family A) (a : LocPot X)
    (Λ M CE L₀ : ℝ) : Prop :=
  ∀ x : Option (Fin F.m) → ℝ, ∑ o, |x o| ≤ Λ → ∀ t t' : ℝ, 0 < t' → t' ≤ t → L₀ ≤ ell t →
    ∀ k ≤ D, TVBounds A (F.mixedProduct a x t t' k) F.Yo F.r M CE
def WeightCocycle.Statement : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] (D : ℕ) (A : FinHolAtlas D X)
    (F : Family A) (a : LocPot X), IsPotential A a → ∀ (x : Option (Fin F.m) → ℝ) (t t' : ℝ),
    F.Admissible t → F.Admissible t' →
      F.weightEnergy a x t - F.weightEnergy a x t' =
        ∑ k ∈ Finset.range (D + 1),
          mInt A (F.mixedProduct a x t t' k) fun p => F.coefWeight x t p - F.coefWeight x t' p
def PolynomialInWeights.Statement : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] (D : ℕ) (A : FinHolAtlas D X)
    (F : Family A) (a : LocPot X), IsPotential A a → ∀ t : ℝ, F.Admissible t →
      ∃ p : MvPolynomial (Option (Fin F.m)) ℝ, p.totalDegree ≤ D + 1 ∧
        ∀ x, MvPolynomial.eval x p = F.weightEnergy a x t
def Convergence.Statement : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    (D : ℕ) (A : FinHolAtlas D X) (F : Family A) (a : LocPot X)
    (a₀ : MvPolynomial (Option (Fin F.m)) ℝ) (δ Λ M CE L₀ : ℝ),
    IsPotential A a → 0 < δ → (∀ i, (F.sys i).ell₀ ≤ L₀) → 0 ≤ M → 0 ≤ CE →
    Convergence.TVHyp F a Λ M CE L₀ →
    ∃ C L₁ : ℝ, ∀ x : Option (Fin F.m) → ℝ, ∑ o, |x o| ≤ Λ → ∀ t t' : ℝ, 0 < t' → t' ≤ t →
      L₁ ≤ ell t → |F.arithSelfInt a a₀ δ x t - F.arithSelfInt a a₀ δ x t'| ≤ convRate D C t
def CoefficientLimit.Statement : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    (D : ℕ) (A : FinHolAtlas D X) (F : Family A) (a : LocPot X)
    (a₀ : MvPolynomial (Option (Fin F.m)) ℝ) (δ L₀ : ℝ),
    IsPotential A a → a₀.totalDegree ≤ D + 1 → 0 < δ → (∀ i, (F.sys i).ell₀ ≤ L₀) →
    (∀ Λ : ℝ, ∃ M CE : ℝ, 0 ≤ M ∧ 0 ≤ CE ∧ Convergence.TVHyp F a Λ M CE L₀) →
    ∃ P : MvPolynomial (Option (Fin F.m)) ℝ, P.totalDegree ≤ D + 1 ∧
      (∀ x, Tendsto (fun t => F.arithSelfInt a a₀ δ x t) (𝓝[>] 0) (𝓝 (MvPolynomial.eval x P))) ∧
      ∀ p : ℝ → MvPolynomial (Option (Fin F.m)) ℝ,
        (∀ᶠ t in 𝓝[>] 0, (p t).totalDegree ≤ D + 1 ∧
          ∀ x, MvPolynomial.eval x (p t) = F.arithSelfInt a a₀ δ x t) →
        ∀ α, Tendsto (fun t => (p t).coeff α) (𝓝[>] 0) (𝓝 (P.coeff α))
section Inhabitants
open ReciprocityTheory.AnForm (fsDens levi maDens_one fsDens_pos)
open ReciprocityTheory.AnForm.M (p1 fsPot projLine_isSmoothPotential)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (projLineCharts projLineCharts_potential_zero isPsh_const)
attribute [local instance] projectiveLineBorel projectiveLine_borelSpace
def projectiveLineDataEmptyDivisor : RegChartData p1 where
  toRegCharts := projLineCharts
  Yo := Set.univ
  isOpen_Yo := isOpen_univ
  S _ := ∅
  mem_Yo_iff _ z _ := by simp [ReciprocityTheory.AnForm.A.coordDiv]
  r _ := Real.exp 1
  f _ _ := 0
  f_cont _ := continuousOn_const
  f_bdd _ := ⟨0, fun _ _ => by simp⟩
  r_chart _ _ _ := by simp
  one_le_r _ _ := Real.one_le_exp zero_le_one
  φ _ := 0
  φ_smooth _ := contDiffOn_const
  psh j := by
    show ReciprocityTheory.AnForm.A.IsPsh _ (projLineCharts.u (fun _ => 0) j)
    rw [projLineCharts_potential_zero]
    exact isPsh_const _ 0
  C := 0
  φ_le _ _ := le_rfl
  le_φ _ _ := by simp
  grad j z _ := by
    show ‖fderiv ℝ (projLineCharts.u (fun _ => 0) j) z‖ ≤ _
    rw [projLineCharts_potential_zero]
    simp
def projectiveLineSystemEmptyDivisor : System projectiveLineDataEmptyDivisor where
  ph _ _ := 0
  C := 0
  ell₀ := 1
  smooth _ _ _ _ := contDiffOn_const
  le_ph _ _ _ _ _ := le_rfl
  ph_le _ _ _ _ := le_rfl
  le_log _ _ _ _ := by simp
  thGe t _ _ := by
    intro x k y _ w
    have h : ((fun z => projectiveLineDataEmptyDivisor.θ.φ x z + (fun _ : OnePoint ℂ => (0 : ℝ)) z) ∘ (p1.chart k).symm) =
        fun _ => (0 : ℝ) := by
      funext z
      show (0 : ℝ) + 0 = 0
      simp
    rw [h, levi_const, errE_zero]
    simp
  near t ht _ _ _ _ := by
    show (0 : ℝ) ≤ 0 + t ^ (1 / 3 : ℝ) + errE 0 t
    rw [errE_zero]
    have := Real.rpow_nonneg ht.le (1 / 3 : ℝ)
    linarith
  far t ht _ _ _ := by
    show (0 : ℝ) ≤ 0 + t ^ (1 / 3 : ℝ) + errE 0 t * _
    rw [errE_zero]
    have := Real.rpow_nonneg ht.le (1 / 3 : ℝ)
    linarith
  mono _ _ _ _ _ _ := by simp
  c2 _ _ _ _ := ⟨tendstoUniformlyOn_self _ _ _, tendstoUniformlyOn_self _ _ _,
    tendstoUniformlyOn_self _ _ _⟩
def projectiveLineFamilyEmptyDivisor : Family p1 where
  m := 1
  R _ := projectiveLineDataEmptyDivisor
  sys _ := projectiveLineSystemEmptyDivisor
  Yo := Set.univ
  r _ := Real.exp 1
  om := fsPot
  Yo_eq _ := rfl
  r_eq _ _ _ := rfl
  om_eq _ := rfl
end Inhabitants
end
end GroundTheory.Heights₂.Heights.AnalyticLimit


