-- Prove2me | Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
-- name    : Lc_LiCriterion_Basic
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T10:59:44.390452+00:00
-- url     : https://prove2.me/theorems/57a24c2d-08b9-48fa-9490-5c2f2e00d390
-- title:
--   Basic
-- statement:
--   Definitions and structural lemmas for Basic, from Nicholas Bulka (nicholasbulka/li-criterion-rh-equivalence-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Li's criterion for the Riemann Hypothesis development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/Basic.lean

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Algebra.Order.Module.Field
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Data.EReal.Inv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Bounded
import Definitions.hex_ad.hex_7c.Def_Lc_XiZeros
import Definitions.hex_3f.hex_a7.Def_Hadamard_Basic
import Definitions.hex_f3.hex_68.Def_Hadamard_OrderOne_MultipliableFactors
import Definitions.hex_3c.hex_76.Def_Lc_LiCriterion_MobiusMap
import Definitions.hex_0d.hex_85.Def_Lc_LiCriterion_GenusOne
import Definitions.hex_a4.hex_43.Def_Lc_LiCriterion_Pringsheim
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero


set_option autoImplicit false
open Complex Real Set Function Filter
open scoped Topology ComplexConjugate
set_option linter.style.longFile 5300
namespace LiCriterion
noncomputable def NontrivialZero : Type :=
  {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}
noncomputable def phi (f : ℂ → ℂ) (z : ℂ) : ℂ := f (1 / (1 - z))
noncomputable def logDeriv (φ : ℂ → ℂ) (z : ℂ) : ℂ :=
  deriv φ z / φ z
noncomputable def taylorCoeff (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  (deriv^[n] (logDeriv (phi f))) 0 / n.factorial
noncomputable def riemannXi (s : ℂ) : ℂ :=
  (1 / 2 : ℂ) * s * (s - 1) * completedRiemannZeta₀ s + (1 / 2 : ℂ)
lemma xi_entire : Differentiable ℂ riemannXi := by
  unfold riemannXi
  -- Handle the product: (1 / 2) * s * (s-1) * completedRiemannZeta₀ s, then add the constant
  -- Build `s * (s - 1)`
  have hpoly : Differentiable ℂ (fun s : ℂ => s * (s - 1)) :=
    (differentiable_id.mul (Differentiable.sub differentiable_id (differentiable_const (1 : ℂ))))
  -- Multiply by the entire function `completedRiemannZeta₀`
  have hprod : Differentiable ℂ (fun s : ℂ => (s * (s - 1)) * completedRiemannZeta₀ s) := by
    exact hpoly.mul differentiable_completedZeta₀
  -- Finally multiply by the constant (1 / 2)
  have hconstmul : Differentiable ℂ
      (fun s : ℂ => (1 / 2 : ℂ) * ((s * (s - 1)) * completedRiemannZeta₀ s)) :=
    (differentiable_const (c := (1 / 2 : ℂ))).mul hprod
  -- Reassociate multiplications to match the target, then add the constant term 1 / 2.
  have hmain :
      Differentiable ℂ (fun s : ℂ => (1 / 2 : ℂ) * s * (s - 1) * completedRiemannZeta₀ s) := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using hconstmul
  exact hmain.add (differentiable_const (c := (1 / 2 : ℂ)))
lemma xi_functional_equation (s : ℂ) : riemannXi s = riemannXi (1 - s) := by
  have hfe : completedRiemannZeta₀ (1 - s) = completedRiemannZeta₀ s :=
    completedRiemannZeta₀_one_sub s
  have hpoly : s * (s - 1) = (1 - s) * ((1 - s) - 1) := by ring
  calc
    riemannXi s
        = (1 / 2 : ℂ) * s * (s - 1) * completedRiemannZeta₀ s + (1 / 2 : ℂ) := by
            rfl
    _   = (1 / 2 : ℂ) * ((1 - s) * ((1 - s) - 1)) * completedRiemannZeta₀ s + (1 / 2 : ℂ) := by
            -- replace the polynomial factor using `hpoly`
            simpa [mul_comm, mul_left_comm, mul_assoc] using
              congrArg (fun t => (1 / 2 : ℂ) * t * completedRiemannZeta₀ s) hpoly
    _   = (1 / 2 : ℂ) * (1 - s) * ((1 - s) - 1) * completedRiemannZeta₀ (1 - s) + (1 / 2 : ℂ) := by
            -- replace Λ₀(s) by Λ₀(1 - s)
            have hfe' : completedRiemannZeta₀ s = completedRiemannZeta₀ (1 - s) := by
              simpa using hfe.symm
            simp [hfe', mul_comm, mul_left_comm, mul_assoc]
    _   = riemannXi (1 - s) := by
            unfold riemannXi; rfl
    _   = riemannXi (1 - s) := by
            unfold riemannXi; rfl
def xi_hadamard_genus_one_shifted : Prop :=
  ∃ a b : ℂ, ∀ s : ℂ,
    riemannXi s =
      Complex.exp (a + b * s) *
        ∏' ρ : NontrivialZero,
          Hadamard.weierstrass_E 1
            ((s - (1 / 2 : ℂ)) / (ρ.val - (1 / 2 : ℂ)))
theorem zero_pairing : ∀ (ρ : NontrivialZero), ∃ (ρ' : NontrivialZero), ρ'.val = 1 - ρ.val := by
  intro ρ
  classical
  let s : ℂ := ρ.val
  have hs_not_neg : ∀ n : ℕ, s ≠ -n := by
    intro n hn
    have hs_pos : 0 < s.re := ρ.property.2.1
    have h_re : s.re = (- (n : ℂ)).re := by simp [s, hn]
    have h_re' : s.re = -(n : ℝ) := by simpa using h_re
    have hs_le : s.re ≤ 0 := by
      nlinarith [h_re']
    exact (not_lt.mpr hs_le) hs_pos
  have hs_ne_one : s ≠ 1 := by
    intro hs
    have hs_re : s.re = 1 := by simp [s, hs]
    exact (ne_of_lt ρ.property.2.2) hs_re
  have hζ : riemannZeta (1 - s) = 0 := by
    have hfe := riemannZeta_one_sub (s := s) hs_not_neg hs_ne_one
    -- The functional equation is a nonzero factor times ζ(s).
    simpa [s, ρ.property.1] using hfe
  refine ⟨⟨1 - s, ?_⟩, by simp [s]⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa [s] using hζ
  · -- 0 < (1 - s).re  ↔  s.re < 1
    have : 0 < (1 - s).re := by
      -- (1 - s).re = 1 - s.re
      simpa [sub_re, one_re] using sub_pos.mpr ρ.property.2.2
    simpa [s] using this
  · -- (1 - s).re < 1  ↔  0 < s.re
    have : (1 - s).re < 1 := by
      -- (1 - s).re = 1 - s.re < 1 because s.re > 0
      have : 1 - s.re < 1 := sub_lt_self 1 ρ.property.2.1
      simpa [sub_re, one_re] using this
    simpa [s] using this
noncomputable def pairedZero (ρ : NontrivialZero) : NontrivialZero :=
  Classical.choose (zero_pairing ρ)
@[simp] lemma pairedZero_val (ρ : NontrivialZero) : (pairedZero ρ).val = 1 - ρ.val :=
  Classical.choose_spec (zero_pairing ρ)
lemma pairedZero_involutive : Function.Involutive pairedZero := by
  intro ρ
  apply Subtype.ext
  calc
    (pairedZero (pairedZero ρ)).val = 1 - (pairedZero ρ).val := by simp
    _ = 1 - (1 - ρ.val) := by simp
    _ = ρ.val := by ring
noncomputable def pairedZeroEquiv : NontrivialZero ≃ NontrivialZero :=
  { toFun := pairedZero
    invFun := pairedZero
    left_inv := pairedZero_involutive
    right_inv := pairedZero_involutive }
@[simp] lemma coe_pairedZeroEquiv : ⇑pairedZeroEquiv = pairedZero := rfl
noncomputable def xiE1ShiftedProd (s : ℂ) : ℂ :=
  ∏' ρ : NontrivialZero,
    Hadamard.weierstrass_E 1 ((s - (1 / 2 : ℂ)) / (ρ.val - (1 / 2 : ℂ)))
def xi_factorization_shifted_prod : Prop :=
  ∃ a : ℂ, ∀ s : ℂ, riemannXi s = Complex.exp a * xiE1ShiftedProd s
noncomputable def xiPairedFactor (ρ : NontrivialZero) (s : ℂ) : ℂ :=
  1 - (((s - (1 / 2 : ℂ)) / (ρ.val - (1 / 2 : ℂ))) ^ 2)
noncomputable def liSummand (n : ℕ) (ρ : NontrivialZero) : ℂ :=
  (1 - (1 - 1 / (ρ.val)) ^ (-(n + 1 : ℤ)))
noncomputable def liPairedSummand (n : ℕ) (ρ : NontrivialZero) : ℂ :=
  liSummand n ρ + liSummand n (pairedZero ρ)
noncomputable abbrev XiZeroWithMultiplicity : Type :=
  Σ ρ : NontrivialZero, Fin (analyticOrderNatAt riemannXi ρ.val)
noncomputable instance (ρ : NontrivialZero) :
    Countable (Fin (analyticOrderNatAt riemannXi ρ.val)) := by
  infer_instance
lemma analyticOrderAt_riemannXi_ne_top (s : ℂ) :
    analyticOrderAt riemannXi s ≠ ⊤ := by
  have hxi_analytic : AnalyticOnNhd ℂ riemannXi Set.univ := by
    intro z _
    exact xi_entire.analyticAt z
  have h0_order_ne_top : analyticOrderAt riemannXi 0 ≠ ⊤ := by
    have h0_order_zero : analyticOrderAt riemannXi 0 = 0 := by
      exact (xi_entire.analyticAt 0).analyticOrderAt_eq_zero.2 (by
        unfold riemannXi
        norm_num)
    simp [h0_order_zero]
  exact AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected
    (hf := hxi_analytic) (U := Set.univ) (x := 0) (y := s)
    isPreconnected_univ (by simp) (by simp) h0_order_ne_top
lemma analyticOrderNatAt_riemannXi_pairedZero (ρ : NontrivialZero) :
    analyticOrderNatAt riemannXi (pairedZero ρ).val = analyticOrderNatAt riemannXi ρ.val := by
  apply (ENat.natCast_inj).1
  rw [Nat.cast_analyticOrderNatAt (analyticOrderAt_riemannXi_ne_top (pairedZero ρ).val),
    Nat.cast_analyticOrderNatAt (analyticOrderAt_riemannXi_ne_top ρ.val)]
  have hfun : riemannXi = fun s : ℂ => riemannXi (1 - s) := by
    funext s
    exact xi_functional_equation s
  have hcomp : (fun s : ℂ => riemannXi (1 - s)) = riemannXi ∘ (fun s : ℂ => 1 - s) := rfl
  calc
    analyticOrderAt riemannXi (pairedZero ρ).val
        = analyticOrderAt riemannXi (1 - ρ.val) := by
            simp [pairedZero_val]
    _ = analyticOrderAt (fun s : ℂ => riemannXi (1 - s)) ρ.val := by
          have hlin_an : AnalyticAt ℂ (fun s : ℂ => 1 - s) ρ.val := by
            exact analyticAt_const.sub analyticAt_id
          have hlin_deriv_ne : deriv (fun s : ℂ => 1 - s) ρ.val ≠ 0 := by
            have hid : deriv (fun s : ℂ => s) ρ.val = (1 : ℂ) := by
              change deriv id ρ.val = (1 : ℂ)
              exact deriv_id (x := ρ.val)
            have hlin_deriv : deriv (fun s : ℂ => 1 - s) ρ.val = (-1 : ℂ) := by
              rw [deriv_const_sub (c := (1 : ℂ)) (f := fun s : ℂ => s)]
              simp [hid]
            rw [hlin_deriv]
            norm_num
          rw [hcomp, analyticOrderAt_comp_of_deriv_ne_zero hlin_an hlin_deriv_ne]
    _ = analyticOrderAt riemannXi ρ.val := by
          rw [hfun]
          congr 1
          funext s
          simpa using xi_functional_equation s
noncomputable def pairedZeroWithMultiplicity
    (i : XiZeroWithMultiplicity) : XiZeroWithMultiplicity :=
  ⟨pairedZero i.1, by
    rw [analyticOrderNatAt_riemannXi_pairedZero i.1]
    exact i.2⟩
lemma pairedZeroWithMultiplicity_involutive : Function.Involutive pairedZeroWithMultiplicity := by
  intro i
  cases i with
  | mk ρ k =>
      apply Sigma.ext
      · exact pairedZero_involutive ρ
      · simp [pairedZeroWithMultiplicity]
noncomputable def pairedZeroWithMultiplicityEquiv :
    XiZeroWithMultiplicity ≃ XiZeroWithMultiplicity :=
  { toFun := pairedZeroWithMultiplicity
    invFun := pairedZeroWithMultiplicity
    left_inv := pairedZeroWithMultiplicity_involutive
    right_inv := pairedZeroWithMultiplicity_involutive }
@[simp] lemma coe_pairedZeroWithMultiplicityEquiv :
    ⇑pairedZeroWithMultiplicityEquiv = pairedZeroWithMultiplicity := rfl
noncomputable def xiE1ProdWithMultiplicity (s : ℂ) : ℂ :=
  ∏' i : XiZeroWithMultiplicity, Hadamard.weierstrass_E 1 (s / i.1.val)
def xi_factorization_prod_with_multiplicity : Prop :=
  ∃ a b : ℂ, ∀ s : ℂ, riemannXi s = Complex.exp (a * s + b) * xiE1ProdWithMultiplicity s
noncomputable def xiPairedLinearFactor (ρ : NontrivialZero) (s : ℂ) : ℂ :=
  (1 - s / ρ.val) * (1 - s / (pairedZero ρ).val)
lemma zeros_isolated : ∀ ρ : NontrivialZero, ∃ ε > 0,
    ∀ z ∈ Metric.ball ρ.val ε, z ≠ ρ.val → riemannZeta z ≠ 0 := by
  intro ρ
  -- The Riemann zeta function is differentiable away from s = 1
  have h_ne_one : ρ.val ≠ 1 := by
    intro h
    have hp := ρ.property
    rw [h] at hp
    -- hp.2.2 says 1 < 1, which is false
    exact absurd hp.2.2 (lt_irrefl 1)
  have h_diff : DifferentiableAt ℂ riemannZeta ρ.val := differentiableAt_riemannZeta h_ne_one
  -- The Riemann zeta function is differentiable on ℂ \ {1}
  -- Therefore it's analytic at ρ.val
  have h_analytic : AnalyticAt ℂ riemannZeta ρ.val := by
    -- Use the fact that a function differentiable on an open set is analytic
    have h_diff_on : DifferentiableOn ℂ riemannZeta {w : ℂ | w ≠ 1} := fun w hw =>
      (differentiableAt_riemannZeta hw).differentiableWithinAt
    exact h_diff_on.analyticAt (isOpen_compl_singleton.mem_nhds h_ne_one)
  -- Apply the isolated zeros theorem
  obtain h_zero | h_nonzero := h_analytic.eventually_eq_zero_or_eventually_ne_zero
  · -- Case: eventually zero near ρ
    -- This would mean zeta is zero in a neighborhood of ρ.val
    -- By the identity theorem for analytic functions, this would make zeta identically zero
    -- But we know zeta(2) ≠ 0, contradiction
    exfalso
    -- The Riemann zeta function is analytic on ℂ \ {1}
    let U := {w : ℂ | w ≠ 1}
    -- U is preconnected (it's the complement of a single point)
    have hU_preconnected : IsPreconnected U := by
      -- The complement of a single point in ℂ is connected
      have : U = ({1} : Set ℂ)ᶜ := by
        ext x
        simp [U]
      rw [this]
      -- Complex numbers have dimension 2 over ℝ, so complement of singleton is connected
      exact (isConnected_compl_singleton_of_one_lt_rank
        (rank_real_complex ▸ Nat.one_lt_ofNat) _).isPreconnected
    -- zeta is analytic on U
    have hf_analytic : AnalyticOnNhd ℂ riemannZeta U := by
      intros w hw
      have h_diff : DifferentiableAt ℂ riemannZeta w := differentiableAt_riemannZeta hw
      -- DifferentiableAt implies AnalyticAt for complex functions
      have h_diff_on : DifferentiableOn ℂ riemannZeta {z : ℂ | z ≠ 1} := fun z hz =>
        (differentiableAt_riemannZeta hz).differentiableWithinAt
      exact h_diff_on.analyticAt (isOpen_compl_singleton.mem_nhds hw)
    -- The zero function is also analytic
    have hg_analytic : AnalyticOnNhd ℂ (fun _ : ℂ => (0 : ℂ)) U := by
      exact analyticOnNhd_const
    -- ρ.val is in U (since ρ.val ≠ 1)
    have hρ_in_U : ρ.val ∈ U := h_ne_one
    -- zeta is eventually zero near ρ.val, so it equals zero eventually
    have h_eq : riemannZeta =ᶠ[𝓝 ρ.val] fun _ => 0 := h_zero
    -- By the identity theorem, zeta equals zero on all of U
    have h_eq_on : EqOn riemannZeta (fun _ : ℂ => (0 : ℂ)) U :=
      AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
        hf_analytic hg_analytic hU_preconnected hρ_in_U h_eq
    -- In particular, zeta(2) = 0
    have h2_in_U : (2 : ℂ) ∈ U := by
      simp only [U, Set.mem_ofPred]
      norm_num
    have h_zeta_2_zero : riemannZeta 2 = 0 := h_eq_on h2_in_U
    -- But we proved zeta(2) ≠ 0
    rw [riemannZeta_two] at h_zeta_2_zero
    have : (Complex.ofReal Real.pi) ^ 2 / 6 ≠ 0 := by
      refine div_ne_zero ?_ ?_
      · refine pow_ne_zero 2 ?_
        exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      · norm_num
    exact this h_zeta_2_zero
  · -- Case: eventually non-zero in punctured neighborhood
    -- This gives us exactly what we want
    -- Extract a ball where the function is non-zero except at the center
    -- h_nonzero : ∀ᶠ z in 𝓝[≠] ρ.val, riemannZeta z ≠ 0
    -- We need: ∃ ε > 0, ∀ z ∈ Metric.ball ρ.val ε, z ≠ ρ.val → riemannZeta z ≠ 0
    -- First, let's understand what 𝓝[≠] means
    -- It's the punctured neighborhood, which is 𝓝[{ρ.val}ᶜ] ρ.val
    -- Use the fact that eventually in punctured neighborhoods can be written
    -- with regular neighborhoods.
    rw [eventually_nhdsWithin_iff] at h_nonzero
    -- Now h_nonzero : ∀ᶠ x in 𝓝 ρ.val, x ∈ {ρ.val}ᶜ → riemannZeta x ≠ 0
    -- Convert to metric ball form using eventually_nhds_iff_ball
    rw [Metric.eventually_nhds_iff_ball] at h_nonzero
    -- Now h_nonzero : ∃ ε > 0, ∀ y ∈ ball ρ.val ε, y ∈ {ρ.val}ᶜ → riemannZeta y ≠ 0
    obtain ⟨ε, hε_pos, h_ball⟩ := h_nonzero
    use ε, hε_pos
    intros z hz hzne
    -- Apply h_ball
    exact h_ball z hz (Set.mem_compl_singleton_iff.mpr hzne)
lemma isolated_points_countable {α : Type*} [MetricSpace α] [SecondCountableTopology α]
    (S : Set α) (h_isolated : ∀ s ∈ S, ∃ ε > 0, ∀ t ∈ S, t ∈ Metric.ball s ε → t = s) :
    S.Countable := by
  -- We'll show S is countable by showing we can assign to each point
  -- a distinct element from a countable set
  -- For each s in S, choose εₛ > 0 such that the ball contains only s from S
  choose ε hε using h_isolated
  -- Consider rational balls: for each s, pick a rational q with 0 < q < εₛ
  have h_rational_balls : ∀ s hs, ∃ q : ℚ, 0 < q ∧ q < ε s hs ∧
      ∀ t ∈ S, t ∈ Metric.ball s q → t = s := by
    intro s hs
    have hε_pos := (hε s hs).1
    -- Pick a rational number between 0 and ε s hs
    have : ∃ q : ℚ, 0 < q ∧ (q : ℝ) < ε s hs := by
      -- Use density of rationals: there exists a rational between 0 and ε s hs / 2
      have h_half : (0 : ℝ) < ε s hs / 2 := by linarith
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (0 : ℝ) < ε s hs / 2 from h_half)
      use q
      constructor
      · -- Need to prove: (0 : ℚ) < q
        -- We have: (0 : ℝ) < ↑q
        exact Rat.cast_pos.mp hq1
      · linarith
    obtain ⟨q, hq_pos, hq_lt⟩ := this
    use q
    refine ⟨hq_pos, hq_lt, ?_⟩
    intro t ht ht_ball
    apply (hε s hs).2 t ht
    exact Metric.ball_subset_ball (le_of_lt hq_lt) ht_ball
  -- Now we have an injection from `S` into the countable set of pairs
  -- `(center from basis, rational radius)`.
  -- Get a countable basis for α
  obtain ⟨B, hB_count, empty_set_not_el_of_B, hB_basis⟩ := TopologicalSpace.exists_countable_basis α
  -- For each s ∈ S, we can find a basis element containing s
  -- and a rational radius, giving an injection into B × ℚ
  have h_inj : ∃ f : S → B × ℚ, Function.Injective f := by
    -- For each s, pick a basis element containing it and the rational radius
    choose q hq using h_rational_balls
    -- Pick basis elements
    have : ∀ s : S, ∃ b ∈ B, s.val ∈ b ∧ b ⊆ Metric.ball s.val (q s.val s.prop / 2) := by
      intro ⟨s, hs⟩
      have hq_pos : (0 : ℝ) < q s hs := Rat.cast_pos.mpr (hq s hs).1
      have : Metric.ball s (q s hs / 2) ∈ 𝓝 s :=
        Metric.ball_mem_nhds s (by linarith : 0 < (q s hs : ℝ) / 2)
      obtain ⟨b, hb_B, hs_b, hb_sub⟩ := hB_basis.mem_nhds_iff.mp this
      exact ⟨b, hb_B, hs_b, hb_sub⟩
    choose b hb using this
    use fun s => ⟨⟨b s, (hb s).1⟩, q s.val s.prop⟩
    -- Prove injectivity
    intro ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ h_eq
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at h_eq
    obtain ⟨hb_eq, hq_eq⟩ := h_eq
    -- If they have the same basis element and radius, they must be the same point
    ext
    -- s₁ is in b s₁ = b s₂, which is contained in ball s₂ (q s₂ hs₂ / 2)
    have hs₁_in : s₁ ∈ b ⟨s₂, hs₂⟩ := by
      rw [← hb_eq]
      exact (hb ⟨s₁, hs₁⟩).2.1
    have : s₁ ∈ Metric.ball s₂ (q s₂ hs₂ / 2) := (hb ⟨s₂, hs₂⟩).2.2 hs₁_in
    -- Similarly, s₂ is in ball s₁ (q s₁ hs₁ / 2)
    have hs₂_in : s₂ ∈ b ⟨s₂, hs₂⟩ := (hb ⟨s₂, hs₂⟩).2.1
    have hb_s₁ : b ⟨s₂, hs₂⟩ = b ⟨s₁, hs₁⟩ := hb_eq.symm
    rw [hb_s₁] at hs₂_in
    have this₂ : s₂ ∈ Metric.ball s₁ (q s₁ hs₁ / 2) := (hb ⟨s₁, hs₁⟩).2.2 hs₂_in
    -- By triangle inequality, they are close to each other
    have hdist : dist s₁ s₂ < ↑(q s₁ hs₁) := by
      have hq_eq_real : (q s₁ hs₁ : ℝ) = (q s₂ hs₂ : ℝ) := by simp [hq_eq]
      rw [Metric.mem_ball] at this this₂
      have this' : dist s₁ s₂ < (q s₂ hs₂ : ℝ) / 2 := this
      have this₂' : dist s₁ s₂ < (q s₂ hs₂ : ℝ) / 2 := by
        rw [dist_comm]
        rw [← hq_eq_real]
        exact this₂
      rw [hq_eq_real]
      have hq_pos : (0 : ℝ) < q s₂ hs₂ := Rat.cast_pos.mpr (hq s₂ hs₂).1
      calc dist s₁ s₂
        _ < (q s₂ hs₂ : ℝ) / 2 + (q s₂ hs₂ : ℝ) / 2 := by linarith [this', hq_pos]
        _ = (q s₂ hs₂ : ℝ) := by ring
    -- Apply the isolation property
    have hdist_ball : s₂ ∈ Metric.ball s₁ (q s₁ hs₁) := by
      rw [Metric.mem_ball, dist_comm]
      exact hdist
    have : s₂ = s₁ := (hq s₁ hs₁).2.2 s₂ hs₂ hdist_ball
    simp [this]
  -- S injects into a countable set, so it's countable
  obtain ⟨f, hf_inj⟩ := h_inj
  have : Countable B := hB_count
  have : Countable ℚ := inferInstance
  have : Countable (B × ℚ) := inferInstance
  have : Function.Injective (fun s : S => f s) := hf_inj
  have : Countable S := this.countable
  exact this.to_set
noncomputable instance : Countable NontrivialZero := by
  -- NontrivialZero is a subtype of ℂ
  -- We proved that zeros of the Riemann zeta function are isolated
  -- Apply isolated_points_countable to the set of nontrivial zeros
  -- The set of values of NontrivialZero
  let S := {z : ℂ | ∃ ρ : NontrivialZero, ρ.val = z}
  -- S is exactly the set of nontrivial zeros in the critical strip
  have hS_eq : S = {z : ℂ | riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} := by
    ext z
    simp only [Set.mem_ofPred]
    constructor
    · intro ⟨ρ, h_eq⟩
      rw [← h_eq]
      exact ρ.prop
    · intro hz
      use ⟨z, hz⟩
  -- Show S is countable using isolated_points_countable
  have hS_countable : S.Countable := by
    rw [hS_eq]
    apply isolated_points_countable
    intro s hs
    -- We proved zeros are isolated
    obtain ⟨ε, hε_pos, h_ball⟩ := zeros_isolated ⟨s, hs⟩
    use ε, hε_pos
    intro t ht ht_ball
    -- If t is in the ball and is a zero in the critical strip, then t = s
    by_cases h : t = s
    · exact h
    · -- If t ≠ s and t is in the ball, then riemannZeta t ≠ 0
      have : riemannZeta t ≠ 0 := h_ball t ht_ball h
      exact absurd ht.1 this
  -- NontrivialZero is countable because it's in bijection with S
  have h_bij : (Set.range (fun ρ : NontrivialZero => ρ.val)) = S := by
    ext z
    simp only [Set.mem_range]
    constructor
    · intro ⟨ρ, h_eq⟩
      exact ⟨ρ, h_eq⟩
    · intro ⟨ρ, h_eq⟩
      exact ⟨ρ, h_eq⟩
  -- The injection from NontrivialZero to ℂ has image S which is countable
  rw [← h_bij] at hS_countable
  -- Use injection from NontrivialZero to the range subtype
  have : Countable (Set.range (fun ρ : NontrivialZero => ρ.val)) := hS_countable.to_subtype
  have h_inj : Function.Injective
      (fun (ρ : NontrivialZero) =>
        (⟨ρ.val, Set.mem_range_self ρ⟩ :
          Set.range (fun (ρ : NontrivialZero) => ρ.val))) := by
    intro ρ₁ ρ₂ h
    -- h says the two subtype elements are equal, so their values are equal
    have h_val :
        (⟨ρ₁.val, Set.mem_range_self ρ₁⟩ :
          Set.range (fun (ρ : NontrivialZero) => ρ.val)).val =
        (⟨ρ₂.val, Set.mem_range_self ρ₂⟩ :
          Set.range (fun (ρ : NontrivialZero) => ρ.val)).val :=
      congrArg Subtype.val h
    have h_val' : ρ₁.val = ρ₂.val := by
      simpa only using h_val
    exact Subtype.ext h_val'
  exact h_inj.countable
noncomputable instance : Countable XiZeroWithMultiplicity := by
  dsimp [XiZeroWithMultiplicity]
  infer_instance
end LiCriterion


