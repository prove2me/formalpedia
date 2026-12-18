-- Prove2me | solution 1 for AuctionDualityCert.theorem_14
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T02:44:11.729722+00:00
-- url     : https://prove2.me/submissions/4cd649e0-adb4-43b6-a66c-7d17de1984ff

import Mathlib
import Definitions.hex_1b.hex_8b.Def_DSICCompComp_Supplement_FlowConservation
import Definitions.hex_74.hex_29.Def_AuctionDualityCert_Grid
import Definitions.hex_68.hex_f5.Def_AuctionDualityCert_Chain


open DSICCompComp.Supplement AuctionDualityCert

namespace ADCCore

variable {n m : ℕ} (E : FiniteSetting n m)

theorem dev_some (v : (k : Fin n) → E.S k) (i : Fin n) (w : E.S i) :
    devProfile E v i (some w) = fun k => some (Function.update v i w k) := by
  funext k
  by_cases h : k = i
  · subst h; simp [devProfile]
  · simp [devProfile, Function.update_of_ne h]

/-- the involution `(v, u) ↦ (update v i u, v i)` -/
def swapEquiv (i : Fin n) : ((k : Fin n) → E.S k) × E.S i ≃ ((k : Fin n) → E.S k) × E.S i where
  toFun p := (Function.update p.1 i p.2, p.1 i)
  invFun p := (Function.update p.1 i p.2, p.1 i)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

theorem sum_swap (i : Fin n) (G : ((k : Fin n) → E.S k) → E.S i → ℝ) :
    ∑ v : (k : Fin n) → E.S k, ∑ u : E.S i, G (Function.update v i u) (v i) =
      ∑ v : (k : Fin n) → E.S k, ∑ w : E.S i, G v w := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (swapEquiv E i) _ _ (fun p => rfl)

theorem jointPMF_pos (v : (k : Fin n) → E.S k) : 0 < jointPMF E v :=
  Finset.prod_pos (fun i _ => E.f_pos i (v i))

/-- utility of truthful bidder `i` at profile `v` -/
def util (sol : LPSolution E) (v : (k : Fin n) → E.S k) (i : Fin n) : ℝ :=
  ∑ j, sol.x (fun k => some (v k)) i j * (v i : Fin m → ℝ) j - sol.p (fun k => some (v k)) i

theorem lagr_i (sol : LPSolution E) (hx0 : ∀ v i j, sol.x (devProfile E v i none) i j = 0)
    (hp0 : ∀ v i, sol.p (devProfile E v i none) i = 0) (lam : DualVar E)
    (hFC : FlowConservation E lam) (i : Fin n) :
    ∑ v, ∑ w, lam i v w * dsicSlack E sol v i w =
      ∑ v, (jointPMF E v * ∑ j, sol.x (fun k => some (v k)) i j * virtualValue E lam v i j
        - jointPMF E v * sol.p (fun k => some (v k)) i) := by
  have h1 : ∀ v, ∑ w, lam i v w * dsicSlack E sol v i w =
      (∑ w, lam i v w) * util E sol v i - ∑ w : E.S i, lam i v (some w) *
        (∑ j, sol.x (fun k => some (Function.update v i w k)) i j * (v i : Fin m → ℝ) j
          - sol.p (fun k => some (Function.update v i w k)) i) := by
    intro v
    rw [Fintype.sum_option, Fintype.sum_option, add_mul, Finset.sum_mul]
    have hn : dsicSlack E sol v i none = util E sol v i := by
      simp [dsicSlack, hx0, hp0, util]
    have hs : ∀ w, dsicSlack E sol v i (some w) = util E sol v i -
        (∑ j, sol.x (fun k => some (Function.update v i w k)) i j * (v i : Fin m → ℝ) j
          - sol.p (fun k => some (Function.update v i w k)) i) := by
      intro w; simp only [dsicSlack, dev_some, util]
    rw [hn]
    simp only [hs, mul_sub, Finset.sum_sub_distrib]
    ring
  simp only [h1, Finset.sum_sub_distrib]
  have h2 := sum_swap E i (fun v w => lam i v (some w) *
        (∑ j, sol.x (fun k => some (Function.update v i w k)) i j * (v i : Fin m → ℝ) j
          - sol.p (fun k => some (Function.update v i w k)) i))
  simp only [Function.update_idem, Function.update_eq_self, Function.update_self] at h2
  rw [← h2, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [hFC i v]
  have hf := (jointPMF_pos E v).ne'
  set X : Fin m → ℝ := fun j => sol.x (fun k => some (v k)) i j with hX
  set pp := sol.p (fun k => some (v k)) i with hpp
  set f := jointPMF E v with hfdef
  set la : E.S i → ℝ := fun u => lam i (Function.update v i u) (some (v i)) with hla
  have hS : ∑ j, X j * ∑ u, la u * ((u : Fin m → ℝ) j - (v i : Fin m → ℝ) j) =
      ∑ u, la u * (∑ j, X j * (u : Fin m → ℝ) j - ∑ j, X j * (v i : Fin m → ℝ) j) := by
    rw [show (∑ u, la u * (∑ j, X j * (u : Fin m → ℝ) j - ∑ j, X j * (v i : Fin m → ℝ) j)) =
        ∑ u, ∑ j, X j * (la u * ((u : Fin m → ℝ) j - (v i : Fin m → ℝ) j)) from
      Finset.sum_congr rfl (fun u _ => by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by ring))]
    simp only [Finset.mul_sum]
    exact Finset.sum_comm
  have hΦ : f * ∑ j, X j * virtualValue E lam v i j =
      f * ∑ j, X j * (v i : Fin m → ℝ) j -
        ∑ u, la u * (∑ j, X j * (u : Fin m → ℝ) j - ∑ j, X j * (v i : Fin m → ℝ) j) := by
    rw [← hS]
    have : ∀ j, X j * virtualValue E lam v i j = X j * (v i : Fin m → ℝ) j -
        f⁻¹ * (X j * ∑ u, la u * ((u : Fin m → ℝ) j - (v i : Fin m → ℝ) j)) := by
      intro j; simp only [virtualValue, hla, hfdef]; ring
    simp only [this]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, mul_sub, mul_inv_cancel_left₀ hf]
  have hutil : util E sol v i = ∑ j, X j * (v i : Fin m → ℝ) j - pp := rfl
  rw [hΦ, add_mul, Finset.sum_mul, add_sub_assoc, ← Finset.sum_sub_distrib, hutil]
  have : ∀ u, lam i (Function.update v i u) (some (v i)) * (∑ j, X j * (v i : Fin m → ℝ) j - pp) -
      lam i (Function.update v i u) (some (v i)) *
        (∑ j, sol.x (fun k => some (v k)) i j * (u : Fin m → ℝ) j - pp)
      = -(la u * (∑ j, X j * (u : Fin m → ℝ) j - ∑ j, X j * (v i : Fin m → ℝ) j)) := by
    intro u; simp only [hla, hX]; ring
  simp only [this, Finset.sum_neg_distrib]
  ring

/-- the Lagrangian identity: revenue + ∑ λ·slack = virtual welfare -/
theorem lagr_identity (sol : LPSolution E) (hx0 : ∀ v i j, sol.x (devProfile E v i none) i j = 0)
    (hp0 : ∀ v i, sol.p (devProfile E v i none) i = 0) (lam : DualVar E)
    (hFC : FlowConservation E lam) :
    lpRevenue E sol + ∑ i, ∑ v, ∑ w, lam i v w * dsicSlack E sol v i w =
      ∑ v, jointPMF E v * ∑ i, ∑ j, sol.x (fun k => some (v k)) i j * virtualValue E lam v i j := by
  simp only [lagr_i E sol hx0 hp0 lam hFC, lpRevenue]
  rw [Finset.sum_comm (γ := Fin n), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  ring

theorem sum_mul_le_posMax {x a : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i ≤ 1) :
    ∑ i, x i * a i ≤ max 0 (⨆ i, a i) := by
  have hM : ∀ i, a i ≤ max 0 (⨆ i, a i) :=
    fun i => le_trans (le_ciSup (Finite.bddAbove_range _) i) (le_max_right _ _)
  calc ∑ i, x i * a i ≤ ∑ i, x i * max 0 (⨆ i, a i) :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hM i) (hx i))
    _ = (∑ i, x i) * max 0 (⨆ i, a i) := by rw [Finset.sum_mul]
    _ ≤ 1 * max 0 (⨆ i, a i) := mul_le_mul_of_nonneg_right hs (le_max_left _ _)
    _ = _ := one_mul _

theorem welfare_le_posMaxSum (X Φ : Fin n → Fin m → ℝ) (hx : ∀ i j, 0 ≤ X i j)
    (hs : ∀ j, ∑ i, X i j ≤ 1) :
    ∑ i, ∑ j, X i j * Φ i j ≤ posMaxSum Φ := by
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum (fun j _ => sum_mul_le_posMax (fun i => hx i j) (hs j))

/-- approximate Lagrangian bound: revenue ≤ virtual welfare + ∑ λ·e whenever -slack ≤ e -/
theorem rev_le_of_slack (sol : LPSolution E) (hx0 : ∀ v i j, sol.x (devProfile E v i none) i j = 0)
    (hp0 : ∀ v i, sol.p (devProfile E v i none) i = 0) (lam : DualVar E)
    (hnn : ∀ i v w, 0 ≤ lam i v w) (hFC : FlowConservation E lam)
    (e : (i : Fin n) → ((k : Fin n) → E.S k) → Option (E.S i) → ℝ)
    (he : ∀ i v w, - dsicSlack E sol v i w ≤ e i v w) :
    lpRevenue E sol ≤
      ∑ v, jointPMF E v * ∑ i, ∑ j, sol.x (fun k => some (v k)) i j * virtualValue E lam v i j
        + ∑ i, ∑ v, ∑ w, lam i v w * e i v w := by
  rw [← lagr_identity E sol hx0 hp0 lam hFC]
  have : - ∑ i, ∑ v, ∑ w, lam i v w * dsicSlack E sol v i w ≤ ∑ i, ∑ v, ∑ w, lam i v w * e i v w := by
    have h : ∑ i, ∑ v, ∑ w, lam i v w * (- dsicSlack E sol v i w) ≤
        ∑ i, ∑ v, ∑ w, lam i v w * e i v w := by
      gcongr with i _ v _ w _
      · exact hnn i v w
      · exact he i v w
    simp only [mul_neg, Finset.sum_neg_distrib] at h
    exact h
  linarith

theorem virtualWelfare_le_dualObjective (sol : LPSolution E) (h : InP E sol) (lam : DualVar E) :
    ∑ v, jointPMF E v * ∑ i, ∑ j, sol.x (fun k => some (v k)) i j * virtualValue E lam v i j ≤
      dualObjective E lam := by
  unfold dualObjective
  refine Finset.sum_le_sum (fun v _ => mul_le_mul_of_nonneg_left ?_ (jointPMF_pos E v).le)
  exact welfare_le_posMaxSum _ _ (fun i j => h.2.1 v i j) (fun j => h.1 v j)

theorem weak_duality (sol : LPSolution E) (h : InPPlus E sol) (lam : DualVar E)
    (hnn : ∀ i v w, 0 ≤ lam i v w) (hFC : FlowConservation E lam) :
    lpRevenue E sol ≤ dualObjective E lam := by
  have h1 := rev_le_of_slack E sol h.1.2.2.1 h.1.2.2.2 lam hnn hFC (fun _ _ _ => 0)
    (fun i v w => by have := h.2 v i w; linarith)
  simp only [mul_zero, Finset.sum_const_zero, add_zero] at h1
  exact h1.trans (virtualWelfare_le_dualObjective E sol h.1 lam)

/-- the trivial flow-conserving dual: all mass straight to the sink -/
noncomputable def sinkDual : DualVar E := fun _ v w =>
  match w with
  | none => jointPMF E v
  | some _ => 0

theorem sinkDual_nonneg : ∀ i v w, 0 ≤ sinkDual E i v w := by
  intro i v w; cases w <;> simp [sinkDual, (jointPMF_pos E v).le]

theorem sinkDual_fc : FlowConservation E (sinkDual E) := by
  intro i v; simp [sinkDual, Fintype.sum_option]

def zeroSol : LPSolution E := ⟨fun _ _ _ => 0, fun _ _ => 0⟩

theorem zeroSol_mem : InPPlus E (zeroSol E) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> intros <;> simp [zeroSol, dsicSlack]

theorem revSet_bdd : BddAbove {r | ∃ sol : LPSolution E, InPPlus E sol ∧ lpRevenue E sol = r} := by
  refine ⟨dualObjective E (sinkDual E), ?_⟩
  rintro r ⟨sol, hs, rfl⟩
  exact weak_duality E sol hs _ (sinkDual_nonneg E) (sinkDual_fc E)

theorem le_discreteRev (sol : LPSolution E) (h : InPPlus E sol) : lpRevenue E sol ≤ discreteRev E :=
  le_csSup (revSet_bdd E) ⟨sol, h, rfl⟩

theorem discreteRev_le (B : ℝ) (h : ∀ sol : LPSolution E, InPPlus E sol → lpRevenue E sol ≤ B) :
    discreteRev E ≤ B :=
  csSup_le ⟨_, zeroSol E, zeroSol_mem E, rfl⟩ (by rintro r ⟨sol, hs, rfl⟩; exact h sol hs)

theorem discreteRev_le_dualObjective (lam : DualVar E) (hnn : ∀ i v w, 0 ≤ lam i v w)
    (hFC : FlowConservation E lam) : discreteRev E ≤ dualObjective E lam :=
  discreteRev_le E _ (fun sol hs => weak_duality E sol hs lam hnn hFC)

end ADCCore


open Matrix DSICCompComp.Supplement AuctionDualityCert

namespace ADCChain

section generic
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
set_option linter.unusedSectionVars false

/-- a substochastic-with-leak matrix: if `x = Pᵀ x` then `x = 0` -/
theorem fix_eq_zero (P : Matrix ι ι ℝ) (ε : ℝ) (hε : 0 < ε) (hP : ∀ u w, 0 ≤ P u w)
    (hrow : ∀ u, ∑ w, P u w ≤ 1 - ε) (x : ι → ℝ) (hx : x = Pᵀ *ᵥ x) : x = 0 := by
  have habs : ∀ u, |x u| ≤ ∑ w, P w u * |x w| := by
    intro u
    have : x u = ∑ w, P w u * x w := by
      conv_lhs => rw [hx]
      simp [mulVec, dotProduct, transpose_apply]
    rw [this]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [abs_mul, abs_of_nonneg (hP w u)]
  have hsum : ∑ u, |x u| ≤ (1 - ε) * ∑ u, |x u| := by
    calc ∑ u, |x u| ≤ ∑ u, ∑ w, P w u * |x w| := Finset.sum_le_sum (fun u _ => habs u)
      _ = ∑ w, |x w| * ∑ u, P w u := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun w _ => ?_)
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun u _ => by ring)
      _ ≤ ∑ w, |x w| * (1 - ε) :=
        Finset.sum_le_sum (fun w _ => mul_le_mul_of_nonneg_left (hrow w) (abs_nonneg _))
      _ = (1 - ε) * ∑ u, |x u| := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
  have h0 : ∑ u, |x u| ≤ 0 := by
    have := Finset.sum_nonneg (fun u (_ : u ∈ Finset.univ) => abs_nonneg (x u))
    nlinarith
  funext u
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => abs_nonneg (x u))).1
    (le_antisymm h0 (Finset.sum_nonneg (fun u _ => abs_nonneg (x u)))) u (Finset.mem_univ u)
  simpa using this

theorem isUnit_one_sub (P : Matrix ι ι ℝ) (ε : ℝ) (hε : 0 < ε) (hP : ∀ u w, 0 ≤ P u w)
    (hrow : ∀ u, ∑ w, P u w ≤ 1 - ε) : IsUnit (1 - Pᵀ) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  have h : (1 - Pᵀ) *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
  have : x - y = Pᵀ *ᵥ (x - y) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h
    exact sub_eq_zero.1 h
  exact sub_eq_zero.1 (fix_eq_zero P ε hε hP hrow _ this)

theorem solve_eq (P : Matrix ι ι ℝ) (ε : ℝ) (hε : 0 < ε) (hP : ∀ u w, 0 ≤ P u w)
    (hrow : ∀ u, ∑ w, P u w ≤ 1 - ε) (ν : ι → ℝ) :
    (1 - Pᵀ)⁻¹ *ᵥ ν = ν + Pᵀ *ᵥ ((1 - Pᵀ)⁻¹ *ᵥ ν) := by
  have hu := isUnit_one_sub P ε hε hP hrow
  have hdet : IsUnit (1 - Pᵀ).det := (Matrix.isUnit_iff_isUnit_det _).1 hu
  have h1 : (1 - Pᵀ) *ᵥ ((1 - Pᵀ)⁻¹ *ᵥ ν) = ν := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h1
  exact sub_eq_iff_eq_add.1 h1

theorem solve_unique (P : Matrix ι ι ℝ) (ε : ℝ) (hε : 0 < ε) (hP : ∀ u w, 0 ≤ P u w)
    (hrow : ∀ u, ∑ w, P u w ≤ 1 - ε) (ν μ : ι → ℝ) (hμ : μ = ν + Pᵀ *ᵥ μ) :
    μ = (1 - Pᵀ)⁻¹ *ᵥ ν := by
  have h2 := solve_eq P ε hε hP hrow ν
  set μ0 := (1 - Pᵀ)⁻¹ *ᵥ ν
  have : μ - μ0 = Pᵀ *ᵥ (μ - μ0) := by
    rw [Matrix.mulVec_sub]
    nth_rewrite 1 [hμ]; nth_rewrite 1 [h2]; abel
  exact sub_eq_zero.1 (fix_eq_zero P ε hε hP hrow _ this)

theorem solve_nonneg (P : Matrix ι ι ℝ) (ε : ℝ) (hε : 0 < ε) (hP : ∀ u w, 0 ≤ P u w)
    (hrow : ∀ u, ∑ w, P u w ≤ 1 - ε) (ν μ : ι → ℝ) (hν : ∀ u, 0 ≤ ν u)
    (hμ : μ = ν + Pᵀ *ᵥ μ) : ∀ u, 0 ≤ μ u := by
  classical
  by_contra hneg
  push Not at hneg
  set N := Finset.univ.filter (fun u => μ u < 0) with hN
  have hNne : N.Nonempty := by
    obtain ⟨u, hu⟩ := hneg; exact ⟨u, by simp [hN, hu]⟩
  have hcomp : ∀ u, μ u = ν u + ∑ w, P w u * μ w := by
    intro u
    conv_lhs => rw [hμ]
    simp [mulVec, dotProduct, transpose_apply]
  have hlow : ∀ u, ∑ w ∈ N, P w u * μ w ≤ μ u := by
    intro u
    rw [hcomp u]
    have : ∑ w ∈ N, P w u * μ w ≤ ∑ w, P w u * μ w := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun w => μ w < 0)]
      have : 0 ≤ ∑ w ∈ Finset.univ.filter (fun w => ¬ μ w < 0), P w u * μ w :=
        Finset.sum_nonneg (fun w hw => mul_nonneg (hP w u) (by simp at hw; linarith))
      rw [hN]; linarith
    linarith [hν u]
  set S := ∑ u ∈ N, μ u
  have hS : S < 0 := Finset.sum_neg (fun u hu => by simp [hN] at hu; exact hu) hNne
  have hge : (1 - ε) * S ≤ S := by
    calc (1 - ε) * S = ∑ w ∈ N, μ w * (1 - ε) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
      _ ≤ ∑ w ∈ N, μ w * ∑ u ∈ N, P w u := by
          refine Finset.sum_le_sum (fun w hw => ?_)
          have hw' : μ w < 0 := by simp [hN] at hw; exact hw
          have : ∑ u ∈ N, P w u ≤ 1 - ε :=
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun u _ _ => hP w u)).trans (hrow w)
          nlinarith
      _ = ∑ u ∈ N, ∑ w ∈ N, P w u * μ w := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun w _ => ?_)
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
      _ ≤ S := Finset.sum_le_sum (fun u _ => hlow u)
  nlinarith

end generic

variable {n m : ℕ} (E : FiniteSetting n m)

theorem chainInflow_nonneg (i : Fin n) (v : (k : Fin n) → E.S k) (u : E.S i) :
    0 ≤ chainInflow E i v u := by
  unfold chainInflow jointPMF
  exact Finset.prod_nonneg (fun k _ => (E.f_pos k _).le)

theorem chainInflow_update (i : Fin n) (v : (k : Fin n) → E.S k) (u : E.S i) :
    chainInflow E i (Function.update v i u) = chainInflow E i v := by
  funext w; simp [chainInflow, Function.update_idem]

theorem main {n m : ℕ} (E : FiniteSetting n m)
    (P : (i : Fin n) → ((k : Fin n) → E.S k) → Matrix (E.S i) (E.S i) ℝ)
    (al : (i : Fin n) → ((k : Fin n) → E.S k) → E.S i → ℝ) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hP : ∀ i v u w, 0 ≤ P i v u w) (hrow : ∀ i v u, ∑ w, P i v u w = 1 - al i v u)
    (hal : ∀ i v u, ε ≤ al i v u)
    (hdep : ∀ i v u, P i (Function.update v i u) = P i v ∧ al i (Function.update v i u) = al i v) :
    (∀ i v, IsUnit (1 - (P i v)ᵀ)) ∧
      (∀ i v, chainOutflow E P i v = chainInflow E i v + (P i v)ᵀ *ᵥ chainOutflow E P i v) ∧
      (∀ i v (μ : E.S i → ℝ), μ = chainInflow E i v + (P i v)ᵀ *ᵥ μ → μ = chainOutflow E P i v) ∧
      (∀ i v u, 0 ≤ chainOutflow E P i v u) ∧
      (∀ i v w, 0 ≤ chainDual E P al i v w) ∧
      FlowConservation E (chainDual E P al) := by
  have hrow' : ∀ i v u, ∑ w, P i v u w ≤ 1 - ε := fun i v u => by rw [hrow]; linarith [hal i v u]
  have h1 : ∀ i v, IsUnit (1 - (P i v)ᵀ) := fun i v => isUnit_one_sub _ ε hε0 (hP i v) (hrow' i v)
  have h2 : ∀ i v, chainOutflow E P i v = chainInflow E i v + (P i v)ᵀ *ᵥ chainOutflow E P i v :=
    fun i v => solve_eq _ ε hε0 (hP i v) (hrow' i v) _
  have h4 : ∀ i v u, 0 ≤ chainOutflow E P i v u := fun i v =>
    solve_nonneg _ ε hε0 (hP i v) (hrow' i v) _ _ (chainInflow_nonneg E i v) (h2 i v)
  have hal0 : ∀ i v u, 0 ≤ al i v u := fun i v u => by linarith [hal i v u]
  refine ⟨h1, h2, fun i v μ hμ => solve_unique _ ε hε0 (hP i v) (hrow' i v) _ _ hμ, h4, ?_, ?_⟩
  · intro i v w
    cases w with
    | none => exact mul_nonneg (h4 i v _) (hal0 i v _)
    | some w => exact mul_nonneg (h4 i v _) (hP i v _ _)
  · intro i v
    have hout : ∀ u, chainOutflow E P i (Function.update v i u) = chainOutflow E P i v := by
      intro u; simp only [chainOutflow, chainInflow_update, (hdep i v u).1]
    rw [Fintype.sum_option]
    simp only [chainDual, Function.update_self, hout, (hdep i v _).1]
    rw [← Finset.mul_sum, ← mul_add, hrow, show al i v (v i) + (1 - al i v (v i)) = 1 by ring, mul_one]
    conv_lhs => rw [h2 i v]
    simp only [Pi.add_apply, mulVec, dotProduct, transpose_apply, chainInflow,
      Function.update_eq_self]
    congr 1
    exact Finset.sum_congr rfl (fun u _ => by ring)

end ADCChain

namespace ADCChain

variable {n m : ℕ} (E : FiniteSetting n m)

theorem sum_jointPMF : ∑ v : (k : Fin n) → E.S k, jointPMF E v = 1 := by
  unfold jointPMF
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one (fun i _ => E.f_sum i)

/-- averaging over the `i`-th coordinate -/
theorem sum_diag (i : Fin n) (g : ((k : Fin n) → E.S k) → E.S i → ℝ)
    (hg : ∀ v u, g (Function.update v i u) = g v) :
    (Fintype.card (E.S i) : ℝ) * ∑ v, g v (v i) = ∑ v, ∑ w, g v w := by
  have h := ADCCore.sum_swap E i g
  rw [← h]
  simp only [hg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]

theorem card_pos (i : Fin n) : 0 < Fintype.card (E.S i) := by
  rw [Fintype.card_pos_iff]
  by_contra h
  rw [not_nonempty_iff] at h
  have := E.f_sum i
  simp at this

theorem inflow_bound (hn : 0 < n)
    (P : (i : Fin n) → ((k : Fin n) → E.S k) → Matrix (E.S i) (E.S i) ℝ)
    (al : (i : Fin n) → ((k : Fin n) → E.S k) → E.S i → ℝ) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hP : ∀ i v u w, 0 ≤ P i v u w) (hrow : ∀ i v u, ∑ w, P i v u w = 1 - al i v u)
    (hal : ∀ i v u, ε ≤ al i v u)
    (hdep : ∀ i v u, P i (Function.update v i u) = P i v ∧ al i (Function.update v i u) = al i v) :
    ∑ t : (k : Fin n) → E.S k, jointPMF E t * (⨆ i, inflowRatio E (chainDual E P al) t i) ≤
      n * (1 - ε) / ε := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨_, h2, _, h4, h5, _⟩ := main E P al ε hε0 hε1 hP hrow hal hdep
  set lam := chainDual E P al
  have hout : ∀ i v u, chainOutflow E P i (Function.update v i u) = chainOutflow E P i v := by
    intro i v u; simp only [chainOutflow, chainInflow_update, (hdep i v u).1]
  -- inflow at t for bidder i
  have hinf : ∀ i t, ∑ u : E.S i, lam i (Function.update t i u) (some (t i)) =
      chainOutflow E P i t (t i) - chainInflow E i t (t i) := by
    intro i t
    have := congrFun (h2 i t) (t i)
    simp only [Pi.add_apply, mulVec, dotProduct, transpose_apply] at this
    rw [this]
    simp only [lam, chainDual, Function.update_self, hout, (hdep i t _).1]
    ring_nf
    exact Finset.sum_congr rfl (fun u _ => by ring)
  have hα0 : ∀ t i, 0 ≤ inflowRatio E lam t i := fun t i =>
    mul_nonneg (inv_nonneg.2 (ADCCore.jointPMF_pos E t).le)
      (Finset.sum_nonneg (fun u _ => h5 i _ _))
  have hsup : ∀ t, (⨆ i, inflowRatio E lam t i) ≤ ∑ i, inflowRatio E lam t i := fun t =>
    ciSup_le (fun i => Finset.single_le_sum (fun k _ => hα0 t k) (Finset.mem_univ i))
  -- per-(i, v) sum bound
  have hper : ∀ i v, ∑ w, (chainOutflow E P i v w - chainInflow E i v w) ≤
      (1 - ε) / ε * ∑ w, chainInflow E i v w := by
    intro i v
    set μ := chainOutflow E P i v
    set ν := chainInflow E i v
    have hcomp : ∀ u, μ u = ν u + ∑ w, P i v w u * μ w := by
      intro u
      have := congrFun (h2 i v) u
      simp only [Pi.add_apply, mulVec, dotProduct, transpose_apply] at this
      exact this
    have hsμ : ∑ u, μ u ≤ ∑ u, ν u + (1 - ε) * ∑ u, μ u := by
      calc ∑ u, μ u = ∑ u, ν u + ∑ w, μ w * ∑ u, P i v w u := by
            rw [Finset.sum_congr rfl (fun u _ => hcomp u), Finset.sum_add_distrib]
            congr 1
            rw [Finset.sum_comm]
            simp only [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun u _ => by ring))
        _ ≤ ∑ u, ν u + ∑ w, μ w * (1 - ε) := by
            gcongr with w
            · exact h4 i v w
            · rw [hrow]; linarith [hal i v w]
        _ = _ := by rw [Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [Finset.sum_sub_distrib]
    have : ε * ∑ u, μ u ≤ ∑ u, ν u := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hε0]
    nlinarith
  calc ∑ t, jointPMF E t * (⨆ i, inflowRatio E lam t i)
      ≤ ∑ t, jointPMF E t * ∑ i, inflowRatio E lam t i :=
        Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left (hsup t)
          (ADCCore.jointPMF_pos E t).le)
    _ = ∑ t, ∑ i, (chainOutflow E P i t (t i) - chainInflow E i t (t i)) := by
        refine Finset.sum_congr rfl (fun t _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [← hinf i t, inflowRatio, ← mul_assoc, mul_inv_cancel₀ (ADCCore.jointPMF_pos E t).ne',
          one_mul]
    _ = ∑ i, ∑ t, (chainOutflow E P i t (t i) - chainInflow E i t (t i)) := Finset.sum_comm
    _ ≤ ∑ _i : Fin n, (1 - ε) / ε := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        have hc := card_pos E i
        have hA := sum_diag E i (fun v w => chainOutflow E P i v w - chainInflow E i v w)
          (fun v u => by simp only [hout, chainInflow_update])
        have hB := sum_diag E i (fun v w => chainInflow E i v w)
          (fun v u => by simp only [chainInflow_update])
        have hν : ∑ v : (k : Fin n) → E.S k, chainInflow E i v (v i) = 1 := by
          simp only [chainInflow, Function.update_eq_self]; exact sum_jointPMF E
        have hcR : (0 : ℝ) < Fintype.card (E.S i) := by exact_mod_cast hc
        have : (Fintype.card (E.S i) : ℝ) *
            ∑ v : (k : Fin n) → E.S k, (chainOutflow E P i v (v i) - chainInflow E i v (v i)) ≤
            (Fintype.card (E.S i) : ℝ) * ((1 - ε) / ε) := by
          rw [hA]
          calc _ ≤ ∑ v : (k : Fin n) → E.S k, (1 - ε) / ε * ∑ w, chainInflow E i v w :=
                Finset.sum_le_sum (fun v _ => hper i v)
            _ = (1 - ε) / ε * ((Fintype.card (E.S i) : ℝ) * ∑ v, chainInflow E i v (v i)) := by
                rw [hB, Finset.mul_sum]
            _ = _ := by rw [hν]; ring
        exact le_of_mul_le_mul_left this hcR
    _ = n * (1 - ε) / ε := by simp; ring

end ADCChain


open MeasureTheory Set AuctionDualityCert

namespace ADCGrid

theorem roundUp_bounds {Δ : ℝ} (hΔ : 0 < Δ) {x : ℝ} (hx : 0 ≤ x) :
    roundUp Δ x - Δ ≤ x ∧ x ≤ roundUp Δ x := by
  unfold roundUp
  set c := ⌈x / Δ⌉ with hc
  have h1 : x / Δ ≤ c := Int.le_ceil _
  have h2 : (c : ℝ) - 1 < x / Δ := by
    have := Int.ceil_lt_add_one (x / Δ); linarith
  rw [div_le_iff₀ hΔ] at h1
  rw [lt_div_iff₀ hΔ] at h2
  rcases le_total c 1 with h | h
  · rw [max_eq_left h]
    have : (c : ℝ) ≤ 1 := by exact_mod_cast h
    constructor <;> push_cast <;> nlinarith
  · rw [max_eq_right h]
    constructor <;> nlinarith

theorem roundUp_of_mem {Δ : ℝ} (hΔ : 0 < Δ) (k : ℕ) (hk : 1 ≤ k) {x : ℝ}
    (h1 : k * Δ - Δ < x) (h2 : x ≤ k * Δ) : roundUp Δ x = k * Δ := by
  unfold roundUp
  have hc : ⌈x / Δ⌉ = (k : ℤ) := by
    rw [Int.ceil_eq_iff]
    constructor
    · rw [lt_div_iff₀ hΔ]; push_cast; nlinarith
    · rw [div_le_iff₀ hΔ]; push_cast; linarith
  rw [hc, max_eq_right (by exact_mod_cast hk)]
  push_cast; ring

theorem roundUp_grid {Δ : ℝ} (hΔ : 0 < Δ) (ρ : ℕ) (hρ : 1 ≤ ρ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ ρ * Δ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ ρ ∧ roundUp Δ x = k * Δ := by
  set c := ⌈x / Δ⌉ with hc
  have h1 : x / Δ ≤ c := Int.le_ceil _
  have hc0 : 0 ≤ c := Int.ceil_nonneg (div_nonneg hx0 hΔ.le)
  have hcρ : c ≤ ρ := by
    rw [Int.ceil_le]; rw [div_le_iff₀ hΔ]; push_cast; linarith
  refine ⟨(max 1 c).toNat, ?_, ?_, ?_⟩
  · omega
  · omega
  · unfold roundUp
    rw [← hc]
    have : ((max 1 c).toNat : ℤ) = max 1 c := Int.toNat_of_nonneg (by omega)
    rw [show (((max 1 c).toNat : ℕ) : ℝ) = (((max 1 c).toNat : ℤ) : ℝ) by norm_cast, this]
    ring

variable {m : ℕ} {vmax : ℝ} {ρ : ℕ}

theorem grid_coord {t : Fin m → ℝ} (ht : t ∈ gridPts m vmax ρ) (j : Fin m) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ ρ ∧ t j = k * (vmax / ρ) := ht j

/-- the coordinate box squeeze of a per-bidder cell -/
theorem cell_squeeze (hv : 0 < vmax) (hρ : 1 ≤ ρ) {t : Fin m → ℝ} (ht : t ∈ gridPts m vmax ρ) :
    (Set.pi univ fun j => Ioc (t j - vmax / ρ) (t j)) ⊆ cell m vmax ρ t ∧
      cell m vmax ρ t ⊆ Set.pi univ fun j => Icc (t j - vmax / ρ) (t j) := by
  have hΔ : 0 < vmax / ρ := div_pos hv (by exact_mod_cast hρ)
  have hρΔ : (ρ : ℝ) * (vmax / ρ) = vmax := by
    field_simp
  constructor
  · intro u hu
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioc] at hu
    refine ⟨fun j => ?_, ?_⟩
    · obtain ⟨k, hk1, hkρ, hk⟩ := ht j
      have := hu j; rw [hk] at this
      have hkr : (k : ℝ) ≤ ρ := by exact_mod_cast hkρ
      have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      constructor <;> nlinarith [this.1, this.2]
    · funext j
      obtain ⟨k, hk1, hkρ, hk⟩ := ht j
      have := hu j; rw [hk] at this
      simp only [roundVec]; rw [hk]
      exact roundUp_of_mem hΔ k hk1 this.1 this.2
  · intro u hu
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
    intro j
    have h0 := (hu.1 j).1
    have hr := congrFun hu.2 j
    simp only [roundVec] at hr
    have := roundUp_bounds hΔ h0
    rw [hr] at this
    constructor <;> linarith [this.1, this.2]

theorem roundVec_mem_grid (hv : 0 < vmax) (hρ : 1 ≤ ρ) {u : Fin m → ℝ} (hu : u ∈ valSet m vmax) :
    roundVec (vmax / ρ) u ∈ gridPts m vmax ρ := by
  have hΔ : 0 < vmax / ρ := div_pos hv (by exact_mod_cast hρ)
  have hρΔ : (ρ : ℝ) * (vmax / ρ) = vmax := by field_simp
  intro j
  obtain ⟨k, hk1, hkρ, hk⟩ := roundUp_grid hΔ ρ hρ (hu j).1 (by rw [hρΔ]; exact (hu j).2)
  exact ⟨k, hk1, hkρ, hk⟩

theorem mem_cell_roundVec {u : Fin m → ℝ} (hu : u ∈ valSet m vmax) :
    u ∈ cell m vmax ρ (roundVec (vmax / ρ) u) := ⟨hu, rfl⟩

theorem measurable_roundUp (Δ : ℝ) : Measurable (roundUp Δ) := by
  have : roundUp Δ = (fun z : ℤ => Δ * ((max 1 z : ℤ) : ℝ)) ∘ (fun x : ℝ => ⌈x / Δ⌉) := rfl
  rw [this]
  exact (measurable_of_countable _).comp (Int.measurable_ceil.comp (measurable_id.div_const Δ))

theorem measurable_roundVec (Δ : ℝ) : Measurable (roundVec (m := m) Δ) :=
  measurable_pi_lambda _ (fun j => (measurable_roundUp Δ).comp (measurable_pi_apply j))

theorem measurableSet_valSet : MeasurableSet (valSet m vmax) := by
  have : valSet m vmax = Set.pi univ (fun _ => Icc 0 vmax) := by
    ext u; simp only [valSet, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies, Set.mem_setOf_eq]
  rw [this]; exact MeasurableSet.univ_pi (fun _ => measurableSet_Icc)

theorem measurableSet_cell (t : Fin m → ℝ) : MeasurableSet (cell m vmax ρ t) :=
  measurableSet_valSet.inter ((measurable_roundVec _) (measurableSet_singleton t))

theorem ae_eq_of_squeeze {α : Type*} [MeasurableSpace α] {μ : Measure α} {s t u : Set α}
    (hst : s ⊆ t) (htu : t ⊆ u) (hsu : s =ᵐ[μ] u) : t =ᵐ[μ] u := by
  rw [ae_eq_set] at hsu ⊢
  refine ⟨by rw [Set.diff_eq_empty.2 htu]; simp, measure_mono_null ?_ hsu.2⟩
  exact Set.diff_subset_diff_right hst

/-- a per-bidder cell is a.e. the closed box `[t - Δ, t]` -/
theorem cell_ae (hv : 0 < vmax) (hρ : 1 ≤ ρ) {t : Fin m → ℝ} (ht : t ∈ gridPts m vmax ρ) :
    cell m vmax ρ t =ᵐ[volume] Set.pi univ fun j => Icc (t j - vmax / ρ) (t j) := by
  obtain ⟨h1, h2⟩ := cell_squeeze hv hρ ht
  refine ae_eq_of_squeeze h1 h2 ?_
  rw [volume_pi]
  exact Measure.ae_eq_set_pi (fun j _ => Ioc_ae_eq_Icc)

theorem volume_cell (hv : 0 < vmax) (hρ : 1 ≤ ρ) {t : Fin m → ℝ} (ht : t ∈ gridPts m vmax ρ) :
    volume (cell m vmax ρ t) = ENNReal.ofReal (vmax / ρ) ^ m := by
  rw [measure_congr (cell_ae hv hρ ht), volume_pi_pi]
  simp [Real.volume_Icc]

theorem profileCell_eq_pi (n : ℕ) (w : Fin n → Fin m → ℝ) :
    profileCell n m vmax ρ w = Set.pi univ fun k => cell m vmax ρ (w k) := by
  ext v; simp [profileCell]

theorem profileCell_ae {n : ℕ} (hv : 0 < vmax) (hρ : 1 ≤ ρ) {w : Fin n → Fin m → ℝ}
    (hw : ∀ k, w k ∈ gridPts m vmax ρ) :
    profileCell n m vmax ρ w =ᵐ[volume]
      Set.pi univ fun k => Set.pi univ fun j => Icc (w k j - vmax / ρ) (w k j) := by
  rw [profileCell_eq_pi, volume_pi]
  exact Measure.ae_eq_set_pi (fun k _ => cell_ae hv hρ (hw k))

theorem measurableSet_profileCell {n : ℕ} (w : Fin n → Fin m → ℝ) :
    MeasurableSet (profileCell n m vmax ρ w) := by
  rw [profileCell_eq_pi]; exact MeasurableSet.univ_pi (fun k => measurableSet_cell _)

theorem volume_profileCell {n : ℕ} (hv : 0 < vmax) (hρ : 1 ≤ ρ) {w : Fin n → Fin m → ℝ}
    (hw : ∀ k, w k ∈ gridPts m vmax ρ) :
    volume (profileCell n m vmax ρ w) = (ENNReal.ofReal (vmax / ρ) ^ m) ^ n := by
  rw [profileCell_eq_pi, volume_pi_pi]
  simp [volume_cell hv hρ (hw _)]

section uniform
variable {n : ℕ}

theorem cellMass_uniform (M : ValueModel n m) (hU : IsUniform M) (hρ : 1 ≤ ρ) (i : Fin n)
    {t : Fin m → ℝ} (ht : t ∈ gridPts m M.vmax ρ) : cellMass M ρ i t = ((ρ : ℝ) ^ m)⁻¹ := by
  unfold cellMass
  have hv := M.vmax_pos
  have hc : ∫⁻ u in cell m M.vmax ρ t, ENNReal.ofReal (M.f i u) =
      ∫⁻ u in cell m M.vmax ρ t, ENNReal.ofReal ((M.vmax ^ m)⁻¹) :=
    setLIntegral_congr_fun (measurableSet_cell t) (fun u hu => by rw [hU i u hu.1])
  rw [hc, setLIntegral_const, volume_cell hv hρ ht, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
  have hρ' : (0 : ℝ) < ρ := by exact_mod_cast hρ
  rw [div_pow, ← mul_div_assoc, inv_mul_cancel₀ (by positivity), one_div]

theorem discretization_uniform (M : ValueModel n m) (hU : IsUniform M) (hρ : 1 ≤ ρ)
    (E : DSICCompComp.Supplement.FiniteSetting n m) (hE : IsDiscretization M ρ E) :
    (∀ i, (↑(E.S i) : Set (Fin m → ℝ)) = gridPts m M.vmax ρ) ∧
      ∀ i (t : E.S i), E.f i t = ((ρ : ℝ) ^ m)⁻¹ := by
  have hρ' : (0 : ℝ) < ρ := by exact_mod_cast hρ
  constructor
  · intro i
    rw [hE.1 i]
    ext t
    simp only [Set.mem_setOf_eq, and_iff_left_iff_imp]
    intro ht
    rw [cellMass_uniform M hU hρ i ht]; positivity
  · intro i t
    have ht : (t : Fin m → ℝ) ∈ gridPts m M.vmax ρ := by
      have := t.2; rw [← Finset.mem_coe, hE.1 i] at this; exact this.1
    rw [hE.2 i t, cellMass_uniform M hU hρ i ht]

end uniform

end ADCGrid


open MeasureTheory Measure Set

namespace ADCSwap

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Type*} [MeasurableSpace X]
set_option linter.unusedSectionVars false

/-- `(v, a) ↦ (update v i a, v i)` -/
def swapUpd (i : ι) (p : (ι → X) × X) : (ι → X) × X := (Function.update p.1 i p.2, p.1 i)

theorem swapUpd_swapUpd (i : ι) (p : (ι → X) × X) : swapUpd i (swapUpd i p) = p := by
  ext <;> simp [swapUpd]

theorem measurable_swapUpd (i : ι) : Measurable (swapUpd (X := X) i) := by
  unfold swapUpd
  refine Measurable.prodMk ?_ ((measurable_pi_apply i).comp measurable_fst)
  refine measurable_pi_lambda _ (fun k => ?_)
  by_cases h : k = i
  · subst h; simpa using measurable_snd
  · simp only [Function.update_of_ne h]; exact (measurable_pi_apply k).comp measurable_fst

def swapEquiv (i : ι) : (ι → X) × X ≃ᵐ (ι → X) × X where
  toFun := swapUpd i
  invFun := swapUpd i
  left_inv p := swapUpd_swapUpd i p
  right_inv p := swapUpd_swapUpd i p
  measurable_toFun := measurable_swapUpd i
  measurable_invFun := measurable_swapUpd i

theorem preimage_rect (i : ι) (S : ι → Set X) (t : Set X) :
    swapUpd i ⁻¹' (univ.pi S ×ˢ t) = univ.pi (Function.update S i t) ×ˢ S i := by
  ext ⟨v, a⟩
  simp only [swapUpd, mem_preimage, mem_prod, mem_pi, mem_univ, true_implies]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun k => ?_, by simpa using h1 i⟩
    by_cases hk : k = i
    · subst hk; simpa using h2
    · have := h1 k; simpa [Function.update_of_ne hk] using this
  · rintro ⟨h1, h2⟩
    refine ⟨fun k => ?_, by simpa using h1 i⟩
    by_cases hk : k = i
    · subst hk; simpa using h2
    · have := h1 k; simpa [Function.update_of_ne hk] using this

theorem measurePreserving_swapUpd (μ : Measure X) [SigmaFinite μ] (i : ι) :
    MeasurePreserving (swapUpd i) ((Measure.pi fun _ : ι => μ).prod μ)
      ((Measure.pi fun _ : ι => μ).prod μ) where
  measurable := measurable_swapUpd i
  map_eq := by
    refine (FiniteSpanningSetsIn.ext ?_ (isPiSystem_pi.prod MeasurableSpace.isPiSystem_measurableSet)
      ((FiniteSpanningSetsIn.pi fun _ => μ.toFiniteSpanningSetsIn).prod
        μ.toFiniteSpanningSetsIn) ?_).symm
    · refine (generateFrom_eq_prod generateFrom_pi MeasurableSpace.generateFrom_measurableSet ?_ ?_).symm
      · exact (FiniteSpanningSetsIn.pi (fun _ => μ.toFiniteSpanningSetsIn)).isCountablySpanning
      · exact μ.toFiniteSpanningSetsIn.isCountablySpanning
    · rintro _ ⟨s, ⟨S, hS, rfl⟩, t, ht, rfl⟩
      have hS' : ∀ k, MeasurableSet (S k) := fun k => hS k (mem_univ k)
      rw [Measure.map_apply (measurable_swapUpd i) ((MeasurableSet.univ_pi hS').prod ht),
        preimage_rect, Measure.prod_prod, Measure.prod_prod, pi_pi, pi_pi]
      have : (fun k => μ (Function.update S i t k)) = Function.update (fun k => μ (S k)) i (μ t) := by
        funext k; by_cases hk : k = i
        · subst hk; simp
        · simp [Function.update_of_ne hk]
      rw [this, Finset.prod_update_of_mem (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ (fun k => μ (S k)) (Finset.mem_univ i)]
      simp only [Finset.sdiff_singleton_eq_erase]
      ring

end ADCSwap


open MeasureTheory Measure Set AuctionDualityCert

namespace ADCT14

variable {n m : ℕ}

theorem dens_swap (M : ValueModel n m) (v : Fin n → Fin m → ℝ) (i : Fin n) (a : Fin m → ℝ) :
    jointDensity M v * M.f i a = jointDensity M (Function.update v i a) * M.f i (v i) := by
  unfold jointDensity
  rw [Fintype.prod_eq_mul_prod_compl i, Fintype.prod_eq_mul_prod_compl i]
  simp only [Function.update_self]
  have : ∏ k ∈ ({i}ᶜ : Finset (Fin n)), M.f k (Function.update v i a k) =
      ∏ k ∈ ({i}ᶜ : Finset (Fin n)), M.f k (v k) :=
    Finset.prod_congr rfl (fun k hk => by
      rw [Function.update_of_ne (by simpa using hk)])
  rw [this]; ring

variable {vmax : ℝ} {ρ : ℕ}

theorem preimage_cells (i : Fin n) (w : Fin n → Fin m → ℝ) (u : Fin m → ℝ) :
    ADCSwap.swapUpd i ⁻¹' (profileCell n m vmax ρ (Function.update w i u) ×ˢ cell m vmax ρ (w i)) =
      profileCell n m vmax ρ w ×ˢ cell m vmax ρ u := by
  rw [ADCGrid.profileCell_eq_pi, ADCGrid.profileCell_eq_pi, ADCSwap.preimage_rect]
  congr 1
  · congr 1; funext k; by_cases hk : k = i
    · subst hk; simp
    · simp [Function.update_of_ne hk]
  · simp

theorem mp_vol (i : Fin n) : MeasurePreserving (ADCSwap.swapUpd (X := Fin m → ℝ) i)
    (volume : Measure ((Fin n → Fin m → ℝ) × (Fin m → ℝ))) volume :=
  ADCSwap.measurePreserving_swapUpd (volume : Measure (Fin m → ℝ)) i

theorem memb (i : Fin n) : MeasurableEmbedding (ADCSwap.swapUpd (X := Fin m → ℝ) i) :=
  (ADCSwap.swapEquiv (X := Fin m → ℝ) i).measurableEmbedding

/-- the swap identity on cells -/
theorem swap_integral (M : ValueModel n m) (i : Fin n) (w : Fin n → Fin m → ℝ) (u : Fin m → ℝ)
    (H : (Fin n → Fin m → ℝ) → ℝ) :
    ∫ z in profileCell n m vmax ρ w ×ˢ cell m vmax ρ u,
        jointDensity M z.1 * M.f i z.2 * H (Function.update z.1 i z.2) =
      (∫ v in profileCell n m vmax ρ (Function.update w i u), jointDensity M v * H v) *
        ∫ a in cell m vmax ρ (w i), M.f i a := by
  set G : (Fin n → Fin m → ℝ) × (Fin m → ℝ) → ℝ := fun y => jointDensity M y.1 * H y.1 * M.f i y.2
  have hG : ∀ z : (Fin n → Fin m → ℝ) × (Fin m → ℝ),
      jointDensity M z.1 * M.f i z.2 * H (Function.update z.1 i z.2) = G (ADCSwap.swapUpd i z) := by
    intro z
    simp only [G, ADCSwap.swapUpd]
    rw [dens_swap M z.1 i z.2]; ring
  simp only [hG]
  rw [← preimage_cells (vmax := vmax) (ρ := ρ) i w u,
    (mp_vol i).setIntegral_preimage_emb (memb i)]
  exact setIntegral_prod_mul (μ := (volume : Measure (Fin n → Fin m → ℝ)))
    (ν := (volume : Measure (Fin m → ℝ))) (fun v => jointDensity M v * H v) (fun a => M.f i a) _ _

theorem swap_integrableOn (M : ValueModel n m) (i : Fin n) (w : Fin n → Fin m → ℝ) (u : Fin m → ℝ)
    (H : (Fin n → Fin m → ℝ) → ℝ)
    (h1 : IntegrableOn (fun v => jointDensity M v * H v) (profileCell n m vmax ρ (Function.update w i u)))
    (h2 : IntegrableOn (M.f i) (cell m vmax ρ (w i))) :
    IntegrableOn (fun z : (Fin n → Fin m → ℝ) × (Fin m → ℝ) =>
        jointDensity M z.1 * M.f i z.2 * H (Function.update z.1 i z.2))
      (profileCell n m vmax ρ w ×ˢ cell m vmax ρ u) := by
  set G : (Fin n → Fin m → ℝ) × (Fin m → ℝ) → ℝ := fun y => jointDensity M y.1 * H y.1 * M.f i y.2
  have hG : (fun z : (Fin n → Fin m → ℝ) × (Fin m → ℝ) =>
      jointDensity M z.1 * M.f i z.2 * H (Function.update z.1 i z.2)) = G ∘ ADCSwap.swapUpd i := by
    funext z
    simp only [G, ADCSwap.swapUpd, Function.comp]
    rw [dens_swap M z.1 i z.2]; ring
  rw [hG, ← preimage_cells (vmax := vmax) (ρ := ρ) i w u,
    (mp_vol i).integrableOn_comp_preimage (memb i)]
  unfold IntegrableOn at h1 h2 ⊢
  rw [show (volume : Measure ((Fin n → Fin m → ℝ) × (Fin m → ℝ))) = volume.prod volume from rfl,
    ← Measure.prod_restrict]
  exact h1.mul_prod h2

theorem prod_integrableOn (M : ValueModel n m) (i : Fin n) (w : Fin n → Fin m → ℝ) (u : Fin m → ℝ)
    (J : (Fin n → Fin m → ℝ) → ℝ)
    (h1 : IntegrableOn (fun v => jointDensity M v * J v) (profileCell n m vmax ρ w))
    (h2 : IntegrableOn (M.f i) (cell m vmax ρ u)) :
    IntegrableOn (fun z : (Fin n → Fin m → ℝ) × (Fin m → ℝ) =>
        jointDensity M z.1 * J z.1 * M.f i z.2)
      (profileCell n m vmax ρ w ×ˢ cell m vmax ρ u) := by
  unfold IntegrableOn at h1 h2 ⊢
  rw [show (volume : Measure ((Fin n → Fin m → ℝ) × (Fin m → ℝ))) = volume.prod volume from rfl,
    ← Measure.prod_restrict]
  exact h1.mul_prod h2

theorem prod_integral (M : ValueModel n m) (i : Fin n) (w : Fin n → Fin m → ℝ) (u : Fin m → ℝ)
    (J : (Fin n → Fin m → ℝ) → ℝ) :
    ∫ z in profileCell n m vmax ρ w ×ˢ cell m vmax ρ u, jointDensity M z.1 * J z.1 * M.f i z.2 =
      (∫ v in profileCell n m vmax ρ w, jointDensity M v * J v) * ∫ a in cell m vmax ρ u, M.f i a :=
  setIntegral_prod_mul (μ := (volume : Measure (Fin n → Fin m → ℝ)))
    (ν := (volume : Measure (Fin m → ℝ))) (fun v => jointDensity M v * J v) (fun a => M.f i a) _ _

end ADCT14


open MeasureTheory Measure Set AuctionDualityCert DSICCompComp.Supplement

namespace ADCT14

variable {n m : ℕ} (M : ValueModel n m)

theorem profileSpace_eq : profileSpace n m M.vmax = univ.pi fun _ => valSet m M.vmax := by
  ext v; simp [profileSpace]

theorem measurableSet_profileSpace : MeasurableSet (profileSpace n m M.vmax) := by
  rw [profileSpace_eq]; exact MeasurableSet.univ_pi (fun _ => ADCGrid.measurableSet_valSet)

theorem f_integrableOn_valSet (i : Fin n) : IntegrableOn (M.f i) (valSet m M.vmax) := by
  refine ⟨(M.f_meas i).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (M.f_nonneg i)), M.f_total i]
  exact ENNReal.one_lt_top

theorem cell_subset_valSet {ρ : ℕ} (t : Fin m → ℝ) : cell m M.vmax ρ t ⊆ valSet m M.vmax :=
  fun _ hu => hu.1

theorem integral_cell_f {ρ : ℕ} (i : Fin n) (t : Fin m → ℝ) :
    ∫ a in cell m M.vmax ρ t, M.f i a = cellMass M ρ i t := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (M.f_nonneg i))
    (M.f_meas i).aestronglyMeasurable]
  rfl

theorem jointDensity_nonneg (v : Fin n → Fin m → ℝ) : 0 ≤ jointDensity M v :=
  Finset.prod_nonneg (fun k _ => M.f_nonneg k _)

theorem measurable_jointDensity : Measurable (jointDensity M) := by
  unfold jointDensity
  exact Finset.measurable_prod _ (fun k _ => (M.f_meas k).comp (measurable_pi_apply k))

theorem F_integrableOn_V : IntegrableOn (jointDensity M) (profileSpace n m M.vmax) := by
  unfold IntegrableOn
  rw [profileSpace_eq, volume_pi, restrict_pi_pi]
  exact Integrable.fintype_prod (f := fun k => M.f k) (fun k => f_integrableOn_valSet M k)

theorem integral_profileCell_F {ρ : ℕ} (w : Fin n → Fin m → ℝ) :
    ∫ v in profileCell n m M.vmax ρ w, jointDensity M v = ∏ k, cellMass M ρ k (w k) := by
  rw [ADCGrid.profileCell_eq_pi, volume_pi, restrict_pi_pi]
  unfold jointDensity
  rw [integral_fintype_prod_eq_prod (f := fun k => M.f k)]
  exact Finset.prod_congr rfl (fun k _ => integral_cell_f M k (w k))

theorem profileCell_subset_V {ρ : ℕ} (w : Fin n → Fin m → ℝ) :
    profileCell n m M.vmax ρ w ⊆ profileSpace n m M.vmax :=
  fun _ hv k => (hv k).1

/-! ## admissible mechanisms -/

variable {M}

theorem x_bounds {A : Mechanism n m} (hA : IsAdmissible M A) {v : Fin n → Fin m → ℝ}
    (hv : v ∈ profileSpace n m M.vmax) (i : Fin n) (j : Fin m) : 0 ≤ A.x v i j ∧ A.x v i j ≤ 1 := by
  refine ⟨hA.1.2.1 v hv i j, ?_⟩
  have := hA.1.2.2 v hv j
  have h2 : A.x v i j ≤ ∑ k, A.x v k j :=
    Finset.single_le_sum (fun k _ => hA.1.2.1 v hv k j) (Finset.mem_univ i)
  linarith

theorem Fx_integrableOn {A : Mechanism n m} (hA : IsAdmissible M A) (i : Fin n) (j : Fin m) :
    IntegrableOn (fun v => jointDensity M v * A.x v i j) (profileSpace n m M.vmax) := by
  refine Integrable.mono' (F_integrableOn_V M) ?_ ?_
  · exact ((measurable_jointDensity M).mul (hA.1.1 i j)).aestronglyMeasurable
  · refine ae_restrict_of_forall_mem (measurableSet_profileSpace M) (fun v hv => ?_)
    have h := x_bounds hA hv i j
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (jointDensity_nonneg M v) h.1)]
    nlinarith [jointDensity_nonneg M v]

theorem p_le {A : Mechanism n m} (hA : IsAdmissible M A) {v : Fin n → Fin m → ℝ}
    (hv : v ∈ profileSpace n m M.vmax) (i : Fin n) : A.p v i ≤ m * M.vmax := by
  have h1 := hA.2.2.2.1 v hv i
  have h2 : ∑ j, A.x v i j * v i j ≤ ∑ _j : Fin m, M.vmax := by
    refine Finset.sum_le_sum (fun j _ => ?_)
    have := x_bounds hA hv i j
    have hvj := hv i j
    nlinarith [hvj.1, hvj.2]
  simp at h2; linarith

theorem Fp_integrableOn {A : Mechanism n m} (hA : IsAdmissible M A) (i : Fin n) :
    IntegrableOn (fun v => jointDensity M v * A.p v i) (profileSpace n m M.vmax) := by
  have hS := hA.2.2.2.2
  refine Integrable.mono' (hS.norm.add ((F_integrableOn_V M).const_mul ((n : ℝ) * m * M.vmax)))
    ?_ ?_
  · exact ((measurable_jointDensity M).mul (hA.2.1 i)).aestronglyMeasurable
  · refine ae_restrict_of_forall_mem (measurableSet_profileSpace M) (fun v hv => ?_)
    have hF := jointDensity_nonneg M v
    have hvm : 0 ≤ M.vmax := M.vmax_pos.le
    have hpi := p_le hA hv i
    have hsum : ∑ k, A.p v k = A.p v i + ∑ k ∈ Finset.univ.erase i, A.p v k := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hrest : ∑ k ∈ Finset.univ.erase i, A.p v k ≤ ((n : ℝ) - 1) * (m * M.vmax) := by
      calc ∑ k ∈ Finset.univ.erase i, A.p v k ≤ ∑ _k ∈ Finset.univ.erase i, (m * M.vmax : ℝ) :=
            Finset.sum_le_sum (fun k _ => p_le hA hv k)
        _ = _ := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
            have : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (fun h => by subst h; exact i.elim0)
            push_cast [this]; ring
    have hn1 : (1 : ℝ) ≤ n := by
      have : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (fun h => by subst h; exact i.elim0)
      exact_mod_cast this
    simp only [Real.norm_eq_abs, Pi.add_apply, norm_norm]
    rw [abs_mul, abs_of_nonneg hF, abs_mul, abs_of_nonneg hF]
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hab : |A.p v i| ≤ |∑ k, A.p v k| + n * m * M.vmax := by
      rw [abs_le]
      constructor
      · have := neg_abs_le (∑ k, A.p v k); nlinarith
      · have := le_abs_self (∑ k, A.p v k)
        have : (m * M.vmax : ℝ) ≤ n * m * M.vmax := by nlinarith [mul_nonneg hm0 hvm]
        nlinarith [abs_nonneg (∑ k, A.p v k)]
    calc jointDensity M v * |A.p v i| ≤ jointDensity M v * (|∑ k, A.p v k| + n * m * M.vmax) :=
          mul_le_mul_of_nonneg_left hab hF
      _ = _ := by ring

end ADCT14


open MeasureTheory Measure Set AuctionDualityCert DSICCompComp.Supplement

namespace ADCT14

variable {n m : ℕ} (M : ValueModel n m) (ρ : ℕ) (E : FiniteSetting n m) (A : Mechanism n m)

/-- the grid profile underlying a discrete type profile -/
def pt (t : (k : Fin n) → E.S k) : Fin n → Fin m → ℝ := fun k => (t k : Fin m → ℝ)

theorem pt_update (t : (k : Fin n) → E.S k) (i : Fin n) (w : E.S i) :
    pt E (Function.update t i w) = Function.update (pt E t) i (w : Fin m → ℝ) := by
  funext k; by_cases hk : k = i
  · subst hk; simp [pt]
  · simp [pt, Function.update_of_ne hk]

/-- `∫_{C(t)} f(v) h(v) dv` -/
noncomputable def cI (t : (k : Fin n) → E.S k) (h : (Fin n → Fin m → ℝ) → ℝ) : ℝ :=
  ∫ v in profileCell n m M.vmax ρ (pt E t), jointDensity M v * h v

noncomputable def condX (t : (k : Fin n) → E.S k) (i : Fin n) (j : Fin m) : ℝ :=
  (jointPMF E t)⁻¹ * cI M ρ E t (fun v => A.x v i j)

noncomputable def condP (t : (k : Fin n) → E.S k) (i : Fin n) : ℝ :=
  (jointPMF E t)⁻¹ * cI M ρ E t (fun v => A.p v i)

open Classical in
noncomputable def allSome (r : (k : Fin n) → Option (E.S k)) : Option ((k : Fin n) → E.S k) :=
  if h : ∀ k, (r k).isSome then some (fun k => (r k).get (h k)) else none

theorem allSome_some (v : (k : Fin n) → E.S k) : allSome E (fun k => some (v k)) = some v := by
  unfold allSome; simp

theorem allSome_none (v : (k : Fin n) → E.S k) (i : Fin n) :
    allSome E (devProfile E v i none) = none := by
  unfold allSome
  rw [dif_neg]
  intro h
  have := h i
  simp [devProfile] at this

noncomputable def condSol : LPSolution E where
  x r i j := match allSome E r with
    | some t => condX M ρ E A t i j
    | none => 0
  p r i := match allSome E r with
    | some t => condP M ρ E A t i
    | none => 0

theorem condSol_x (v : (k : Fin n) → E.S k) (i : Fin n) (j : Fin m) :
    (condSol M ρ E A).x (fun k => some (v k)) i j = condX M ρ E A v i j := by
  simp [condSol, allSome_some]

theorem condSol_p (v : (k : Fin n) → E.S k) (i : Fin n) :
    (condSol M ρ E A).p (fun k => some (v k)) i = condP M ρ E A v i := by
  simp [condSol, allSome_some]

theorem condSol_x0 (v : (k : Fin n) → E.S k) (i : Fin n) (j : Fin m) :
    (condSol M ρ E A).x (devProfile E v i none) i j = 0 := by
  simp [condSol, allSome_none]

theorem condSol_p0 (v : (k : Fin n) → E.S k) (i : Fin n) :
    (condSol M ρ E A).p (devProfile E v i none) i = 0 := by
  simp [condSol, allSome_none]

variable {M ρ E}

theorem jointPMF_eq_integral (hE : IsDiscretization M ρ E) (t : (k : Fin n) → E.S k) :
    jointPMF E t = ∫ v in profileCell n m M.vmax ρ (pt E t), jointDensity M v := by
  rw [integral_profileCell_F]
  unfold jointPMF
  exact Finset.prod_congr rfl (fun k _ => hE.2 k (t k))

theorem jointPMF_update (t : (k : Fin n) → E.S k) (i : Fin n) (w : E.S i) :
    jointPMF E (Function.update t i w) * E.f i (t i) = jointPMF E t * E.f i w := by
  unfold jointPMF
  rw [Fintype.prod_eq_mul_prod_compl i, Fintype.prod_eq_mul_prod_compl i (f := fun k => E.f k (t k))]
  simp only [Function.update_self]
  have : ∏ k ∈ ({i}ᶜ : Finset (Fin n)), E.f k (Function.update t i w k) =
      ∏ k ∈ ({i}ᶜ : Finset (Fin n)), E.f k (t k) :=
    Finset.prod_congr rfl (fun k hk => by
      rw [Function.update_of_ne (by simpa using hk)])
  rw [this]; ring

theorem pt_mem_grid (hE : IsDiscretization M ρ E) (t : (k : Fin n) → E.S k) (k : Fin n) :
    pt E t k ∈ gridPts m M.vmax ρ := by
  have := (t k).2
  rw [← Finset.mem_coe, hE.1 k] at this
  exact this.1

theorem cell_subset_V' (t : (k : Fin n) → E.S k) :
    profileCell n m M.vmax ρ (pt E t) ⊆ profileSpace n m M.vmax := profileCell_subset_V M _

/-- the deviation-utility integrand `∑_j x_ij(v) y_j − p_i(v)` -/
noncomputable def Ψ (A : Mechanism n m) (i : Fin n) (y : Fin m → ℝ) (v : Fin n → Fin m → ℝ) : ℝ :=
  ∑ j, A.x v i j * y j - A.p v i

theorem FΨ_integrableOn {A : Mechanism n m} (hA : IsAdmissible M A) (i : Fin n) (y : Fin m → ℝ) :
    IntegrableOn (fun v => jointDensity M v * Ψ A i y v) (profileSpace n m M.vmax) := by
  have h1 : IntegrableOn (fun v => ∑ j, jointDensity M v * A.x v i j * y j)
      (profileSpace n m M.vmax) :=
    integrable_finset_sum _ (fun j _ => (Fx_integrableOn hA i j).mul_const (y j))
  have h2 := (h1.sub (Fp_integrableOn hA i))
  refine h2.congr_fun (fun v _ => ?_) (measurableSet_profileSpace M)
  simp only [Pi.sub_apply, Ψ, mul_sub, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl (fun j _ => by ring)

theorem lin_cond {A : Mechanism n m} (hA : IsAdmissible M A) (t : (k : Fin n) → E.S k) (i : Fin n)
    (y : Fin m → ℝ) :
    ∑ j, condX M ρ E A t i j * y j - condP M ρ E A t i =
      (jointPMF E t)⁻¹ * cI M ρ E t (Ψ A i y) := by
  have hs := cell_subset_V' (M := M) (ρ := ρ) t
  have hFxy : ∀ j, IntegrableOn (fun v => jointDensity M v * (A.x v i j * y j))
      (profileCell n m M.vmax ρ (pt E t)) := fun j => by
    unfold IntegrableOn
    simpa only [mul_assoc] using ((Fx_integrableOn hA i j).mono_set hs).mul_const (y j)
  have hcI : cI M ρ E t (Ψ A i y) =
      ∑ j, cI M ρ E t (fun v => A.x v i j) * y j - cI M ρ E t (fun v => A.p v i) := by
    unfold cI Ψ
    simp only [mul_sub, Finset.mul_sum]
    rw [integral_sub (integrable_finset_sum _ (fun j _ => hFxy j)) ((Fp_integrableOn hA i).mono_set hs),
      integral_finset_sum _ (fun j _ => hFxy j)]
    congr 1
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← integral_mul_const]
    congr 1; funext v; ring
  rw [hcI, mul_sub, Finset.mul_sum]
  unfold condX condP
  congr 1
  exact Finset.sum_congr rfl (fun j _ => by ring)

end ADCT14


open MeasureTheory Measure Set AuctionDualityCert DSICCompComp.Supplement

namespace ADCT14

variable {n m : ℕ} {M : ValueModel n m} {ρ : ℕ} {E : FiniteSetting n m} {A : Mechanism n m}

theorem cell_coord_bounds (hρ : 1 ≤ ρ) (hE : IsDiscretization M ρ E) (t : (k : Fin n) → E.S k)
    {v : Fin n → Fin m → ℝ} (hv : v ∈ profileCell n m M.vmax ρ (pt E t)) (k : Fin n) (j : Fin m) :
    (t k : Fin m → ℝ) j - M.vmax / ρ ≤ v k j ∧ v k j ≤ (t k : Fin m → ℝ) j := by
  have h := (ADCGrid.cell_squeeze M.vmax_pos hρ (pt_mem_grid hE t k)).2 (hv k)
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc] at h
  exact h j

theorem slack_none (hρ : 1 ≤ ρ) (hE : IsDiscretization M ρ E) (hA : IsAdmissible M A)
    (v : (k : Fin n) → E.S k) (i : Fin n) :
    0 ≤ dsicSlack E (condSol M ρ E A) v i none := by
  unfold dsicSlack
  simp only [condSol_x, condSol_p, condSol_x0, condSol_p0, zero_mul, Finset.sum_const_zero,
    sub_zero]
  rw [lin_cond hA v i]
  refine mul_nonneg (inv_nonneg.2 (ADCCore.jointPMF_pos E v).le) ?_
  refine setIntegral_nonneg (ADCGrid.measurableSet_profileCell _) (fun z hz => ?_)
  refine mul_nonneg (jointDensity_nonneg M z) ?_
  have hzV := cell_subset_V' (M := M) (ρ := ρ) v hz
  have hIR := hA.2.2.2.1 z hzV i
  unfold Ψ
  have : ∑ j, A.x z i j * z i j ≤ ∑ j, A.x z i j * (v i : Fin m → ℝ) j :=
    Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left
      (cell_coord_bounds hρ hE v hz i j).2 (hA.1.2.1 z hzV i j))
  linarith

theorem key_ineq (hρ : 1 ≤ ρ) (hE : IsDiscretization M ρ E) (hA : IsAdmissible M A)
    (t : (k : Fin n) → E.S k) (i : Fin n) (w : E.S i) :
    cI M ρ E (Function.update t i w)
        (Ψ A i (fun j => (t i : Fin m → ℝ) j - M.vmax / ρ)) * E.f i (t i) ≤
      cI M ρ E t (Ψ A i (t i)) * E.f i w := by
  set y : Fin m → ℝ := fun j => (t i : Fin m → ℝ) j - M.vmax / ρ
  rw [hE.2 i (t i), hE.2 i w, ← integral_cell_f M i, ← integral_cell_f M i]
  have e1 := swap_integral (vmax := M.vmax) (ρ := ρ) M i (pt E t) (w : Fin m → ℝ) (Ψ A i y)
  have e2 := prod_integral (vmax := M.vmax) (ρ := ρ) M i (pt E t) (w : Fin m → ℝ) (Ψ A i (t i))
  rw [← pt_update] at e1
  unfold cI
  rw [show pt E t i = (t i : Fin m → ℝ) from rfl] at e1
  rw [← e1, ← e2]
  have hcell : MeasurableSet (profileCell n m M.vmax ρ (pt E t) ×ˢ cell m M.vmax ρ (w : Fin m → ℝ)) :=
    (ADCGrid.measurableSet_profileCell _).prod (ADCGrid.measurableSet_cell _)
  refine setIntegral_mono_on ?_ ?_ hcell (fun z hz => ?_)
  · refine swap_integrableOn M i (pt E t) (w : Fin m → ℝ) (Ψ A i y) ?_ ?_
    · rw [← pt_update]
      exact (FΨ_integrableOn hA i y).mono_set (cell_subset_V' _)
    · exact (f_integrableOn_valSet M i).mono_set (cell_subset_valSet M _)
  · exact prod_integrableOn M i (pt E t) (w : Fin m → ℝ) (Ψ A i (t i))
      ((FΨ_integrableOn hA i _).mono_set (cell_subset_V' _))
      ((f_integrableOn_valSet M i).mono_set (cell_subset_valSet M _))
  · obtain ⟨hz1, hz2⟩ := hz
    have hF := jointDensity_nonneg M z.1
    have hf := M.f_nonneg i z.2
    have hz1V := cell_subset_V' (M := M) (ρ := ρ) t hz1
    have hz2V : z.2 ∈ valSet m M.vmax := hz2.1
    have hupdV : Function.update z.1 i z.2 ∈ profileSpace n m M.vmax := by
      intro k; by_cases hk : k = i
      · subst hk; simpa using hz2V
      · simpa [Function.update_of_ne hk] using hz1V k
    have h1 : Ψ A i y (Function.update z.1 i z.2) ≤
        ∑ j, A.x (Function.update z.1 i z.2) i j * z.1 i j - A.p (Function.update z.1 i z.2) i := by
      unfold Ψ
      have : ∑ j, A.x (Function.update z.1 i z.2) i j * y j ≤
          ∑ j, A.x (Function.update z.1 i z.2) i j * z.1 i j :=
        Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left
          (cell_coord_bounds hρ hE t hz1 i j).1 (hA.1.2.1 _ hupdV i j))
      linarith
    have h2 := hA.2.2.1 z.1 hz1V i z.2 hz2V
    have h3 : ∑ j, A.x z.1 i j * z.1 i j - A.p z.1 i ≤ Ψ A i (t i) z.1 := by
      unfold Ψ
      have : ∑ j, A.x z.1 i j * z.1 i j ≤ ∑ j, A.x z.1 i j * (t i : Fin m → ℝ) j :=
        Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left
          (cell_coord_bounds hρ hE t hz1 i j).2 (hA.1.2.1 _ hz1V i j))
      linarith
    have := h1.trans (h2.trans h3)
    calc jointDensity M z.1 * M.f i z.2 * Ψ A i y (Function.update z.1 i z.2)
        ≤ jointDensity M z.1 * M.f i z.2 * Ψ A i (t i) z.1 :=
          mul_le_mul_of_nonneg_left this (mul_nonneg hF hf)
      _ = _ := by ring

theorem slack_some (hρ : 1 ≤ ρ) (hE : IsDiscretization M ρ E) (hA : IsAdmissible M A)
    (t : (k : Fin n) → E.S k) (i : Fin n) (w : E.S i) :
    - dsicSlack E (condSol M ρ E A) t i (some w) ≤
      M.vmax / ρ * ∑ j, condX M ρ E A (Function.update t i w) i j := by
  unfold dsicSlack
  rw [ADCCore.dev_some]
  simp only [condSol_x, condSol_p]
  set t' := Function.update t i w
  set y : Fin m → ℝ := fun j => (t i : Fin m → ℝ) j - M.vmax / ρ
  have hdev : ∑ j, condX M ρ E A t' i j * (t i : Fin m → ℝ) j - condP M ρ E A t' i -
      M.vmax / ρ * ∑ j, condX M ρ E A t' i j =
      (jointPMF E t')⁻¹ * cI M ρ E t' (Ψ A i y) := by
    rw [← lin_cond hA t' i y]
    simp only [y, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    ring
  have hutil := lin_cond (M := M) (ρ := ρ) hA t i (t i)
  have hkey := key_ineq hρ hE hA t i w
  have ha := E.f_pos i (t i)
  have hb := E.f_pos i w
  have hP := ADCCore.jointPMF_pos E t
  have hP' := ADCCore.jointPMF_pos E t'
  have hupd := jointPMF_update t i w
  have : (jointPMF E t')⁻¹ * cI M ρ E t' (Ψ A i y) ≤ (jointPMF E t)⁻¹ * cI M ρ E t (Ψ A i (t i)) := by
    rw [inv_mul_le_iff₀ hP', ← mul_assoc]
    have hP'eq : jointPMF E t' = jointPMF E t * E.f i w / E.f i (t i) := by
      field_simp; linarith
    rw [hP'eq]
    rw [show jointPMF E t * E.f i w / E.f i (t i) * (jointPMF E t)⁻¹ = E.f i w / E.f i (t i) by
      field_simp]
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]
    linarith [hkey]
  linarith [hdev, hutil]

end ADCT14


open MeasureTheory Measure Set AuctionDualityCert DSICCompComp.Supplement

namespace ADCT14

variable {n m : ℕ} {M : ValueModel n m} {ρ : ℕ} {E : FiniteSetting n m} {A : Mechanism n m}

/-- values of zero-mass cells where the density is nonzero form a null set -/
theorem null_zero_mass (k : Fin n) :
    volume {u : Fin m → ℝ | u ∈ valSet m M.vmax ∧
      cellMass M ρ k (roundVec (M.vmax / ρ) u) = 0 ∧ M.f k u ≠ 0} = 0 := by
  set Δ := M.vmax / ρ
  set g : (Fin m → ℤ) → (Fin m → ℝ) := fun z j => Δ * (z j : ℝ)
  have hsub : {u : Fin m → ℝ | u ∈ valSet m M.vmax ∧
      cellMass M ρ k (roundVec Δ u) = 0 ∧ M.f k u ≠ 0} ⊆
      ⋃ z : Fin m → ℤ, {u | u ∈ cell m M.vmax ρ (g z) ∧ cellMass M ρ k (g z) = 0 ∧ M.f k u ≠ 0} := by
    rintro u ⟨hu, h0, hf⟩
    refine mem_iUnion.2 ⟨fun j => max 1 ⌈u j / Δ⌉, ?_⟩
    have hr : roundVec Δ u = g (fun j => max 1 ⌈u j / Δ⌉) := rfl
    exact ⟨⟨hu, hr⟩, hr ▸ h0, hf⟩
  refine measure_mono_null hsub (measure_iUnion_null (fun z => ?_))
  by_cases h : cellMass M ρ k (g z) = 0
  · have hL : ∫⁻ u in cell m M.vmax ρ (g z), ENNReal.ofReal (M.f k u) = 0 := by
      have hle : ∫⁻ u in cell m M.vmax ρ (g z), ENNReal.ofReal (M.f k u) ≤ 1 := by
        rw [← M.f_total k]
        exact lintegral_mono_set (cell_subset_valSet M _)
      rcases (ENNReal.toReal_eq_zero_iff _).1 h with h1 | h1
      · exact h1
      · exact absurd (h1 ▸ hle) (by simp)
    rw [lintegral_eq_zero_iff (f := fun u => ENNReal.ofReal (M.f k u)) (M.f_meas k).ennreal_ofReal] at hL
    rw [Filter.EventuallyEq, ae_restrict_iff' (ADCGrid.measurableSet_cell _)] at hL
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hL] with u hu
    rintro ⟨hc, _, hf⟩
    have := hu hc
    simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at this
    exact hf (le_antisymm this (M.f_nonneg k u))
  · have : {u | u ∈ cell m M.vmax ρ (g z) ∧ cellMass M ρ k (g z) = 0 ∧ M.f k u ≠ 0} = ∅ := by
      ext u; simp [h]
    rw [this]; exact measure_empty

theorem revenue_split (hρ : 1 ≤ ρ) (hE : IsDiscretization M ρ E)
    (G : (Fin n → Fin m → ℝ) → ℝ) (hG : IntegrableOn (fun v => jointDensity M v * G v)
      (profileSpace n m M.vmax)) :
    ∫ v in profileSpace n m M.vmax, jointDensity M v * G v =
      ∑ t : (k : Fin n) → E.S k, cI M ρ E t G := by
  set U := ⋃ t : (k : Fin n) → E.S k, profileCell n m M.vmax ρ (pt E t)
  have hUm : MeasurableSet U := MeasurableSet.iUnion (fun t => ADCGrid.measurableSet_profileCell _)
  have hUV : U ⊆ profileSpace n m M.vmax := iUnion_subset (fun t => cell_subset_V' t)
  rw [← integral_inter_add_sdiff hUm hG, inter_eq_right.2 hUV]
  have h0 : ∫ v in profileSpace n m M.vmax \ U, jointDensity M v * G v = 0 := by
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    have hnull : volume {v : Fin n → Fin m → ℝ | v ∈ profileSpace n m M.vmax \ U ∧
        jointDensity M v ≠ 0} = 0 := by
      have hsub : {v : Fin n → Fin m → ℝ | v ∈ profileSpace n m M.vmax \ U ∧ jointDensity M v ≠ 0} ⊆
          ⋃ k, (fun v : Fin n → Fin m → ℝ => v k) ⁻¹' {u : Fin m → ℝ | u ∈ valSet m M.vmax ∧
            cellMass M ρ k (roundVec (M.vmax / ρ) u) = 0 ∧ M.f k u ≠ 0} := by
        rintro v ⟨⟨hvV, hvU⟩, hF⟩
        by_contra hcon
        simp only [mem_iUnion, mem_preimage, mem_setOf_eq, not_exists, not_and] at hcon
        have hfk : ∀ k, M.f k (v k) ≠ 0 := by
          intro k hk; apply hF; unfold jointDensity
          exact Finset.prod_eq_zero (Finset.mem_univ k) hk
        have hpos : ∀ k, roundVec (M.vmax / ρ) (v k) ∈ E.S k := by
          intro k
          rw [← Finset.mem_coe, hE.1 k]
          refine ⟨ADCGrid.roundVec_mem_grid M.vmax_pos hρ (hvV k), ?_⟩
          have hne : cellMass M ρ k (roundVec (M.vmax / ρ) (v k)) ≠ 0 := fun h0 =>
            (hcon k (hvV k) h0) (hfk k)
          exact lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)
        apply hvU
        exact mem_iUnion.2 ⟨fun k => ⟨_, hpos k⟩, fun k => ADCGrid.mem_cell_roundVec (hvV k)⟩
      refine measure_mono_null hsub (measure_iUnion_null (fun k => ?_))
      rw [volume_pi]
      exact Measure.pi_eval_preimage_null _ (null_zero_mass (M := M) (ρ := ρ) k)
    rw [ae_iff]
    refine measure_mono_null (fun v hv => ?_) hnull
    simp only [mem_setOf_eq, _root_.not_imp] at hv
    refine ⟨hv.1, fun h => hv.2 (by rw [h, zero_mul])⟩
  rw [h0, add_zero, integral_iUnion_fintype]
  · rfl
  · exact fun t => ADCGrid.measurableSet_profileCell _
  · intro t t' hne
    rw [Function.onFun, Set.disjoint_left]
    intro v h1 h2
    apply hne
    funext k
    apply Subtype.ext
    exact (h1 k).2.symm.trans (h2 k).2
  · exact fun t => hG.mono_set (cell_subset_V' t)

end ADCT14


open MeasureTheory Measure Set AuctionDualityCert DSICCompComp.Supplement

namespace ADCT14

variable {n m : ℕ} {M : ValueModel n m} {ρ : ℕ} {E : FiniteSetting n m} {A : Mechanism n m}

theorem condX_nonneg (hA : IsAdmissible M A) (t : (k : Fin n) → E.S k) (i : Fin n) (j : Fin m) :
    0 ≤ condX M ρ E A t i j := by
  refine mul_nonneg (inv_nonneg.2 (ADCCore.jointPMF_pos E t).le) ?_
  refine setIntegral_nonneg (ADCGrid.measurableSet_profileCell _) (fun z hz => ?_)
  exact mul_nonneg (jointDensity_nonneg M z) (hA.1.2.1 z (cell_subset_V' t hz) i j)

theorem condX_sum_le (hE : IsDiscretization M ρ E) (hA : IsAdmissible M A)
    (t : (k : Fin n) → E.S k) (j : Fin m) : ∑ i, condX M ρ E A t i j ≤ 1 := by
  have hs := cell_subset_V' (M := M) (ρ := ρ) t
  have hP := ADCCore.jointPMF_pos E t
  unfold condX cI
  rw [← Finset.mul_sum, ← integral_finset_sum _ (fun i _ => (Fx_integrableOn hA i j).mono_set hs)]
  rw [inv_mul_le_iff₀ hP, mul_one, jointPMF_eq_integral hE t]
  refine setIntegral_mono_on ?_ ((F_integrableOn_V M).mono_set hs)
    (ADCGrid.measurableSet_profileCell _) (fun z hz => ?_)
  · exact integrable_finset_sum _ (fun i _ => (Fx_integrableOn hA i j).mono_set hs)
  · rw [← Finset.mul_sum]
    have := hA.1.2.2 z (hs hz) j
    exact mul_le_of_le_one_right (jointDensity_nonneg M z) this

theorem rev_eq (hρ : 1 ≤ ρ) (hE : IsDiscretization M ρ E) (hA : IsAdmissible M A) :
    revenue M A = lpRevenue E (condSol M ρ E A) := by
  unfold revenue lpRevenue
  rw [revenue_split hρ hE _ hA.2.2.2.2]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  simp only [condSol_p]
  unfold condP cI
  have hs := cell_subset_V' (M := M) (ρ := ρ) t
  rw [← Finset.mul_sum, ← mul_assoc, mul_inv_cancel₀ (ADCCore.jointPMF_pos E t).ne', one_mul,
    ← integral_finset_sum _ (fun i _ => (Fp_integrableOn hA i).mono_set hs)]
  congr 1; funext v; rw [Finset.mul_sum]

theorem contRev_set_nonempty :
    ∃ A : Mechanism n m, IsAdmissible M A ∧ revenue M A = 0 := by
  refine ⟨⟨fun _ _ _ => 0, fun _ _ => 0⟩, ⟨⟨fun _ _ => measurable_const, fun _ _ _ _ => le_rfl,
    fun _ _ _ => by simp⟩, fun _ => measurable_const, fun _ _ _ _ _ => by simp,
    fun _ _ _ => by simp, ?_⟩, ?_⟩
  · simp only [Finset.sum_const_zero, mul_zero]; exact integrableOn_zero
  · simp [revenue]

theorem posMax_bound {X Φ : Fin n → ℝ} (α : Fin n → ℝ) (Δ : ℝ) (hΔ : 0 ≤ Δ) (hX : ∀ i, 0 ≤ X i)
    (hs : ∑ i, X i ≤ 1) (hα : ∀ i, 0 ≤ α i) [Nonempty (Fin n)] :
    ∑ i, X i * Φ i + Δ * ∑ i, X i * α i ≤ max 0 (⨆ i, Φ i) + Δ * ⨆ i, α i := by
  have h1 := ADCCore.sum_mul_le_posMax (a := Φ) hX hs
  have hsup0 : 0 ≤ ⨆ i, α i := (hα (Classical.arbitrary _)).trans
    (le_ciSup (Finite.bddAbove_range _) _)
  have h2 : ∑ i, X i * α i ≤ ⨆ i, α i := by
    calc ∑ i, X i * α i ≤ ∑ i, X i * ⨆ i, α i :=
          Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
            (le_ciSup (Finite.bddAbove_range _) i) (hX i))
      _ = (∑ i, X i) * ⨆ i, α i := by rw [Finset.sum_mul]
      _ ≤ 1 * ⨆ i, α i := mul_le_mul_of_nonneg_right hs hsup0
      _ = _ := one_mul _
  nlinarith

theorem main_a (hn : 0 < n) (hρ : 1 ≤ ρ) (hE : IsDiscretization M ρ E) (lam : DualVar E)
    (hnn : ∀ i v w, 0 ≤ lam i v w) (hFC : FlowConservation E lam) :
    contRev M ≤ dualObjective E lam +
      m * (M.vmax / ρ) * ∑ t : (k : Fin n) → E.S k, jointPMF E t * ⨆ i, inflowRatio E lam t i := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨A0, hA0, hr0⟩ := contRev_set_nonempty (M := M)
  refine csSup_le ⟨0, A0, hA0, hr0⟩ ?_
  rintro r ⟨A, hA, rfl⟩
  set Δ := M.vmax / ρ with hΔdef
  have hΔ : 0 ≤ Δ := div_nonneg M.vmax_pos.le (Nat.cast_nonneg _)
  let e : (i : Fin n) → ((k : Fin n) → E.S k) → Option (E.S i) → ℝ := fun i v w =>
    match w with
    | none => 0
    | some w => Δ * ∑ j, condX M ρ E A (Function.update v i w) i j
  have he : ∀ i v w, - dsicSlack E (condSol M ρ E A) v i w ≤ e i v w := by
    intro i v w
    cases w with
    | none => have := slack_none hρ hE hA v i; simp only [e]; linarith
    | some w => exact slack_some hρ hE hA v i w
  have h := ADCCore.rev_le_of_slack E (condSol M ρ E A) (condSol_x0 M ρ E A) (condSol_p0 M ρ E A) lam hnn hFC e he
  rw [rev_eq hρ hE hA]
  refine h.trans ?_
  -- rewrite the error term
  have herr : ∑ i, ∑ v, ∑ w, lam i v w * e i v w =
      ∑ v, ∑ i, (∑ u : E.S i, lam i (Function.update v i u) (some (v i))) *
        (Δ * ∑ j, condX M ρ E A v i j) := by
    refine Eq.trans ?_ Finset.sum_comm
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have h1 : ∀ v, ∑ w, lam i v w * e i v w =
        ∑ w : E.S i, lam i v (some w) * (Δ * ∑ j, condX M ρ E A (Function.update v i w) i j) := by
      intro v; rw [Fintype.sum_option]; simp [e]
    simp only [h1]
    have h2 := ADCCore.sum_swap E i (fun v w => lam i v (some w) *
      (Δ * ∑ j, condX M ρ E A (Function.update v i w) i j))
    simp only [Function.update_idem, Function.update_eq_self] at h2
    rw [← h2]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Finset.sum_mul]
  rw [herr]
  simp only [condSol_x]
  have hv : ∀ v : (k : Fin n) → E.S k,
      jointPMF E v * ∑ i, ∑ j, condX M ρ E A v i j * virtualValue E lam v i j +
        ∑ i, (∑ u : E.S i, lam i (Function.update v i u) (some (v i))) *
          (Δ * ∑ j, condX M ρ E A v i j) ≤
      jointPMF E v * posMaxSum (fun i j => virtualValue E lam v i j) +
        m * Δ * (jointPMF E v * ⨆ i, inflowRatio E lam v i) := by
    intro v
    have hf := ADCCore.jointPMF_pos E v
    have hin : ∀ i, (∑ u : E.S i, lam i (Function.update v i u) (some (v i))) =
        jointPMF E v * inflowRatio E lam v i := by
      intro i; unfold inflowRatio; rw [← mul_assoc, mul_inv_cancel₀ hf.ne', one_mul]
    simp only [hin]
    have hα : ∀ i, 0 ≤ inflowRatio E lam v i := fun i =>
      mul_nonneg (inv_nonneg.2 hf.le) (Finset.sum_nonneg (fun u _ => hnn _ _ _))
    have hj : ∀ j, ∑ i, condX M ρ E A v i j * virtualValue E lam v i j +
        Δ * ∑ i, condX M ρ E A v i j * inflowRatio E lam v i ≤
        max 0 (⨆ i, virtualValue E lam v i j) + Δ * ⨆ i, inflowRatio E lam v i :=
      fun j => posMax_bound (fun i => inflowRatio E lam v i) Δ hΔ
        (fun i => condX_nonneg hA v i j) (condX_sum_le hE hA v j) hα
    have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hj j)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
    have eL : ∑ i, jointPMF E v * inflowRatio E lam v i * (Δ * ∑ j, condX M ρ E A v i j) =
        jointPMF E v * ∑ j, Δ * ∑ i, condX M ρ E A v i j * inflowRatio E lam v i := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
    have eV : ∑ i, ∑ j, condX M ρ E A v i j * virtualValue E lam v i j =
        ∑ j, ∑ i, condX M ρ E A v i j * virtualValue E lam v i j := Finset.sum_comm
    have eR : ∑ _j : Fin m, Δ * ⨆ i, inflowRatio E lam v i =
        m * Δ * ⨆ i, inflowRatio E lam v i := by
      simp; ring
    rw [eL, eV]
    unfold posMaxSum
    rw [eR] at hsum
    have := mul_le_mul_of_nonneg_left hsum hf.le
    nlinarith [this]
  calc ∑ v, jointPMF E v * ∑ i, ∑ j, condX M ρ E A v i j * virtualValue E lam v i j +
        ∑ v, ∑ i, (∑ u : E.S i, lam i (Function.update v i u) (some (v i))) *
          (Δ * ∑ j, condX M ρ E A v i j)
      = ∑ v, (jointPMF E v * ∑ i, ∑ j, condX M ρ E A v i j * virtualValue E lam v i j +
        ∑ i, (∑ u : E.S i, lam i (Function.update v i u) (some (v i))) *
          (Δ * ∑ j, condX M ρ E A v i j)) := by rw [Finset.sum_add_distrib]
    _ ≤ ∑ v, (jointPMF E v * posMaxSum (fun i j => virtualValue E lam v i j) +
        m * Δ * (jointPMF E v * ⨆ i, inflowRatio E lam v i)) := Finset.sum_le_sum (fun v _ => hv v)
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; rfl

end ADCT14


open DSICCompComp.Supplement AuctionDualityCert

theorem solution {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (M : ValueModel n m) (ρ : ℕ) (hρ : 1 ≤ ρ)
    (E : FiniteSetting n m) (hE : IsDiscretization M ρ E) :
    (∀ lamG : DualVar E, (∀ i v w, 0 ≤ lamG i v w) → FlowConservation E lamG →
      contRev M ≤ dualObjective E lamG +
        m * (M.vmax / ρ) * ∑ t : (k : Fin n) → E.S k, jointPMF E t * ⨆ i, inflowRatio E lamG t i) ∧
    ∀ (P : (i : Fin n) → ((k : Fin n) → E.S k) → Matrix (E.S i) (E.S i) ℝ)
      (al : (i : Fin n) → ((k : Fin n) → E.S k) → E.S i → ℝ) (ε : ℝ), 0 < ε → ε < 1 →
      (∀ i v u w, 0 ≤ P i v u w) → (∀ i v u, ∑ w, P i v u w = 1 - al i v u) →
      (∀ i v u, ε ≤ al i v u) →
      (∀ i v u, P i (Function.update v i u) = P i v ∧ al i (Function.update v i u) = al i v) →
        ∑ t : (k : Fin n) → E.S k, jointPMF E t * (⨆ i, inflowRatio E (chainDual E P al) t i) ≤
            n * (1 - ε) / ε ∧
          contRev M ≤ dualObjective E (chainDual E P al) + m * n * (M.vmax / ρ) * (1 - ε) / ε := by
  refine ⟨fun lamG hnn hFC => ADCT14.main_a hn hρ hE lamG hnn hFC, ?_⟩
  intro P al ε hε0 hε1 hP hrow hal hdep
  obtain ⟨_, _, _, _, h5, h6⟩ := ADCChain.main E P al ε hε0 hε1 hP hrow hal hdep
  have hb := ADCChain.inflow_bound E hn P al ε hε0 hε1 hP hrow hal hdep
  refine ⟨hb, ?_⟩
  have ha := ADCT14.main_a hn hρ hE (chainDual E P al) h5 h6
  have hΔ : 0 ≤ (m : ℝ) * (M.vmax / ρ) :=
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg M.vmax_pos.le (Nat.cast_nonneg _))
  have := mul_le_mul_of_nonneg_left hb hΔ
  calc contRev M ≤ _ := ha
    _ ≤ dualObjective E (chainDual E P al) + m * (M.vmax / ρ) * (n * (1 - ε) / ε) := by linarith
    _ = _ := by ring
