-- Prove2me | solution 1 for AuctionDualityCert.theorem_12
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T02:36:39.516618+00:00
-- url     : https://prove2.me/submissions/b2f8932e-865b-4386-889f-591d9f9f76ac

import Mathlib
import Definitions.hex_1b.hex_8b.Def_DSICCompComp_Supplement_FlowConservation
import Definitions.hex_74.hex_29.Def_AuctionDualityCert_Grid
import Definitions.hex_17.hex_70.Def_AuctionDualityCert_Discrete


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



open MeasureTheory Set DSICCompComp.Supplement AuctionDualityCert

namespace ADCT12

variable {n m : ℕ}

/-- real profile of an option report profile (`∅ ↦ 0`) -/
noncomputable def ptR {E : FiniteSetting n m} (r : (k : Fin n) → Option (E.S k)) :
    Fin n → Fin m → ℝ :=
  fun k => (r k).elim 0 (fun t => (t : Fin m → ℝ))

open Classical in
/-- the shifted discrete mechanism: run `A` at `t - δ`, charge `p + x·δ` -/
noncomputable def shiftSol (E : FiniteSetting n m) (A : Mechanism n m)
    (δ : Fin n → Fin m → ℝ) : LPSolution E where
  x r i j := if ∀ k, r k ≠ none then A.x (ptR r - δ) i j else 0
  p r i := if ∀ k, r k ≠ none then A.p (ptR r - δ) i + ∑ j, A.x (ptR r - δ) i j * δ i j else 0

theorem grid_bounds {vmax : ℝ} {ρ : ℕ} (hv : 0 < vmax) (hρ : 1 ≤ ρ) {t : Fin m → ℝ}
    (ht : t ∈ gridPts m vmax ρ) (j : Fin m) : vmax / ρ ≤ t j ∧ t j ≤ vmax := by
  obtain ⟨k, hk1, hkρ, hk⟩ := ht j
  have hρ' : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have hΔ : 0 < vmax / ρ := div_pos hv hρ'
  have hρΔ : (ρ : ℝ) * (vmax / ρ) = vmax := by field_simp
  have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hkr : (k : ℝ) ≤ ρ := by exact_mod_cast hkρ
  rw [hk]; constructor <;> nlinarith

theorem ptR_some {E : FiniteSetting n m} (t : (k : Fin n) → E.S k) :
    ptR (E := E) (fun k => some (t k)) = fun k => (t k : Fin m → ℝ) := rfl

theorem ptR_dev {E : FiniteSetting n m} (v : (k : Fin n) → E.S k) (i : Fin n) (w : E.S i) :
    ptR (E := E) (fun k => some (Function.update v i w k)) =
      Function.update (fun k => (v k : Fin m → ℝ)) i (w : Fin m → ℝ) := by
  funext k
  by_cases h : k = i
  · subst h; simp [ptR]
  · simp [ptR, Function.update_of_ne h]

theorem update_sub (a : Fin n → Fin m → ℝ) (δ : Fin n → Fin m → ℝ) (i : Fin n) (b : Fin m → ℝ) :
    Function.update a i b - δ = Function.update (a - δ) i (b - δ i) := by
  funext k
  by_cases h : k = i
  · subst h; simp
  · simp [Function.update_of_ne h]

theorem discrete_step (E : FiniteSetting n m) (M : ValueModel n m) (ρ : ℕ) (hρ : 1 ≤ ρ)
    (hgrid : ∀ k (t : E.S k), (t : Fin m → ℝ) ∈ gridPts m M.vmax ρ)
    (A : Mechanism n m) (hA : IsAdmissible M A) (lam : DualVar E)
    (hnn : ∀ i v w, 0 ≤ lam i v w) (hFC : FlowConservation E lam)
    (δ : Fin n → Fin m → ℝ) (hδ : ∀ k j, 0 ≤ δ k j ∧ δ k j ≤ M.vmax / ρ) :
    ∑ t, jointPMF E t * ∑ i, A.p ((fun k => (t k : Fin m → ℝ)) - δ) i ≤
      ∑ t, jointPMF E t * posMaxSum (fun i j => virtualValue E lam t i j -
        ((t i : Fin m → ℝ) j - ((fun k => (t k : Fin m → ℝ)) - δ) i j)) := by
  obtain ⟨⟨_, hx0, hx1⟩, _, hdsic, hir, _⟩ := hA
  have hv := M.vmax_pos
  -- profiles t - δ lie in V
  have hV : ∀ a : Fin n → Fin m → ℝ, (∀ k, a k ∈ gridPts m M.vmax ρ) →
      a - δ ∈ profileSpace n m M.vmax := by
    intro a ha k j
    have := grid_bounds hv hρ (ha k) j
    have := hδ k j
    simp only [Pi.sub_apply]
    constructor <;> linarith
  have hVt : ∀ t : (k : Fin n) → E.S k, (fun k => (t k : Fin m → ℝ)) - δ ∈ profileSpace n m M.vmax :=
    fun t => hV _ (fun k => hgrid k (t k))
  set sol := shiftSol E A δ with hsol
  have hall : ∀ t : (k : Fin n) → E.S k, ∀ k, (fun k => some (t k) : (k : Fin n) → Option (E.S k)) k ≠ none :=
    fun t k => by simp
  have hnall : ∀ (v : (k : Fin n) → E.S k) (i : Fin n), ¬ ∀ k, devProfile E v i none k ≠ none := by
    intro v i h; exact h i (by simp [devProfile])
  have hsx : ∀ t : (k : Fin n) → E.S k, ∀ i j, sol.x (fun k => some (t k)) i j =
      A.x ((fun k => (t k : Fin m → ℝ)) - δ) i j := by
    intro t i j; simp only [hsol, shiftSol, if_pos (hall t), ptR_some]
  have hsp : ∀ t : (k : Fin n) → E.S k, ∀ i, sol.p (fun k => some (t k)) i =
      A.p ((fun k => (t k : Fin m → ℝ)) - δ) i +
        ∑ j, A.x ((fun k => (t k : Fin m → ℝ)) - δ) i j * δ i j := by
    intro t i; simp only [hsol, shiftSol, if_pos (hall t), ptR_some]
  have hx0' : ∀ v i j, sol.x (devProfile E v i none) i j = 0 := by
    intro v i j; simp only [hsol, shiftSol, if_neg (hnall v i)]
  have hp0' : ∀ v i, sol.p (devProfile E v i none) i = 0 := by
    intro v i; simp only [hsol, shiftSol, if_neg (hnall v i)]
  have hInP : InP E sol := by
    refine ⟨fun t j => ?_, fun t i j => ?_, hx0', hp0'⟩
    · simp only [hsx]; exact hx1 _ (hVt t) j
    · rw [hsx]; exact hx0 _ (hVt t) i j
  have hslack : ∀ v i w, 0 ≤ dsicSlack E sol v i w := by
    intro v i w
    have hdecomp : ∑ j, sol.x (fun k => some (v k)) i j * (v i : Fin m → ℝ) j -
        sol.p (fun k => some (v k)) i =
        ∑ j, A.x ((fun k => (v k : Fin m → ℝ)) - δ) i j * ((fun k => (v k : Fin m → ℝ)) - δ) i j -
          A.p ((fun k => (v k : Fin m → ℝ)) - δ) i := by
      simp only [hsx, hsp, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]; ring
    cases w with
    | none =>
      unfold dsicSlack
      simp only [hx0', hp0', zero_mul, Finset.sum_const_zero, sub_zero]
      rw [hdecomp]; exact hir _ (hVt v) i
    | some w =>
      unfold dsicSlack
      rw [hdecomp, ADCCore.dev_some]
      have hw := hgrid i w
      have hu : (w : Fin m → ℝ) - δ i ∈ valSet m M.vmax := by
        intro j
        have := grid_bounds hv hρ hw j; have := hδ i j
        simp only [Pi.sub_apply]; constructor <;> linarith
      have hd := hdsic _ (hVt v) i _ hu
      have hall' : ∀ k, (fun k => some (Function.update v i w k) :
          (k : Fin n) → Option (E.S k)) k ≠ none := fun k => by simp
      simp only [hsol, shiftSol, if_pos hall', ptR_dev, update_sub]
      have : ∑ j, A.x (Function.update ((fun k => (v k : Fin m → ℝ)) - δ) i ((w : Fin m → ℝ) - δ i)) i j *
            (v i : Fin m → ℝ) j -
          (A.p (Function.update ((fun k => (v k : Fin m → ℝ)) - δ) i ((w : Fin m → ℝ) - δ i)) i +
            ∑ j, A.x (Function.update ((fun k => (v k : Fin m → ℝ)) - δ) i ((w : Fin m → ℝ) - δ i)) i j
              * δ i j) =
          ∑ j, A.x (Function.update ((fun k => (v k : Fin m → ℝ)) - δ) i ((w : Fin m → ℝ) - δ i)) i j *
            ((fun k => (v k : Fin m → ℝ)) - δ) i j -
            A.p (Function.update ((fun k => (v k : Fin m → ℝ)) - δ) i ((w : Fin m → ℝ) - δ i)) i := by
        simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]; ring
      rw [this]; linarith
  have hmem : InPPlus E sol := ⟨hInP, hslack⟩
  have h1 := ADCCore.rev_le_of_slack E sol hx0' hp0' lam hnn hFC (fun _ _ _ => 0)
    (fun i v w => by have := hslack v i w; linarith)
  simp only [mul_zero, Finset.sum_const_zero, add_zero] at h1
  unfold lpRevenue at h1
  simp only [hsp, hsx] at h1
  -- rearrange
  have key : ∀ t : (k : Fin n) → E.S k,
      jointPMF E t * ∑ i, A.p ((fun k => (t k : Fin m → ℝ)) - δ) i =
        jointPMF E t * ∑ i, (A.p ((fun k => (t k : Fin m → ℝ)) - δ) i +
          ∑ j, A.x ((fun k => (t k : Fin m → ℝ)) - δ) i j * δ i j) -
        jointPMF E t * ∑ i, ∑ j, A.x ((fun k => (t k : Fin m → ℝ)) - δ) i j * δ i j := by
    intro t; rw [Finset.sum_add_distrib]; ring
  have key2 : ∀ t : (k : Fin n) → E.S k,
      jointPMF E t * ∑ i, ∑ j, A.x ((fun k => (t k : Fin m → ℝ)) - δ) i j * virtualValue E lam t i j -
        jointPMF E t * ∑ i, ∑ j, A.x ((fun k => (t k : Fin m → ℝ)) - δ) i j * δ i j ≤
      jointPMF E t * posMaxSum (fun i j => virtualValue E lam t i j -
        ((t i : Fin m → ℝ) j - ((fun k => (t k : Fin m → ℝ)) - δ) i j)) := by
    intro t
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (ADCCore.jointPMF_pos E t).le
    have := ADCCore.welfare_le_posMaxSum (fun i j => A.x ((fun k => (t k : Fin m → ℝ)) - δ) i j)
      (fun i j => virtualValue E lam t i j -
        ((t i : Fin m → ℝ) j - ((fun k => (t k : Fin m → ℝ)) - δ) i j))
      (fun i j => hx0 _ (hVt t) i j) (fun j => hx1 _ (hVt t) j)
    refine le_trans (le_of_eq ?_) this
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [Pi.sub_apply]; ring
  calc ∑ t, jointPMF E t * ∑ i, A.p ((fun k => (t k : Fin m → ℝ)) - δ) i
      = ∑ t, jointPMF E t * ∑ i, (A.p ((fun k => (t k : Fin m → ℝ)) - δ) i +
          ∑ j, A.x ((fun k => (t k : Fin m → ℝ)) - δ) i j * δ i j) -
        ∑ t, jointPMF E t * ∑ i, ∑ j, A.x ((fun k => (t k : Fin m → ℝ)) - δ) i j * δ i j := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun t _ => key t)
    _ ≤ ∑ t, jointPMF E t * ∑ i, ∑ j, A.x ((fun k => (t k : Fin m → ℝ)) - δ) i j *
          virtualValue E lam t i j -
        ∑ t, jointPMF E t * ∑ i, ∑ j, A.x ((fun k => (t k : Fin m → ℝ)) - δ) i j * δ i j := by
        linarith
    _ ≤ _ := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_le_sum (fun t _ => key2 t)

/-- the closed box of offsets `[0, Δ]^{n×m}` -/
def Bc (n m : ℕ) (Δ : ℝ) : Set (Fin n → Fin m → ℝ) :=
  Set.pi univ fun _ => Set.pi univ fun _ => Icc 0 Δ

def box (w : Fin n → Fin m → ℝ) (Δ : ℝ) : Set (Fin n → Fin m → ℝ) :=
  Set.pi univ fun k => Set.pi univ fun j => Icc (w k j - Δ) (w k j)

theorem preimage_box (w : Fin n → Fin m → ℝ) (Δ : ℝ) :
    (fun δ => w - δ) ⁻¹' box w Δ = Bc n m Δ := by
  ext δ
  simp only [box, Bc, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc,
    Pi.sub_apply]
  constructor
  · intro h k j; have := h k j; constructor <;> linarith [this.1, this.2]
  · intro h k j; have := h k j; constructor <;> linarith [this.1, this.2]

theorem measurableSet_Bc (Δ : ℝ) : MeasurableSet (Bc n m Δ) :=
  MeasurableSet.univ_pi (fun _ => MeasurableSet.univ_pi (fun _ => measurableSet_Icc))

variable {vmax : ℝ} {ρ : ℕ}

theorem cell_transform (hv : 0 < vmax) (hρ : 1 ≤ ρ) {w : Fin n → Fin m → ℝ}
    (hw : ∀ k, w k ∈ gridPts m vmax ρ) (F : (Fin n → Fin m → ℝ) → ℝ) :
    ∫ v in profileCell n m vmax ρ w, F v = ∫ δ in Bc n m (vmax / ρ), F (w - δ) := by
  rw [setIntegral_congr_set (ADCGrid.profileCell_ae hv hρ hw)]
  have hmp := Measure.measurePreserving_sub_left (volume : Measure (Fin n → Fin m → ℝ)) w
  have he := measurableEmbedding_subLeft w
  have := hmp.setIntegral_preimage_emb he F (box w (vmax / ρ))
  rw [preimage_box] at this
  rw [this]; rfl

theorem cell_integrable (hv : 0 < vmax) (hρ : 1 ≤ ρ) {w : Fin n → Fin m → ℝ}
    (hw : ∀ k, w k ∈ gridPts m vmax ρ) {F : (Fin n → Fin m → ℝ) → ℝ}
    (hF : IntegrableOn F (profileCell n m vmax ρ w)) :
    IntegrableOn (fun δ => F (w - δ)) (Bc n m (vmax / ρ)) := by
  have hmp := Measure.measurePreserving_sub_left (volume : Measure (Fin n → Fin m → ℝ)) w
  have he := measurableEmbedding_subLeft w
  have h2 : IntegrableOn F (box w (vmax / ρ)) :=
    hF.congr_set_ae (ADCGrid.profileCell_ae hv hρ hw).symm
  have := (hmp.integrableOn_comp_preimage he (f := F) (s := box w (vmax / ρ))).2 h2
  rw [preimage_box] at this
  exact this

theorem continuous_g [Nonempty (Fin n)] (a b : Fin n → Fin m → ℝ) :
    Continuous (fun v : Fin n → Fin m → ℝ => posMaxSum (fun i j => a i j - (b i j - v i j))) := by
  unfold posMaxSum
  refine continuous_finset_sum _ (fun j _ => continuous_const.max ?_)
  simp_rw [← Finset.sup'_univ_eq_ciSup]
  exact Continuous.finset_sup'_apply _ (fun i _ => by fun_prop)

theorem g_integrable [Nonempty (Fin n)] (hv : 0 < vmax) (hρ : 1 ≤ ρ) {w : Fin n → Fin m → ℝ}
    (hw : ∀ k, w k ∈ gridPts m vmax ρ) (a b : Fin n → Fin m → ℝ) :
    IntegrableOn (fun v : Fin n → Fin m → ℝ => posMaxSum (fun i j => a i j - (b i j - v i j)))
      (profileCell n m vmax ρ w) := by
  have hc : IsCompact (box w (vmax / ρ)) :=
    isCompact_univ_pi (fun k => isCompact_univ_pi (fun j => isCompact_Icc))
  have := (continuous_g a b).continuousOn.integrableOn_compact (μ := volume) hc
  exact this.congr_set_ae (ADCGrid.profileCell_ae hv hρ hw)

theorem measurableSet_profileSpace : MeasurableSet (profileSpace n m vmax) := by
  have : profileSpace n m vmax = Set.pi univ (fun _ => valSet m vmax) := by
    ext v; simp [profileSpace]
  rw [this]; exact MeasurableSet.univ_pi (fun _ => ADCGrid.measurableSet_valSet)

/-- `V` is the disjoint union of the cells of the grid profiles -/
theorem integral_V (E : FiniteSetting n m) (hv : 0 < vmax) (hρ : 1 ≤ ρ)
    (hS : ∀ k, (↑(E.S k) : Set (Fin m → ℝ)) = gridPts m vmax ρ)
    (F : (Fin n → Fin m → ℝ) → ℝ) (hF : IntegrableOn F (profileSpace n m vmax)) :
    ∫ v in profileSpace n m vmax, F v =
      ∑ t : (k : Fin n) → E.S k,
        ∫ v in profileCell n m vmax ρ (fun k => (t k : Fin m → ℝ)), F v := by
  have hU : profileSpace n m vmax =
      ⋃ t : (k : Fin n) → E.S k, profileCell n m vmax ρ (fun k => (t k : Fin m → ℝ)) := by
    ext v
    simp only [Set.mem_iUnion]
    constructor
    · intro hvV
      have hmem : ∀ k, roundVec (vmax / ρ) (v k) ∈ E.S k := fun k => by
        rw [← Finset.mem_coe, hS k]; exact ADCGrid.roundVec_mem_grid hv hρ (hvV k)
      exact ⟨fun k => ⟨_, hmem k⟩, fun k => ADCGrid.mem_cell_roundVec (hvV k)⟩
    · rintro ⟨t, ht⟩ k; exact (ht k).1
  have hsub : ∀ t : (k : Fin n) → E.S k,
      profileCell n m vmax ρ (fun k => (t k : Fin m → ℝ)) ⊆ profileSpace n m vmax :=
    fun t v hv k => (hv k).1
  rw [hU, integral_iUnion_fintype]
  · exact fun t => ADCGrid.measurableSet_profileCell _
  · intro t t' hne
    rw [Function.onFun, Set.disjoint_left]
    intro v h1 h2
    apply hne
    funext k
    apply Subtype.ext
    exact (h1 k).2.symm.trans (h2 k).2
  · exact fun t => hF.mono_set (hsub t)

theorem prod_const' (a : ℝ) : ∏ _i : Fin n, a = a ^ n := by simp

end ADCT12

open MeasureTheory DSICCompComp.Supplement AuctionDualityCert in
theorem ADCT12.main {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (M : ValueModel n m) (hU : IsUniform M)
    (ρ : ℕ) (hρ : 1 ≤ ρ) (EC : FiniteSetting n m) (hEC : IsDiscretization M ρ EC)
    (lamC : DualVar EC) (hnn : ∀ i v w, 0 ≤ lamC i v w) (hFC : FlowConservation EC lamC) :
    contRev M ≤ ∑ w : (k : Fin n) → EC.S k, jointPMF EC w *
      ⨍ v in profileCell n m M.vmax ρ (fun k => (w k : Fin m → ℝ)),
        posMaxSum (fun i j => virtualValue EC lamC w i j - ((w i : Fin m → ℝ) j - v i j)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hv := M.vmax_pos
  have hρ' : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have hΔ : 0 < M.vmax / ρ := div_pos hv hρ'
  obtain ⟨hS, hf⟩ := ADCGrid.discretization_uniform M hU hρ EC hEC
  have hgrid : ∀ k (t : EC.S k), (t : Fin m → ℝ) ∈ gridPts m M.vmax ρ := fun k t => by
    rw [← hS k]; exact t.2
  have hwg : ∀ t : (k : Fin n) → EC.S k, ∀ k, (fun k => (t k : Fin m → ℝ)) k ∈ gridPts m M.vmax ρ :=
    fun t k => hgrid k (t k)
  set c : ℝ := (((ρ : ℝ) ^ m)⁻¹) ^ n with hc
  set d : ℝ := ((M.vmax ^ m)⁻¹) ^ n with hd
  have hcpos : 0 < c := by positivity
  have hdpos : 0 < d := by positivity
  have hjp : ∀ w, jointPMF EC w = c := fun w => by
    simp only [jointPMF, hf]; exact ADCT12.prod_const' _
  have hjd : ∀ v ∈ profileSpace n m M.vmax, jointDensity M v = d := fun v hvV => by
    simp only [jointDensity, hU _ _ (hvV _)]; exact ADCT12.prod_const' _
  have hvol : ∀ t : (k : Fin n) → EC.S k,
      volume.real (profileCell n m M.vmax ρ (fun k => (t k : Fin m → ℝ))) =
        ((M.vmax / ρ) ^ m) ^ n := fun t => by
    rw [measureReal_def, ADCGrid.volume_profileCell hv hρ (hwg t)]
    simp [ENNReal.toReal_pow, ENNReal.toReal_ofReal hΔ.le]
  have hcd : c * (((M.vmax / ρ) ^ m) ^ n)⁻¹ = d := by
    rw [hc, hd, ← inv_pow ((M.vmax / ρ) ^ m) n, ← mul_pow, ← mul_inv, ← mul_pow,
      show (ρ : ℝ) * (M.vmax / ρ) = M.vmax by field_simp]
  -- rewrite the right-hand side
  set g : ((k : Fin n) → EC.S k) → (Fin n → Fin m → ℝ) → ℝ := fun w v =>
    posMaxSum (fun i j => virtualValue EC lamC w i j - ((w i : Fin m → ℝ) j - v i j)) with hg
  have hRHS : ∑ w : (k : Fin n) → EC.S k, jointPMF EC w *
      ⨍ v in profileCell n m M.vmax ρ (fun k => (w k : Fin m → ℝ)), g w v =
      d * ∑ w : (k : Fin n) → EC.S k,
        ∫ v in profileCell n m M.vmax ρ (fun k => (w k : Fin m → ℝ)), g w v := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [setAverage_eq, hvol, hjp, smul_eq_mul, ← mul_assoc, hcd]
  show contRev M ≤ ∑ w : (k : Fin n) → EC.S k, jointPMF EC w *
      ⨍ v in profileCell n m M.vmax ρ (fun k => (w k : Fin m → ℝ)), g w v
  rw [hRHS]
  -- the zero mechanism is admissible
  have hne : {r | ∃ A : Mechanism n m, IsAdmissible M A ∧ revenue M A = r}.Nonempty := by
    refine ⟨_, ⟨fun _ _ _ => 0, fun _ _ => 0⟩, ?_, rfl⟩
    refine ⟨⟨fun _ _ => measurable_const, fun _ _ _ _ => le_rfl, fun _ _ _ => by simp⟩,
      fun _ => measurable_const, fun _ _ _ _ _ => by simp, fun _ _ _ => by simp, ?_⟩
    simp
  refine csSup_le hne ?_
  rintro r ⟨A, hA, rfl⟩
  set h : (Fin n → Fin m → ℝ) → ℝ := fun v => ∑ i, A.p v i with hh
  have hint : IntegrableOn h (profileSpace n m M.vmax) := by
    have : IntegrableOn (fun v => d⁻¹ * (jointDensity M v * ∑ i, A.p v i))
        (profileSpace n m M.vmax) := Integrable.const_mul hA.2.2.2.2 d⁻¹
    refine IntegrableOn.congr_fun this (fun v hvV => ?_) ADCT12.measurableSet_profileSpace
    simp only [hjd v hvV, hh]; field_simp
  have hrev : revenue M A = d * ∫ v in profileSpace n m M.vmax, h v := by
    unfold revenue
    rw [← integral_const_mul]
    exact setIntegral_congr_fun ADCT12.measurableSet_profileSpace (fun v hvV => by
      simp only [hjd v hvV, hh])
  rw [hrev, ADCT12.integral_V EC hv hρ hS h hint]
  refine mul_le_mul_of_nonneg_left ?_ hdpos.le
  -- transform both sides to integrals over the offset box
  have hcellsub : ∀ t : (k : Fin n) → EC.S k,
      profileCell n m M.vmax ρ (fun k => (t k : Fin m → ℝ)) ⊆ profileSpace n m M.vmax :=
    fun t v hv k => (hv k).1
  simp only [ADCT12.cell_transform hv hρ (hwg _)]
  have hih : ∀ t : (k : Fin n) → EC.S k,
      IntegrableOn (fun δ => h ((fun k => (t k : Fin m → ℝ)) - δ)) (ADCT12.Bc n m (M.vmax / ρ)) :=
    fun t => ADCT12.cell_integrable hv hρ (hwg t) (hint.mono_set (hcellsub t))
  have hig : ∀ t : (k : Fin n) → EC.S k,
      IntegrableOn (fun δ => g t ((fun k => (t k : Fin m → ℝ)) - δ)) (ADCT12.Bc n m (M.vmax / ρ)) :=
    fun t => ADCT12.cell_integrable hv hρ (hwg t) (ADCT12.g_integrable hv hρ (hwg t) _ _)
  rw [← integral_finsetSum _ (fun t _ => hih t), ← integral_finsetSum _ (fun t _ => hig t)]
  refine setIntegral_mono_on (integrable_finsetSum _ (fun t _ => hih t))
    (integrable_finsetSum _ (fun t _ => hig t)) (ADCT12.measurableSet_Bc _) (fun δ hδ => ?_)
  have hδ' : ∀ k j, 0 ≤ δ k j ∧ δ k j ≤ M.vmax / ρ := by
    intro k j; have := hδ k (Set.mem_univ _) j (Set.mem_univ _); exact this
  have := ADCT12.discrete_step EC M ρ hρ hgrid A hA lamC hnn hFC δ hδ'
  simp only [hjp, ← Finset.mul_sum] at this
  exact le_of_mul_le_mul_left this hcpos


open MeasureTheory DSICCompComp.Supplement AuctionDualityCert

theorem solution {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (M : ValueModel n m) (hU : IsUniform M)
    (ρ : ℕ) (hρ : 1 ≤ ρ) (EC : FiniteSetting n m) (hEC : IsDiscretization M ρ EC)
    (lamC : DualVar EC) (hnn : ∀ i v w, 0 ≤ lamC i v w) (hFC : FlowConservation EC lamC) :
    contRev M ≤ ∑ w : (k : Fin n) → EC.S k, jointPMF EC w *
      ⨍ v in profileCell n m M.vmax ρ (fun k => (w k : Fin m → ℝ)),
        posMaxSum (fun i j => virtualValue EC lamC w i j - ((w i : Fin m → ℝ) j - v i j)) :=
  ADCT12.main hn hm M hU ρ hρ EC hEC lamC hnn hFC
