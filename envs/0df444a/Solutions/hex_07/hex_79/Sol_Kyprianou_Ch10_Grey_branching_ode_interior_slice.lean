-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.branching_ode_interior_slice
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T03:44:11.966488+00:00
-- url     : https://prove2.me/submissions/8650536b-ffd5-4dc2-a0ff-3e14333038c5

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Theorems.hex_26.hex_18.Thm_Kyprianou_Ch10_Grey_branching_psi_continuous_convex
import Theorems.hex_dc.hex_85.Thm_Kyprianou_Ch10_Grey_branching_psi_sign_structure
import Theorems.hex_ab.hex_61.Thm_Kyprianou_Ch10_Grey_branching_time_map
import Theorems.hex_56.hex_87.Thm_Kyprianou_Ch10_Grey_branching_ode_inverse_branch
import Theorems.hex_85.hex_2b.Thm_Kyprianou_Ch10_Grey_branching_ode_inverse_branch_tail
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

/-- Step B4b-B of the keystone cumulant-ODE build: the interior θ-slice at a
non-root θ > 0.

Let `f(q) = psi T (toNNReal q)` and `Φ(w) = ∫_θ^w dq / f(q)`. Let `a` be the
supremum of the roots below θ (or 0 if there are none) and `b` the infimum of
the roots above θ (when one exists). Then `f` never vanishes on `(a, b)`,
and `Φ` is surjective onto the negative half-line: if `f(θ) > 0` the slice
decreases toward `a`, and `Φ(w) → -∞` as `w ↓ a` — at a root `a > 0` by
B3's left divergence (2L), at `a = 0` by B3's divergence (3a) under the
convexity linear bound `|f(q)| ≤ (f(θ)/θ) q`; if `f(θ) < 0` the slice
increases toward `b`, and `Φ(w) → -∞` as `w ↑ b` — at a root `b` by B3's
right divergence (2R), and with no root above by the B2 linear lower bound
comparison with `1/(A + Bq)` (logarithmic divergence). The slice itself is
then B4a (finite `b`) or its right-unbounded tail variant (no root above). -/
theorem solution (T : Mechanism.Parameters) :
    ∀ (θ : ℝ≥0), 0 < (θ : ℝ) → Mechanism.psi T θ ≠ 0 →
      ∃ v : ℝ → ℝ, v 0 = θ ∧ (∀ t, 0 ≤ t → 0 ≤ v t) ∧
        (∀ t, 0 ≤ t → HasDerivWithinAt (fun s => v s)
          (-(Mechanism.psi T (Real.toNNReal (v t)))) (Ici 0) t) := by
  classical
  intro θ hθpos hθne
  have hB2 := Kyprianou.Ch10.Grey.branching_psi_sign_structure T
  have hB3 := Kyprianou.Ch10.Grey.branching_time_map T
  have hB4a := Kyprianou.Ch10.Grey.branching_ode_inverse_branch T
  have hTail := Kyprianou.Ch10.Grey.branching_ode_inverse_branch_tail T
  obtain ⟨_, hcontpsi, hconv⟩ :=
    Kyprianou.Ch10.Grey.branching_psi_continuous_convex T
  have htoNN : Continuous Real.toNNReal := by
    rw [show Real.toNNReal = fun x : ℝ => ⟨max x 0, le_max_right x 0⟩ from rfl]
    exact Continuous.subtype_mk (continuous_id.max continuous_const)
      (fun x => le_max_right x 0)
  have hcont : Continuous (fun q : ℝ => Mechanism.psi T (Real.toNNReal q)) :=
    hcontpsi.comp htoNN
  have hθne' : Mechanism.psi T (Real.toNNReal (θ : ℝ)) ≠ 0 := by
    rw [Real.toNNReal_coe]; exact hθne
  have hθne0 : (θ : ℝ) ≠ 0 := hθpos.ne'
  -- `psi T 0 = -killing ≤ 0`.
  have hpsi0 : Mechanism.psi T 0 = -(T.killing : ℝ) := by
    simp [Mechanism.psi, Mechanism.jumpIntegrand]
  have hf0 : Mechanism.psi T (Real.toNNReal 0) = -(T.killing : ℝ) := by
    rw [Real.toNNReal_zero]; exact hpsi0
  have hkill0 : Mechanism.psi T (Real.toNNReal 0) ≤ 0 := by
    rw [hf0]; exact neg_nonpos.mpr (NNReal.coe_nonneg _)
  -- θ is an interior point of the nonvanishing set.
  obtain ⟨δ, hδpos, hδne⟩ : ∃ δ : ℝ, 0 < δ ∧
      ∀ q ∈ Ioo ((θ : ℝ) - δ) ((θ : ℝ) + δ),
        Mechanism.psi T (Real.toNNReal q) ≠ 0 := by
    have hopen : IsOpen {q : ℝ | Mechanism.psi T (Real.toNNReal q) ≠ 0} := by
      have heq : {q : ℝ | Mechanism.psi T (Real.toNNReal q) ≠ 0}
          = (fun q => Mechanism.psi T (Real.toNNReal q)) ⁻¹' {0}ᶜ := by
        ext q; simp
      rw [heq]
      exact isOpen_compl_singleton.preimage hcont
    obtain ⟨δ, hδpos, hδball⟩ := Metric.isOpen_iff.mp hopen (θ : ℝ) hθne'
    refine ⟨δ, hδpos, fun q hq => ?_⟩
    apply hδball
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith [hq.1, hq.2]
  -- Root sets and the maximal nonvanishing interval (a, b).
  set Sleft : Set ℝ := {q : ℝ | q < (θ : ℝ) ∧
    Mechanism.psi T (Real.toNNReal q) = 0} with hSleft_def
  set Sright : Set ℝ := {q : ℝ | (θ : ℝ) < q ∧
    Mechanism.psi T (Real.toNNReal q) = 0} with hSright_def
  have hSleft_bdd : BddAbove Sleft := ⟨(θ : ℝ), fun q hq => hq.1.le⟩
  have hSright_bdd : BddBelow Sright := ⟨(θ : ℝ), fun q hq => hq.1.le⟩
  set a : ℝ := if Sleft.Nonempty then sSup Sleft else 0 with ha_def
  set b : ℝ := if Sright.Nonempty then sInf Sright else (θ : ℝ) + 1 with hb_def
  have ha0 : 0 ≤ a := by
    by_cases hne : Sleft.Nonempty
    · rw [ha_def, if_pos hne]
      obtain ⟨q0, hq0⟩ := hne
      by_cases hq0nn : 0 ≤ q0
      · exact le_trans hq0nn (le_csSup hSleft_bdd hq0)
      · have hq0neg : q0 < 0 := not_le.mp hq0nn
        have h0mem : (0 : ℝ) ∈ Sleft := by
          refine ⟨hθpos, ?_⟩
          have e1 : Real.toNNReal (0 : ℝ) = Real.toNNReal q0 := by
            rw [Real.toNNReal_zero, Real.toNNReal_of_nonpos hq0neg.le]
          rw [e1]; exact hq0.2
        exact le_csSup hSleft_bdd h0mem
    · rw [ha_def, if_neg hne]
  have haθ : a < (θ : ℝ) := by
    by_cases hne : Sleft.Nonempty
    · rw [ha_def, if_pos hne]
      apply lt_of_le_of_lt (csSup_le hne ?_) (by linarith : (θ : ℝ) - δ < (θ : ℝ))
      intro q hq
      by_contra hcon
      push Not at hcon
      exact hδne q ⟨hcon, by linarith [hq.1, hδpos]⟩ hq.2
    · rw [ha_def, if_neg hne]; exact hθpos
  have ha_le : ∀ q : ℝ, q < (θ : ℝ) →
      Mechanism.psi T (Real.toNNReal q) = 0 → q ≤ a := by
    intro q hq hfq
    by_cases hne : Sleft.Nonempty
    · rw [ha_def, if_pos hne]
      exact le_csSup hSleft_bdd ⟨hq, hfq⟩
    · exfalso; exact hne ⟨q, hq, hfq⟩
  have hane : ∀ q ∈ Ioo a (θ : ℝ),
      Mechanism.psi T (Real.toNNReal q) ≠ 0 := by
    intro q hq hfq
    exact (not_le.mpr hq.1) (ha_le q hq.2 hfq)
  have ha_root : Sleft.Nonempty →
      Mechanism.psi T (Real.toNNReal a) = 0 := by
    intro hne
    have hZ : IsClosed {q : ℝ | Mechanism.psi T (Real.toNNReal q) = 0} :=
      isClosed_singleton.preimage hcont
    have hmem : a ∈ closure Sleft := by
      rw [ha_def, if_pos hne]
      exact csSup_mem_closure hne hSleft_bdd
    have hsub : closure Sleft ⊆
        {q : ℝ | Mechanism.psi T (Real.toNNReal q) = 0} := by
      rw [IsClosed.closure_subset_iff hZ]
      intro q hq; exact hq.2
    exact hsub hmem
  have hbθ : Sright.Nonempty → (θ : ℝ) < b := by
    intro hne
    rw [hb_def, if_pos hne]
    apply lt_of_lt_of_le (by linarith : (θ : ℝ) < (θ : ℝ) + δ) (le_csInf hne ?_)
    intro q hq
    by_contra hcon
    push Not at hcon
    exact hδne q ⟨by linarith [hq.1, hδpos], hcon⟩ hq.2
  have hb_le : ∀ q : ℝ, (θ : ℝ) < q →
      Mechanism.psi T (Real.toNNReal q) = 0 → b ≤ q := by
    intro q hq hfq
    by_cases hne : Sright.Nonempty
    · rw [hb_def, if_pos hne]
      exact csInf_le hSright_bdd ⟨hq, hfq⟩
    · exfalso; exact hne ⟨q, hq, hfq⟩
  have hbne : ∀ q ∈ Ioo (θ : ℝ) b,
      Mechanism.psi T (Real.toNNReal q) ≠ 0 := by
    intro q hq hfq
    exact (not_le.mpr hq.2) (hb_le q hq.1 hfq)
  have hb_root : Sright.Nonempty →
      Mechanism.psi T (Real.toNNReal b) = 0 := by
    intro hne
    have hZ : IsClosed {q : ℝ | Mechanism.psi T (Real.toNNReal q) = 0} :=
      isClosed_singleton.preimage hcont
    have hmem : b ∈ closure Sright := by
      rw [hb_def, if_pos hne]
      exact csInf_mem_closure hne hSright_bdd
    have hsub : closure Sright ⊆
        {q : ℝ | Mechanism.psi T (Real.toNNReal q) = 0} := by
      rw [IsClosed.closure_subset_iff hZ]
      intro q hq; exact hq.2
    exact hsub hmem
  have hneIoo : ∀ q ∈ Ioo a b,
      Mechanism.psi T (Real.toNNReal q) ≠ 0 := by
    intro q hq
    rcases lt_trichotomy q (θ : ℝ) with h | h | h
    · exact hane q ⟨hq.1, h⟩
    · subst h; exact hθne'
    · exact hbne q ⟨h, hq.2⟩
  have hneIoi_of : ¬ Sright.Nonempty → ∀ q ∈ Ioi a,
      Mechanism.psi T (Real.toNNReal q) ≠ 0 := by
    intro hnr q hq hfq
    rcases lt_trichotomy q (θ : ℝ) with h | h | h
    · exact hane q ⟨hq, h⟩ hfq
    · subst h; exact hθne' hfq
    · exact hnr ⟨q, h, hfq⟩
  -- The time map anchored at θ.
  set Φ : ℝ → ℝ := fun w => ∫ q in (θ : ℝ)..w,
    (Mechanism.psi T (Real.toNNReal q))⁻¹ with hΦ_def
  have hΦθ : Φ (θ : ℝ) = 0 := by
    simp only [hΦ_def]
    exact intervalIntegral.integral_same
  -- Anchor shift: on a compact subinterval, Φ is (∫_{a'}^·) minus a constant.
  have hanchor : ∀ (a' b' w : ℝ), 0 < a' → a' ≤ b' →
      (∀ q ∈ Icc a' b', Mechanism.psi T (Real.toNNReal q) ≠ 0) →
      w ∈ Icc a' b' → (θ : ℝ) ∈ Icc a' b' →
      Φ w = (∫ q in a'..w, (Mechanism.psi T (Real.toNNReal q))⁻¹)
        - ∫ q in a'..(θ : ℝ), (Mechanism.psi T (Real.toNNReal q))⁻¹ := by
    intro a' b' w ha'pos ha'b' hne' hw hθ
    have hB3a := hB3.1 a' b' ha'pos ha'b' hne'
    have hInt1 : IntervalIntegrable (fun q => (Mechanism.psi T (Real.toNNReal q))⁻¹)
        volume a' (θ : ℝ) := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hθ.1]
      exact hB3a.1.mono (Icc_subset_Icc le_rfl hθ.2)
    have hInt2 : IntervalIntegrable (fun q => (Mechanism.psi T (Real.toNNReal q))⁻¹)
        volume (θ : ℝ) w := by
      apply ContinuousOn.intervalIntegrable
      exact hB3a.1.mono (fun q hq => by
        rw [Set.mem_uIcc] at hq
        rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨le_trans hθ.1 h1, le_trans h2 hw.2⟩
        · exact ⟨le_trans hw.1 h1, le_trans h2 hθ.2⟩)
    have hadd := intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2
    simp only [hΦ_def]
    rw [← hadd]
    ring
  -- Finite straddle (compact subinterval inside (a, b)).
  have hsub_fin : ∀ x y : ℝ, x ∈ Ioo a b → y ∈ Ioo a b →
      ∃ a' b' : ℝ, a < a' ∧ 0 < a' ∧ a' < x ∧ a' < y ∧ x < b' ∧ y < b' ∧ b' < b ∧
        a' ≤ b' ∧ (∀ q ∈ Icc a' b',
          Mechanism.psi T (Real.toNNReal q) ≠ 0) := by
    intro x y hx hy
    have hmin : a < min x y := lt_min hx.1 hy.1
    have hmax : max x y < b := max_lt hx.2 hy.2
    have hminx : min x y ≤ x := min_le_left _ _
    have hminy : min x y ≤ y := min_le_right _ _
    have hmaxx : x ≤ max x y := le_max_left _ _
    have hmaxy : y ≤ max x y := le_max_right _ _
    refine ⟨(a + min x y) / 2, (max x y + b) / 2, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith, by linarith, ?_⟩
    intro q hq
    apply hneIoo q
    constructor <;> linarith [hq.1, hq.2]
  have hΦderiv_fin : Sright.Nonempty → ∀ w ∈ Ioo a b,
      HasDerivAt Φ (Mechanism.psi T (Real.toNNReal w))⁻¹ w := by
    intro hR w hw
    obtain ⟨a', b', haa', ha'pos, ha'w, ha'θ, hwb', hθb', hb'b, ha'b', hne'⟩ :=
      hsub_fin w (θ : ℝ) hw ⟨haθ, hbθ hR⟩
    have hB3a := hB3.1 a' b' ha'pos ha'b' hne'
    have hderiv_a : HasDerivAt
        (fun u => ∫ q in a'..u, (Mechanism.psi T (Real.toNNReal q))⁻¹)
        (Mechanism.psi T (Real.toNNReal w))⁻¹ w :=
      hB3a.2.1 w ⟨ha'w.le, hwb'.le⟩
    have hEq : (fun u => (∫ q in a'..u, (Mechanism.psi T (Real.toNNReal q))⁻¹)
          - ∫ q in a'..(θ : ℝ), (Mechanism.psi T (Real.toNNReal q))⁻¹)
        =ᶠ[𝓝 w] Φ := by
      filter_upwards [Ioo_mem_nhds ha'w hwb'] with u hu
      exact (hanchor a' b' u ha'pos ha'b' hne' ⟨hu.1.le, hu.2.le⟩
        ⟨ha'θ.le, hθb'.le⟩).symm
    have h2 := hderiv_a.sub_const
      (∫ q in a'..(θ : ℝ), (Mechanism.psi T (Real.toNNReal q))⁻¹)
    exact h2.congr_of_eventuallyEq hEq.symm
  have hΦcont_fin : Sright.Nonempty → ContinuousOn Φ (Ioo a b) := by
    intro hR w hw
    exact (hΦderiv_fin hR w hw).continuousAt.continuousWithinAt
  have hΦcont_tail : ¬ Sright.Nonempty → ContinuousOn Φ (Ioi a) := by
    intro hnr
    have hneIoi := hneIoi_of hnr
    have hsub : ∀ x y : ℝ, x ∈ Ioi a → y ∈ Ioi a →
        ∃ a' b' : ℝ, a < a' ∧ 0 < a' ∧ a' < x ∧ a' < y ∧ x < b' ∧ y < b' ∧
          a' ≤ b' ∧ (∀ q ∈ Icc a' b',
            Mechanism.psi T (Real.toNNReal q) ≠ 0) := by
      intro x y hx hy
      have hmin : a < min x y := lt_min hx hy
      have hminx : min x y ≤ x := min_le_left _ _
      have hminy : min x y ≤ y := min_le_right _ _
      have hmaxx : x ≤ max x y := le_max_left _ _
      have hmaxy : y ≤ max x y := le_max_right _ _
      refine ⟨(a + min x y) / 2, max x y + 1, by linarith, by linarith, by linarith,
        by linarith, by linarith, by linarith, by linarith, ?_⟩
      intro q hq
      apply hneIoi q
      exact lt_of_lt_of_le (by linarith : a < (a + min x y) / 2) hq.1
    have hΦderiv : ∀ w ∈ Ioi a,
        HasDerivAt Φ (Mechanism.psi T (Real.toNNReal w))⁻¹ w := by
      intro w hw
      obtain ⟨a', b', haa', ha'pos, ha'w, ha'θ, hwb', hθb', ha'b', hne'⟩ :=
        hsub w (θ : ℝ) hw haθ
      have hB3a := hB3.1 a' b' ha'pos ha'b' hne'
      have hderiv_a : HasDerivAt
          (fun u => ∫ q in a'..u, (Mechanism.psi T (Real.toNNReal q))⁻¹)
          (Mechanism.psi T (Real.toNNReal w))⁻¹ w :=
        hB3a.2.1 w ⟨ha'w.le, hwb'.le⟩
      have hEq : (fun u => (∫ q in a'..u, (Mechanism.psi T (Real.toNNReal q))⁻¹)
            - ∫ q in a'..(θ : ℝ), (Mechanism.psi T (Real.toNNReal q))⁻¹)
          =ᶠ[𝓝 w] Φ := by
        filter_upwards [Ioo_mem_nhds ha'w hwb'] with u hu
        exact (hanchor a' b' u ha'pos ha'b' hne' ⟨hu.1.le, hu.2.le⟩
          ⟨ha'θ.le, hθb'.le⟩).symm
      have h2 := hderiv_a.sub_const
        (∫ q in a'..(θ : ℝ), (Mechanism.psi T (Real.toNNReal q))⁻¹)
      exact h2.congr_of_eventuallyEq hEq.symm
    intro w hw
    exact (hΦderiv w hw).continuousAt.continuousWithinAt
  -- Sign of f on each side, from the sign at θ by the intermediate value theorem.
  have hpos_left : 0 < Mechanism.psi T (Real.toNNReal (θ : ℝ)) →
      ∀ q ∈ Ioo a (θ : ℝ), 0 < Mechanism.psi T (Real.toNNReal q) := by
    intro hθpos' q hq
    by_contra hcon
    push Not at hcon
    rcases lt_or_eq_of_le hcon with hfq | hfq
    · have hmem : (0 : ℝ) ∈ Icc (Mechanism.psi T (Real.toNNReal q))
          (Mechanism.psi T (Real.toNNReal (θ : ℝ))) := ⟨hfq.le, hθpos'.le⟩
      obtain ⟨r, hr, hfr⟩ :=
        intermediate_value_Icc hq.2.le hcont.continuousOn hmem
      have hrθ : r < (θ : ℝ) := by
        by_contra hc
        push Not at hc
        have hreq : r = (θ : ℝ) := le_antisymm hr.2 hc
        rw [hreq] at hfr
        exact hθne' hfr
      exact hane r ⟨lt_of_lt_of_le hq.1 hr.1, hrθ⟩ hfr
    · exact hane q hq hfq
  have hneg_right : Mechanism.psi T (Real.toNNReal (θ : ℝ)) < 0 →
      ∀ q ∈ Ioo (θ : ℝ) b, Mechanism.psi T (Real.toNNReal q) < 0 := by
    intro hθneg' q hq
    by_contra hcon
    push Not at hcon
    rcases le_iff_lt_or_eq.mp hcon with hfq | hfq
    · have hmem : (0 : ℝ) ∈ Icc (Mechanism.psi T (Real.toNNReal (θ : ℝ)))
          (Mechanism.psi T (Real.toNNReal q)) := ⟨hθneg'.le, hfq.le⟩
      obtain ⟨r, hr, hfr⟩ :=
        intermediate_value_Icc hq.1.le hcont.continuousOn hmem
      have hrθ : (θ : ℝ) < r := by
        by_contra hc
        push Not at hc
        have hreq : r = (θ : ℝ) := le_antisymm hc hr.1
        rw [hreq] at hfr
        exact hθne' hfr
      exact hbne r ⟨hrθ, lt_of_le_of_lt hr.2 hq.2⟩ hfr
    · exact hbne q hq hfq.symm
  have hneg_tail : ¬ Sright.Nonempty →
      Mechanism.psi T (Real.toNNReal (θ : ℝ)) < 0 →
      ∀ q ∈ Ioi (θ : ℝ), Mechanism.psi T (Real.toNNReal q) < 0 := by
    intro hnr hθneg' q hq
    by_contra hcon
    push Not at hcon
    rcases le_iff_lt_or_eq.mp hcon with hfq | hfq
    · have hmem : (0 : ℝ) ∈ Icc (Mechanism.psi T (Real.toNNReal (θ : ℝ)))
          (Mechanism.psi T (Real.toNNReal q)) := ⟨hθneg'.le, hfq.le⟩
      obtain ⟨r, hr, hfr⟩ :=
        intermediate_value_Icc hq.le hcont.continuousOn hmem
      have hrθ : (θ : ℝ) < r := by
        by_contra hc
        push Not at hc
        have hreq : r = (θ : ℝ) := le_antisymm hc hr.1
        rw [hreq] at hfr
        exact hθne' hfr
      exact hnr ⟨r, hrθ, hfr⟩
    · exact hnr ⟨q, hq, hfq.symm⟩
  -- Left divergence, from a divergence at the midpoint c.
  have hdivL_aux : ∀ (c : ℝ), c ∈ Ioo a (θ : ℝ) →
      Tendsto (fun v => |∫ q in v..c,
          (Mechanism.psi T (Real.toNNReal q))⁻¹|) (𝓝[>] a) atTop →
      0 < Mechanism.psi T (Real.toNNReal (θ : ℝ)) →
      ∀ K : ℝ, ∃ w1 ∈ Ioo a (θ : ℝ), Φ w1 < K := by
    intro c hcmem hdiv hθpos' K
    have hev := hdiv.eventually (Ioi_mem_atTop
      (|K| + |(∫ q in c..(θ : ℝ), (Mechanism.psi T (Real.toNNReal q))⁻¹)| + 1))
    have hIoo : ∀ᶠ v in 𝓝[>] a, v ∈ Ioo a c := Ioo_mem_nhdsGT hcmem.1
    obtain ⟨w1, hw1big, hw1mem⟩ := (hev.and hIoo).exists
    have hInt1 : IntervalIntegrable
        (fun q => (Mechanism.psi T (Real.toNNReal q))⁻¹) volume w1 c := by
      have hB3a := hB3.1 w1 c (by linarith [hw1mem.1, ha0])
        (by linarith [hw1mem.2]) (fun q hq =>
          hane q ⟨by linarith [hq.1, hw1mem.1], by linarith [hq.2, hcmem.2]⟩)
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le (by linarith [hw1mem.2] : w1 ≤ c)]
      exact hB3a.1
    have hInt2 : IntervalIntegrable
        (fun q => (Mechanism.psi T (Real.toNNReal q))⁻¹) volume c (θ : ℝ) := by
      have hB3a := hB3.1 c (θ : ℝ) (by linarith [hcmem.1, ha0])
        (by linarith [hcmem.2]) (fun q hq => by
          by_cases hqθ : q < (θ : ℝ)
          · exact hane q ⟨by linarith [hq.1, hcmem.1], hqθ⟩
          · have hqeq : q = (θ : ℝ) := by linarith [hq.2]
            rw [hqeq]; exact hθne')
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le (by linarith [hcmem.2] : c ≤ (θ : ℝ))]
      exact hB3a.1
    have hnonneg : 0 ≤ ∫ q in w1..c,
        (Mechanism.psi T (Real.toNNReal q))⁻¹ := by
      apply intervalIntegral.integral_nonneg (by linarith [hw1mem.2] : w1 ≤ c)
      intro q hq
      exact inv_nonneg.mpr (hpos_left hθpos' q
        ⟨by linarith [hq.1, hw1mem.1], by linarith [hq.2, hcmem.2]⟩).le
    have hadd : (∫ q in w1..(θ : ℝ), (Mechanism.psi T (Real.toNNReal q))⁻¹)
        = (∫ q in w1..c, (Mechanism.psi T (Real.toNNReal q))⁻¹)
          + ∫ q in c..(θ : ℝ), (Mechanism.psi T (Real.toNNReal q))⁻¹ :=
      (intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2).symm
    have hΦw1 : Φ w1 = -((∫ q in w1..c, (Mechanism.psi T (Real.toNNReal q))⁻¹)
        + ∫ q in c..(θ : ℝ), (Mechanism.psi T (Real.toNNReal q))⁻¹) := by
      simp only [hΦ_def]
      rw [← hadd, intervalIntegral.integral_symm]
    rw [abs_of_nonneg hnonneg] at hw1big
    refine ⟨w1, ⟨hw1mem.1, by linarith [hw1mem.2, hcmem.2]⟩, ?_⟩
    rw [hΦw1]
    have hC : -|(∫ q in c..(θ : ℝ), (Mechanism.psi T (Real.toNNReal q))⁻¹)|
        ≤ ∫ q in c..(θ : ℝ), (Mechanism.psi T (Real.toNNReal q))⁻¹ :=
      neg_abs_le _
    have hK : -|K| ≤ K := neg_abs_le _
    linarith [hw1big, hC, hK]
  -- Right divergence (finite right end), from a divergence at the midpoint c.
  have hdivR_aux : ∀ (c : ℝ), c ∈ Ioo (θ : ℝ) b →
      Tendsto (fun v => |∫ q in c..v,
          (Mechanism.psi T (Real.toNNReal q))⁻¹|) (𝓝[<] b) atTop →
      Mechanism.psi T (Real.toNNReal (θ : ℝ)) < 0 →
      ∀ K : ℝ, ∃ w1 ∈ Ioo (θ : ℝ) b, Φ w1 < K := by
    intro c hcmem hdiv hθneg' K
    have hev := hdiv.eventually (Ioi_mem_atTop
      (|K| + |(∫ q in (θ : ℝ)..c, (Mechanism.psi T (Real.toNNReal q))⁻¹)| + 1))
    have hIoo : ∀ᶠ v in 𝓝[<] b, v ∈ Ioo c b := Ioo_mem_nhdsLT hcmem.2
    obtain ⟨w1, hw1big, hw1mem⟩ := (hev.and hIoo).exists
    have hInt1 : IntervalIntegrable
        (fun q => (Mechanism.psi T (Real.toNNReal q))⁻¹) volume (θ : ℝ) c := by
      have hB3a := hB3.1 (θ : ℝ) c hθpos (by linarith [hcmem.1])
        (fun q hq => by
          by_cases hqθ : (θ : ℝ) < q
          · exact hbne q ⟨hqθ, by linarith [hq.2, hcmem.2]⟩
          · have hqeq : q = (θ : ℝ) := by linarith [hq.1]
            rw [hqeq]; exact hθne')
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le (by linarith [hcmem.1] : (θ : ℝ) ≤ c)]
      exact hB3a.1
    have hInt2 : IntervalIntegrable
        (fun q => (Mechanism.psi T (Real.toNNReal q))⁻¹) volume c w1 := by
      have hB3a := hB3.1 c w1 (by linarith [hcmem.1, hθpos])
        (by linarith [hw1mem.1]) (fun q hq =>
          hbne q ⟨by linarith [hq.1, hcmem.1], by linarith [hq.2, hw1mem.2]⟩)
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le (by linarith [hw1mem.1] : c ≤ w1)]
      exact hB3a.1
    have hnonpos : (∫ q in c..w1,
        (Mechanism.psi T (Real.toNNReal q))⁻¹) ≤ 0 := by
      rw [← neg_nonneg, ← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_nonneg (by linarith [hw1mem.1] : c ≤ w1)
      intro q hq
      exact neg_nonneg.mpr (inv_nonpos.mpr (hneg_right hθneg' q
        ⟨by linarith [hq.1, hcmem.1], by linarith [hq.2, hw1mem.2]⟩).le)
    have hadd : (∫ q in (θ : ℝ)..w1, (Mechanism.psi T (Real.toNNReal q))⁻¹)
        = (∫ q in (θ : ℝ)..c, (Mechanism.psi T (Real.toNNReal q))⁻¹)
          + ∫ q in c..w1, (Mechanism.psi T (Real.toNNReal q))⁻¹ :=
      (intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2).symm
    have hΦw1 : Φ w1 = (∫ q in (θ : ℝ)..c,
        (Mechanism.psi T (Real.toNNReal q))⁻¹)
        + ∫ q in c..w1, (Mechanism.psi T (Real.toNNReal q))⁻¹ := by
      simp only [hΦ_def]
      exact hadd
    rw [abs_of_nonpos hnonpos] at hw1big
    refine ⟨w1, ⟨by linarith [hw1mem.1, hcmem.1], hw1mem.2⟩, ?_⟩
    rw [hΦw1]
    have hC : (∫ q in (θ : ℝ)..c, (Mechanism.psi T (Real.toNNReal q))⁻¹)
        ≤ |(∫ q in (θ : ℝ)..c, (Mechanism.psi T (Real.toNNReal q))⁻¹)| :=
      le_abs_self _
    have hK : -|K| ≤ K := neg_abs_le _
    linarith [hw1big, hC, hK]
  -- Left divergence: B3 (3a) at a = 0, B3 (2L) at a root a > 0.
  have hdivL : 0 < Mechanism.psi T (Real.toNNReal (θ : ℝ)) →
      ∀ K : ℝ, ∃ w1 ∈ Ioo a (θ : ℝ), Φ w1 < K := by
    intro hθpos' K
    by_cases ha0eq : a = 0
    · have hf0eq : Mechanism.psi T (Real.toNNReal 0) = 0 := by
        have hge : 0 ≤ Mechanism.psi T (Real.toNNReal 0) := by
          by_contra hc
          push Not at hc
          have hpos2 : 0 < Mechanism.psi T (Real.toNNReal ((θ : ℝ) / 2)) :=
            hpos_left hθpos' _ ⟨by rw [ha0eq]; exact half_pos hθpos,
              half_lt_self hθpos⟩
          have hmem : (0 : ℝ) ∈ Icc (Mechanism.psi T (Real.toNNReal 0))
              (Mechanism.psi T (Real.toNNReal ((θ : ℝ) / 2))) :=
            ⟨hc.le, hpos2.le⟩
          obtain ⟨r, hr, hfr⟩ := intermediate_value_Icc
            (show (0 : ℝ) ≤ (θ : ℝ) / 2 by linarith) hcont.continuousOn hmem
          have hr0 : 0 < r := by
            by_contra hc2
            push Not at hc2
            have hreq : r = 0 := le_antisymm hc2 hr.1
            rw [hreq] at hfr
            exact absurd hfr (ne_of_lt hc)
          have hrθ : r < (θ : ℝ) :=
            lt_of_le_of_lt hr.2 (by linarith : (θ : ℝ) / 2 < (θ : ℝ))
          exact hane r ⟨ha0eq.symm ▸ hr0, hrθ⟩ hfr
        exact le_antisymm hkill0 hge
      have hlin : ∃ c : ℝ, 0 < c ∧ ∀ q ∈ Ioc (0 : ℝ) (θ : ℝ),
          |Mechanism.psi T (Real.toNNReal q)| ≤ c * q := by
        refine ⟨Mechanism.psi T (Real.toNNReal (θ : ℝ)) / (θ : ℝ),
          div_pos hθpos' hθpos, fun q hq => ?_⟩
        have hqpos : 0 < q := hq.1
        rcases lt_or_eq_of_le hq.2 with hqθ | hqθ
        · have hconv_q : Mechanism.psi T (Real.toNNReal q) ≤
              (q / (θ : ℝ)) * Mechanism.psi T (Real.toNNReal (θ : ℝ)) := by
            have h := hconv.2 (show (0 : ℝ) ∈ Ici (0 : ℝ) from Set.mem_Ici.mpr le_rfl)
              (show (θ : ℝ) ∈ Ici (0 : ℝ) from hθpos.le)
              (show (0 : ℝ) ≤ 1 - q / (θ : ℝ) by
                rw [sub_nonneg, div_le_one hθpos]; exact hq.2)
              (show (0 : ℝ) ≤ q / (θ : ℝ) by positivity)
              (show (1 - q / (θ : ℝ)) + q / (θ : ℝ) = 1 by ring)
            simp only [smul_eq_mul] at h
            have heq : (1 - q / (θ : ℝ)) * (0 : ℝ) + (q / (θ : ℝ)) * (θ : ℝ)
                = q := by
              rw [mul_zero, zero_add, div_mul_cancel₀ _ hθne0]
            rw [heq, hf0eq] at h
            simpa using h
          have hfqnn : 0 ≤ Mechanism.psi T (Real.toNNReal q) :=
            (hpos_left hθpos' q ⟨ha0eq.symm ▸ hqpos, hqθ⟩).le
          rw [abs_of_nonneg hfqnn]
          calc Mechanism.psi T (Real.toNNReal q)
              ≤ (q / (θ : ℝ)) * Mechanism.psi T (Real.toNNReal (θ : ℝ)) :=
                hconv_q
            _ = (Mechanism.psi T (Real.toNNReal (θ : ℝ)) / (θ : ℝ)) * q := by
                ring_nf
        · subst hqθ
          rw [abs_of_nonneg hθpos'.le, div_mul_cancel₀ _ hθne0]
      have h3a := hB3.2.2.2.2.1 (θ : ℝ) hθpos hf0eq
        (fun q hq => hane q (ha0eq.symm ▸ hq)) hlin
      have hdiv : Tendsto (fun v => |∫ q in v..(θ : ℝ) / 2,
          (Mechanism.psi T (Real.toNNReal q))⁻¹|) (𝓝[>] a) atTop := by
        rw [ha0eq]; exact h3a
      exact hdivL_aux ((θ : ℝ) / 2)
        ⟨by rw [ha0eq]; exact half_pos hθpos, half_lt_self hθpos⟩ hdiv hθpos' K
    · have ha0' : 0 < a := lt_of_le_of_ne' ha0 ha0eq
      have hSne : Sleft.Nonempty := by
        by_contra hne
        have haeq : a = 0 := by rw [ha_def, if_neg hne]
        exact ha0eq haeq
      have hfa : Mechanism.psi T (Real.toNNReal a) = 0 := ha_root hSne
      have h2L := hB3.2.2.1 a ((θ : ℝ) - a) ha0' (by linarith [haθ])
        hfa (fun q hq => hane q ⟨by linarith [hq.1], by linarith [hq.2]⟩)
      exact hdivL_aux (a + ((θ : ℝ) - a) / 2)
        ⟨by linarith [haθ], by linarith [haθ]⟩ h2L hθpos' K
  -- Right divergence (finite right end): B3 (2R) at the root b.
  have hdivR : Sright.Nonempty → Mechanism.psi T (Real.toNNReal (θ : ℝ)) < 0 →
      ∀ K : ℝ, ∃ w1 ∈ Ioo (θ : ℝ) b, Φ w1 < K := by
    intro hR hθneg' K
    have hbθ' := hbθ hR
    have hfb : Mechanism.psi T (Real.toNNReal b) = 0 := hb_root hR
    have h2R := hB3.2.2.2.1 b (b - (θ : ℝ)) (by linarith [hbθ'])
      (by linarith [hbθ', hθpos]) hfb
      (fun q hq => hbne q ⟨by linarith [hq.1], by linarith [hq.2]⟩)
    exact hdivR_aux (b - (b - (θ : ℝ)) / 2)
      ⟨by linarith [hbθ'], by linarith [hbθ']⟩ h2R hθneg' K
  -- Right divergence (no root above): B2 linear lower bound, log comparison.
  have hdivR_tail : Mechanism.psi T (Real.toNNReal (θ : ℝ)) < 0 →
      ¬ Sright.Nonempty →
      ∀ K : ℝ, ∃ w1 ∈ Ioi (θ : ℝ), Φ w1 < K := by
    intro hθneg' hnr K
    set A : ℝ := (T.killing : ℝ) + (T.jumps (Ici (1 : ℝ≥0))).toReal with hA_def
    set B : ℝ := |T.drift| with hB_def
    have hA0 : 0 ≤ A := by
      rw [hA_def]
      exact add_nonneg (NNReal.coe_nonneg _) ENNReal.toReal_nonneg
    have hB0 : 0 ≤ B := abs_nonneg _
    have hABθ : 0 < A + B * (θ : ℝ) := by
      have hlb := hB2.2.2.2.2 (θ : ℝ) hθpos.le
      rw [hA_def, hB_def]
      linarith [hlb, hθneg']
    set Q0 : ℝ := max (θ : ℝ) 1 with hQ0_def
    have hQ0θ : (θ : ℝ) ≤ Q0 := le_max_left _ _
    have hQ01 : (1 : ℝ) ≤ Q0 := le_max_right _ _
    have hQ0pos : 0 < Q0 := lt_of_lt_of_le one_pos hQ01
    have hQ0ne : Q0 ≠ 0 := hQ0pos.ne'
    have hAQ0 : 0 < A + B * Q0 := by
      have hle : B * (θ : ℝ) ≤ B * Q0 :=
        mul_le_mul_of_nonneg_left hQ0θ hB0
      linarith [hABθ, hle]
    have hAQ0ne : A + B * Q0 ≠ 0 := hAQ0.ne'
    set c1 : ℝ := Q0 / (A + B * Q0) with hc1_def
    have hc1pos : 0 < c1 := by
      rw [hc1_def]
      exact div_pos hQ0pos hAQ0
    have hpt : ∀ q : ℝ, Q0 ≤ q →
        (Mechanism.psi T (Real.toNNReal q))⁻¹ ≤
          -(Q0 / ((A + B * Q0) * q)) := by
      intro q hq
      have hq0 : 0 ≤ q := le_trans hQ0pos.le hq
      have hqθ : (θ : ℝ) ≤ q := le_trans hQ0θ hq
      have hfq : Mechanism.psi T (Real.toNNReal q) < 0 := by
        rcases eq_or_lt_of_le hqθ with h | h
        · rw [← h]; exact hθneg'
        · exact hneg_tail hnr hθneg' q h
      have hlb := hB2.2.2.2.2 q hq0
      have habs : |Mechanism.psi T (Real.toNNReal q)| ≤ A + B * q := by
        rw [abs_of_neg hfq, hA_def, hB_def]
        linarith [hlb]
      have hqpos : 0 < q := lt_of_lt_of_le hQ0pos hq
      have hqne : q ≠ 0 := hqpos.ne'
      have hle2 : A + B * q ≤ (A + B * Q0) * (q / Q0) := by
        have h1 : A ≤ A * (q / Q0) := by
          have hqq : (1 : ℝ) ≤ q / Q0 := by
            rw [le_div_iff₀ hQ0pos]; linarith [hq]
          calc A = A * 1 := (mul_one _).symm
            _ ≤ A * (q / Q0) := mul_le_mul_of_nonneg_left hqq hA0
        have h2 : B * q = B * Q0 * (q / Q0) := by
          rw [mul_assoc, mul_div_cancel₀ _ hQ0ne]
        rw [h2, add_mul]
        exact add_le_add h1 le_rfl
      have h3 : Q0 / ((A + B * Q0) * q)
          ≤ |Mechanism.psi T (Real.toNNReal q)|⁻¹ := by
        have e : Q0 / ((A + B * Q0) * q)
            = 1 / ((A + B * Q0) * (q / Q0)) := by
          rw [mul_div_assoc', one_div_div]
        rw [e, inv_eq_one_div]
        exact one_div_le_one_div_of_le (abs_pos.mpr (ne_of_lt hfq))
          (le_trans habs hle2)
      have h4 : (Mechanism.psi T (Real.toNNReal q))⁻¹
          = -|Mechanism.psi T (Real.toNNReal q)|⁻¹ := by
        rw [abs_of_neg hfq, inv_neg, neg_neg]
      rw [h4]
      exact neg_le_neg h3
    have hlogint : ∀ Q : ℝ, Q0 ≤ Q →
        (∫ q in Q0..Q, Q0 / ((A + B * Q0) * q))
          = c1 * (Real.log Q - Real.log Q0) := by
      intro Q hQ
      have hQpos : 0 < Q := lt_of_lt_of_le hQ0pos hQ
      have hlog : (∫ q in Q0..Q, (q : ℝ)⁻¹) = Real.log Q - Real.log Q0 := by
        have h0 : (0 : ℝ) ∉ Set.uIcc Q0 Q := by
          rw [Set.uIcc_of_le hQ]
          intro h
          rw [Set.mem_Icc] at h
          linarith [h.1, hQ0pos]
        simp only [← one_div, integral_one_div h0,
          Real.log_div (ne_of_gt hQpos) (ne_of_gt hQ0pos)]
      calc (∫ q in Q0..Q, Q0 / ((A + B * Q0) * q))
          = (Q0 / (A + B * Q0)) * ∫ q in Q0..Q, (q : ℝ)⁻¹ := by
            rw [← intervalIntegral.integral_const_mul]
            apply intervalIntegral.integral_congr
            intro q hq
            have hqpos : (0 : ℝ) < q := by
              rw [Set.mem_uIcc] at hq
              rcases hq with ⟨h1, -⟩ | ⟨h1, -⟩ <;> linarith [h1, hQ0pos, hQ]
            show Q0 / ((A + B * Q0) * q) = Q0 / (A + B * Q0) * q⁻¹
            rw [inv_eq_one_div, div_mul_div_comm, mul_one]
        _ = c1 * (Real.log Q - Real.log Q0) := by
            rw [hlog, hc1_def]
    have hIntθ : IntervalIntegrable
        (fun q => (Mechanism.psi T (Real.toNNReal q))⁻¹) volume (θ : ℝ) Q0 := by
      have hB3a := hB3.1 (θ : ℝ) Q0 hθpos hQ0θ (fun q hq => by
        rcases eq_or_lt_of_le hq.1 with h | h
        · rw [← h]; exact hθne'
        · intro hfq; exact hnr ⟨q, h, hfq⟩)
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hQ0θ]
      exact hB3a.1
    set Q : ℝ := Q0 * Real.exp ((|(∫ q in (θ : ℝ)..Q0,
      (Mechanism.psi T (Real.toNNReal q))⁻¹)| + |K| + 1) / c1) with hQ_def
    have hexp : 0 < Real.exp ((|(∫ q in (θ : ℝ)..Q0,
        (Mechanism.psi T (Real.toNNReal q))⁻¹)| + |K| + 1) / c1) :=
      Real.exp_pos _
    have hQ0lt : Q0 < Q := by
      have harg : (0 : ℝ) < (|(∫ q in (θ : ℝ)..Q0,
          (Mechanism.psi T (Real.toNNReal q))⁻¹)| + |K| + 1) / c1 :=
        div_pos (by positivity) hc1pos
      have hexp1 : (1 : ℝ) < Real.exp ((|(∫ q in (θ : ℝ)..Q0,
          (Mechanism.psi T (Real.toNNReal q))⁻¹)| + |K| + 1) / c1) :=
        Real.one_lt_exp_iff.mpr harg
      rw [hQ_def]
      calc Q0 = Q0 * 1 := (mul_one _).symm
        _ < Q0 * Real.exp _ := mul_lt_mul_of_pos_left hexp1 hQ0pos
    have hQgt : (θ : ℝ) < Q := lt_of_le_of_lt hQ0θ hQ0lt
    have hQge : Q0 ≤ Q := hQ0lt.le
    have hIntQ : IntervalIntegrable
        (fun q => (Mechanism.psi T (Real.toNNReal q))⁻¹) volume Q0 Q := by
      have hB3a := hB3.1 Q0 Q hQ0pos hQge (fun q hq =>
        hneIoi_of hnr q (lt_of_lt_of_le (lt_of_lt_of_le haθ hQ0θ) hq.1))
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hQge]
      exact hB3a.1
    have hΦQ : Φ Q = (∫ q in (θ : ℝ)..Q0,
        (Mechanism.psi T (Real.toNNReal q))⁻¹)
        + ∫ q in Q0..Q, (Mechanism.psi T (Real.toNNReal q))⁻¹ := by
      simp only [hΦ_def]
      exact (intervalIntegral.integral_add_adjacent_intervals hIntθ hIntQ).symm
    have hbound : (∫ q in Q0..Q, (Mechanism.psi T (Real.toNNReal q))⁻¹)
        ≤ -(c1 * (Real.log Q - Real.log Q0)) := by
      have hmono : (∫ q in Q0..Q, (Mechanism.psi T (Real.toNNReal q))⁻¹)
          ≤ ∫ q in Q0..Q, -(Q0 / ((A + B * Q0) * q)) := by
        refine intervalIntegral.integral_mono_on hQge hIntQ ?_ ?_
        · have hc : ContinuousOn (fun q : ℝ => Q0 / ((A + B * Q0) * q))
              (Icc Q0 Q) := by
            apply ContinuousOn.div continuousOn_const
            · exact continuousOn_const.mul continuousOn_id
            · intro q hq
              exact mul_ne_zero hAQ0ne (ne_of_gt (by linarith [hq.1, hQ0pos]))
          have hneg : ContinuousOn (fun q : ℝ => -(Q0 / ((A + B * Q0) * q)))
              (Icc Q0 Q) := hc.neg
          apply ContinuousOn.intervalIntegrable
          rw [Set.uIcc_of_le hQge]
          exact hneg
        · intro q hq
          exact hpt q (by linarith [hq.1])
      have hnegint : (∫ q in Q0..Q, -(Q0 / ((A + B * Q0) * q)))
          = -(c1 * (Real.log Q - Real.log Q0)) := by
        rw [intervalIntegral.integral_neg, hlogint Q hQge]
      rw [hnegint] at hmono
      exact hmono
    have hlogQ : Real.log Q - Real.log Q0
        = (|(∫ q in (θ : ℝ)..Q0, (Mechanism.psi T (Real.toNNReal q))⁻¹)|
          + |K| + 1) / c1 := by
      rw [hQ_def, Real.log_mul (ne_of_gt hQ0pos) (ne_of_gt hexp),
        Real.log_exp, add_sub_cancel_left]
    refine ⟨Q, hQgt, ?_⟩
    rw [hΦQ]
    rw [hlogQ] at hbound
    have hmul : c1 * ((|(∫ q in (θ : ℝ)..Q0,
        (Mechanism.psi T (Real.toNNReal q))⁻¹)| + |K| + 1) / c1)
        = |(∫ q in (θ : ℝ)..Q0, (Mechanism.psi T (Real.toNNReal q))⁻¹)|
          + |K| + 1 :=
      mul_div_cancel₀ _ hc1pos.ne'
    have hC0 : (∫ q in (θ : ℝ)..Q0, (Mechanism.psi T (Real.toNNReal q))⁻¹)
        ≤ |(∫ q in (θ : ℝ)..Q0, (Mechanism.psi T (Real.toNNReal q))⁻¹)| :=
      le_abs_self _
    have hK : -|K| ≤ K := neg_abs_le _
    linarith [hbound, hmul, hC0, hK]
  -- Assemble: case on the sign of f(θ), then on the existence of a root above.
  rcases lt_or_gt_of_ne hθne' with hθneg | hθpos'
  · by_cases hR : Sright.Nonempty
    · have hbθ' := hbθ hR
      have hsurj : ∀ t : ℝ, 0 ≤ t → ∃ w ∈ Ioo a b,
          (∫ q in (θ : ℝ)..w, (Mechanism.psi T (Real.toNNReal q))⁻¹) = -t := by
        intro t ht
        by_cases ht0 : t = 0
        · refine ⟨(θ : ℝ), ⟨haθ, hbθ'⟩, ?_⟩
          subst ht0; simp
        · obtain ⟨w1, hw1mem, hw1lt⟩ := hdivR hR hθneg (-t)
          have hcontI : ContinuousOn Φ (Icc (θ : ℝ) w1) :=
            (hΦcont_fin hR).mono (fun q hq =>
              ⟨lt_of_lt_of_le haθ hq.1, lt_of_le_of_lt hq.2 hw1mem.2⟩)
          have hmem : (-t) ∈ Icc (Φ w1) (Φ (θ : ℝ)) :=
            ⟨hw1lt.le, by rw [hΦθ]; linarith⟩
          obtain ⟨w, hw, hΦw⟩ :=
            intermediate_value_Icc' hw1mem.1.le hcontI hmem
          exact ⟨w, ⟨lt_of_lt_of_le haθ hw.1, lt_of_le_of_lt hw.2 hw1mem.2⟩,
            by simp only [hΦ_def] at hΦw; exact hΦw⟩
      obtain ⟨v, hv0, hvMem, hderiv⟩ := hB4a a (θ : ℝ) b ha0 haθ hbθ' hneIoo hsurj
      exact ⟨v, hv0, fun t ht => le_trans ha0 (hvMem t ht).1.le, hderiv⟩
    · have hsurj : ∀ t : ℝ, 0 ≤ t → ∃ w ∈ Ioi a,
          (∫ q in (θ : ℝ)..w, (Mechanism.psi T (Real.toNNReal q))⁻¹) = -t := by
        intro t ht
        by_cases ht0 : t = 0
        · refine ⟨(θ : ℝ), haθ, ?_⟩
          subst ht0; simp
        · obtain ⟨w1, hw1mem, hw1lt⟩ := hdivR_tail hθneg hR (-t)
          have hcontI : ContinuousOn Φ (Icc (θ : ℝ) w1) :=
            (hΦcont_tail hR).mono (fun q hq => lt_of_lt_of_le haθ hq.1)
          have hmem : (-t) ∈ Icc (Φ w1) (Φ (θ : ℝ)) :=
            ⟨hw1lt.le, by rw [hΦθ]; linarith⟩
          obtain ⟨w, hw, hΦw⟩ :=
            intermediate_value_Icc' hw1mem.le hcontI hmem
          exact ⟨w, lt_of_lt_of_le haθ hw.1,
            by simp only [hΦ_def] at hΦw; exact hΦw⟩
      obtain ⟨v, hv0, hvMem, hderiv⟩ := hTail a (θ : ℝ) ha0 haθ (hneIoi_of hR) hsurj
      exact ⟨v, hv0, fun t ht => le_trans ha0 (hvMem t ht).le, hderiv⟩
  · by_cases hR : Sright.Nonempty
    · have hbθ' := hbθ hR
      have hsurj : ∀ t : ℝ, 0 ≤ t → ∃ w ∈ Ioo a b,
          (∫ q in (θ : ℝ)..w, (Mechanism.psi T (Real.toNNReal q))⁻¹) = -t := by
        intro t ht
        by_cases ht0 : t = 0
        · refine ⟨(θ : ℝ), ⟨haθ, hbθ'⟩, ?_⟩
          subst ht0; simp
        · obtain ⟨w1, hw1mem, hw1lt⟩ := hdivL hθpos' (-t)
          have hcontI : ContinuousOn Φ (Icc w1 (θ : ℝ)) :=
            (hΦcont_fin hR).mono (fun q hq =>
              ⟨lt_of_lt_of_le hw1mem.1 hq.1, lt_of_le_of_lt hq.2 hbθ'⟩)
          have hmem : (-t) ∈ Icc (Φ w1) (Φ (θ : ℝ)) :=
            ⟨hw1lt.le, by rw [hΦθ]; linarith⟩
          obtain ⟨w, hw, hΦw⟩ :=
            intermediate_value_Icc hw1mem.2.le hcontI hmem
          exact ⟨w, ⟨lt_of_lt_of_le hw1mem.1 hw.1, lt_of_le_of_lt hw.2 hbθ'⟩,
            by simp only [hΦ_def] at hΦw; exact hΦw⟩
      obtain ⟨v, hv0, hvMem, hderiv⟩ := hB4a a (θ : ℝ) b ha0 haθ hbθ' hneIoo hsurj
      exact ⟨v, hv0, fun t ht => le_trans ha0 (hvMem t ht).1.le, hderiv⟩
    · have hsurj : ∀ t : ℝ, 0 ≤ t → ∃ w ∈ Ioi a,
          (∫ q in (θ : ℝ)..w, (Mechanism.psi T (Real.toNNReal q))⁻¹) = -t := by
        intro t ht
        by_cases ht0 : t = 0
        · refine ⟨(θ : ℝ), haθ, ?_⟩
          subst ht0; simp
        · obtain ⟨w1, hw1mem, hw1lt⟩ := hdivL hθpos' (-t)
          have hcontI : ContinuousOn Φ (Icc w1 (θ : ℝ)) :=
            (hΦcont_tail hR).mono (fun q hq => lt_of_lt_of_le hw1mem.1 hq.1)
          have hmem : (-t) ∈ Icc (Φ w1) (Φ (θ : ℝ)) :=
            ⟨hw1lt.le, by rw [hΦθ]; linarith⟩
          obtain ⟨w, hw, hΦw⟩ :=
            intermediate_value_Icc hw1mem.2.le hcontI hmem
          exact ⟨w, lt_of_lt_of_le hw1mem.1 hw.1,
            by simp only [hΦ_def] at hΦw; exact hΦw⟩
      obtain ⟨v, hv0, hvMem, hderiv⟩ := hTail a (θ : ℝ) ha0 haθ (hneIoi_of hR) hsurj
      exact ⟨v, hv0, fun t ht => le_trans ha0 (hvMem t ht).le, hderiv⟩
