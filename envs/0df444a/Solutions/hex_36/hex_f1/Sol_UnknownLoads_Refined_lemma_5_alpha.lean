-- Prove2me | solution 1 for UnknownLoads.Refined.lemma_5_alpha
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:09:02.459467+00:00
-- url     : https://prove2.me/submissions/da500566-260b-4564-b9fc-f57534a769b4

import Mathlib
import Definitions.hex_96.hex_3f.Def_BesbesZeevi_Parametric_PoissonProcess
import Definitions.hex_d2.hex_27.Def_UnknownLoads_Refined_Load
import Definitions.hex_8d.hex_66.Def_UnknownLoads_Refined_Construction
import Definitions.hex_58.hex_9f.Def_UnknownLoads_Refined_System
import Theorems.hex_36.hex_77.Thm_UnknownLoads_Refined_cadlag_integrableOn
import Theorems.hex_5c.hex_7d.Thm_UnknownLoads_Refined_proposition_8
import Theorems.hex_b1.hex_aa.Thm_UnknownLoads_Refined_simple_events
import Theorems.hex_e2.hex_3f.Thm_UnknownLoads_Refined_lemma_6


open MeasureTheory ProbabilityTheory Set Filter Topology

namespace UnknownLoads.Refined.Ev

open UnknownLoads.Refined

variable {D : LoadData} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α : ℕ → ℝ}

lemma lam_int (D : LoadData) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ D.T) :
    IntervalIntegrable D.lam volume s t := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hst]
  refine Measure.integrableOn_of_bounded (M := D.C) (by simp)
    D.lam_measurable.aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Icc (fun r hr => ?_)
  have h0 := D.lam_nonneg r ⟨hs.trans hr.1, hr.2.trans ht⟩
  rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact D.lam_le r ⟨hs.trans hr.1, hr.2.trans ht⟩

lemma cumRate_nonneg (D : LoadData) {s : ℝ} (hs : 0 ≤ s) (hsT : s ≤ D.T) : 0 ≤ D.cumRate s := by
  unfold LoadData.cumRate
  exact intervalIntegral.integral_nonneg hs (fun x hx => D.lam_nonneg x ⟨hx.1, hx.2.trans hsT⟩)

lemma cumRate_sub (D : LoadData) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ D.T) :
    D.cumRate t - D.cumRate s = ∫ x in s..t, D.lam x := by
  unfold LoadData.cumRate
  rw [← intervalIntegral.integral_add_adjacent_intervals (lam_int D le_rfl hs (hst.trans ht))
    (lam_int D hs hst ht)]
  ring

lemma cumRate_mono (D : LoadData) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ D.T) :
    D.cumRate s ≤ D.cumRate t := by
  have h := cumRate_sub D hs hst ht
  have : 0 ≤ ∫ x in s..t, D.lam x :=
    intervalIntegral.integral_nonneg hst (fun x hx => D.lam_nonneg x ⟨hs.trans hx.1, hx.2.trans ht⟩)
  linarith

lemma cumRate_lip (D : LoadData) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ D.T) :
    D.cumRate t - D.cumRate s ≤ D.C * (t - s) := by
  rw [cumRate_sub D hs hst ht]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t) (C := D.C)
    (f := D.lam) (fun x hx => by
      rw [uIoc_of_le hst] at hx
      have h0 := D.lam_nonneg x ⟨hs.trans hx.1.le, hx.2.trans ht⟩
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact D.lam_le x ⟨hs.trans hx.1.le, hx.2.trans ht⟩)
  rw [abs_of_nonneg (by linarith)] at this
  exact (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact this)

section prim

variable (prim : Primitives D Ω P) (n : ℕ) (ω : Ω)

lemma N_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ D.T) :
    prim.arrivals n ω s ≤ prim.arrivals n ω t := by
  unfold Primitives.arrivals
  exact (prim.N 0).mono ω (mul_nonneg n.cast_nonneg (cumRate_nonneg D hs (hst.trans ht)))
    (mul_le_mul_of_nonneg_left (cumRate_mono D hs hst ht) n.cast_nonneg)

/-- Right-continuity of the arrival process: it is locally constant to the right. -/
lemma N_right {τ : ℝ} (hτ : 0 ≤ τ) (hτT : τ < D.T) :
    ∃ δ > 0, ∀ r ∈ Ico τ (τ + δ), r ≤ D.T → prim.arrivals n ω r = prim.arrivals n ω τ := by
  set x0 := (n : ℝ) * D.cumRate τ with hx0
  have hx0nn : 0 ≤ x0 := mul_nonneg n.cast_nonneg (cumRate_nonneg D hτ hτT.le)
  have hrc := (prim.N 0).rightContinuous ω x0 hx0nn
  have hev : ∀ᶠ x in 𝓝[≥] x0, (prim.N 0).count x ω = (prim.N 0).count x0 ω := by
    have : Tendsto (fun s => (prim.N 0).count s ω) (𝓝[≥] x0)
        (𝓝 ((prim.N 0).count x0 ω)) := hrc
    rw [nhds_discrete, tendsto_pure] at this
    exact this
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGE_iff_exists_Ico_subset).mp hev
  have hC0 : 0 ≤ D.C :=
    (D.lam_nonneg 0 ⟨le_rfl, D.T_pos.le⟩).trans (D.lam_le 0 ⟨le_rfl, D.T_pos.le⟩)
  have hden : 0 < (n : ℝ) * D.C + 1 := by positivity
  refine ⟨(u - x0) / ((n : ℝ) * D.C + 1), div_pos (sub_pos.mpr hu) hden, ?_⟩
  intro r hr hrT
  have h1 := cumRate_lip D hτ hr.1 hrT
  have h2 := cumRate_mono D hτ hr.1 hrT
  have h3 : r - τ < (u - x0) / ((n : ℝ) * D.C + 1) := by linarith [hr.2]
  rw [lt_div_iff₀ hden] at h3
  have hx : (n : ℝ) * D.cumRate r ∈ Ico x0 u := by
    constructor
    · exact mul_le_mul_of_nonneg_left h2 n.cast_nonneg
    · have : (n : ℝ) * (D.cumRate r - D.cumRate τ) ≤ (n : ℝ) * (D.C * (r - τ)) :=
        mul_le_mul_of_nonneg_left h1 n.cast_nonneg
      have h4 : (n : ℝ) * (D.C * (r - τ)) ≤ ((n : ℝ) * D.C + 1) * (r - τ) := by
        nlinarith [hr.1]
      linarith
  unfold Primitives.arrivals
  exact hsub hx

end prim

/-- An `ℕ`-valued nondecreasing bounded function on `[0, t)` is eventually constant near `t⁻`. -/
lemma evconst (f : ℝ → ℕ) {t : ℝ} (ht : 0 < t) (M : ℕ)
    (hmono : ∀ s s', 0 ≤ s → s ≤ s' → s' < t → f s ≤ f s')
    (hb : ∀ s, 0 ≤ s → s < t → f s ≤ M) :
    ∃ s0 ∈ Ico 0 t, ∀ s ∈ Ico s0 t, f s = f s0 := by
  have hne : (f '' Ico 0 t).Nonempty := ⟨f 0, 0, ⟨le_rfl, ht⟩, rfl⟩
  have hbdd : BddAbove (f '' Ico 0 t) := ⟨M, by rintro _ ⟨s, hs, rfl⟩; exact hb s hs.1 hs.2⟩
  obtain ⟨s0, hs0, hfs0⟩ := Nat.sSup_mem hne hbdd
  refine ⟨s0, hs0, fun s hs => le_antisymm ?_ (hmono s0 s hs0.1 hs.1 hs.2)⟩
  rw [hfs0]
  exact le_csSup hbdd ⟨s, ⟨hs0.1.trans hs.1, hs.2⟩, rfl⟩

section sys

variable (sys : System D Ω P α) (n : ℕ) (ω : Ω)

/-- The departure count `n𝒟ₙ(t, i)` as a natural number. -/
noncomputable def Dc (i : ℕ) (s : ℝ) : ℕ :=
  if i = 0 then 0 else
    (sys.N i).count ((n : ℝ) * ∫ r in (0 : ℝ)..s, D.mu * i * (sys.q n ω r i - sys.q n ω r (i + 1))) ω

lemma dep_eq (i : ℕ) (s : ℝ) : sys.dep n ω s i = (1 / (n : ℝ)) * (Dc sys n ω i s : ℝ) := by
  unfold System.dep Primitives.departureProc Dc
  split_ifs <;> simp

variable {sys n ω}

lemma q_int (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω)) (i : ℕ) :
    IntegrableOn (fun r => sys.q n ω r i) (Icc 0 D.T) := by
  refine cadlag_integrableOn _ D.T (hsol.1 i) 1 (fun t ht => ?_)
  have := (hsol.2.2.1 t ht).2.1 i
  rw [abs_le]; constructor <;> linarith [this.1, this.2]

lemma Dc_mono (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω)) (i : ℕ) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ D.T) : Dc sys n ω i s ≤ Dc sys n ω i t := by
  unfold Dc
  split_ifs with hi
  · exact le_rfl
  · set g : ℝ → ℝ := fun r => D.mu * i * (sys.q n ω r i - sys.q n ω r (i + 1)) with hg
    have hgnn : ∀ r ∈ Icc 0 D.T, 0 ≤ g r := by
      intro r hr
      have hQ := hsol.2.2.1 r hr
      have := hQ.2.2 i
      have hmi : 0 ≤ D.mu * (i : ℝ) := mul_nonneg D.mu_pos.le i.cast_nonneg
      exact mul_nonneg hmi (by linarith)
    have hgint : ∀ a b, 0 ≤ a → a ≤ b → b ≤ D.T → IntervalIntegrable g volume a b := by
      intro a b ha hab hb
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
      have h1 := (q_int hsol i).mono_set (Icc_subset_Icc ha hb)
      have h2 := (q_int hsol (i + 1)).mono_set (Icc_subset_Icc ha hb)
      exact (h1.sub h2).const_mul _
    have h0 : 0 ≤ ∫ r in (0 : ℝ)..s, g r :=
      intervalIntegral.integral_nonneg hs (fun r hr => hgnn r ⟨hr.1, hr.2.trans (hst.trans ht)⟩)
    have h1 : ∫ r in (0 : ℝ)..t, g r = (∫ r in (0 : ℝ)..s, g r) + ∫ r in s..t, g r :=
      (intervalIntegral.integral_add_adjacent_intervals (hgint 0 s le_rfl hs (hst.trans ht))
        (hgint s t hs hst ht)).symm
    have h2 : 0 ≤ ∫ r in s..t, g r :=
      intervalIntegral.integral_nonneg hst (fun r hr => hgnn r ⟨hs.trans hr.1, hr.2.trans ht⟩)
    apply (sys.N i).mono ω (mul_nonneg n.cast_nonneg h0)
    apply mul_le_mul_of_nonneg_left _ n.cast_nonneg
    simp only [hg] at h1 h2 h0 ⊢
    linarith

lemma arr_congr {s t : ℝ} (h : sys.arrivals n ω s = sys.arrivals n ω t) (i : ℕ) :
    sys.arr n ω s i = sys.arr n ω t i := by
  unfold System.arr Primitives.arrivalProc
  rw [h]

lemma arr_succ {s t : ℝ} (h : sys.arrivals n ω t = sys.arrivals n ω s + 1) (i : ℕ) (hi : i ≠ 0) :
    sys.arr n ω t i = sys.arr n ω s i + (1 / (n : ℝ)) *
      route D.Δ (sys.U (sys.arrivals n ω t) ω)
        (Primitives.qLeft (sys.q n ω) (sys.jumpTime n ω (sys.arrivals n ω t)))
        (Function.leftLim (sys.ℓ n ω) (sys.jumpTime n ω (sys.arrivals n ω t))) i := by
  unfold System.arr Primitives.arrivalProc
  simp only [hi, if_false]
  rw [h, Finset.sum_Icc_succ_top (by omega), mul_add]

lemma ell_congr (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω)) {s t : ℝ}
    (hs : s ∈ Icc 0 D.T) (ht : t ∈ Icc 0 D.T) (h : sys.arrivals n ω s = sys.arrivals n ω t) :
    sys.ℓ n ω s = sys.ℓ n ω t := by
  have h1 := hsol.2.2.2.2 s hs
  have h2 := hsol.2.2.2.2 t ht
  rw [h] at h1
  exact_mod_cast h1.trans h2.symm

/-- Between arrivals the threshold is constant and the occupancy can only decrease. -/
lemma no_arrival (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω)) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ D.T) (h : sys.arrivals n ω s = sys.arrivals n ω t) :
    sys.ℓ n ω t = sys.ℓ n ω s ∧ ∀ i, sys.q n ω t i ≤ sys.q n ω s i := by
  have hsT : s ∈ Icc 0 D.T := ⟨hs, hst.trans ht⟩
  have htT : t ∈ Icc 0 D.T := ⟨hs.trans hst, ht⟩
  refine ⟨(ell_congr hsol hsT htT h).symm, fun i => ?_⟩
  have e1 := hsol.2.2.2.1 s hsT i
  have e2 := hsol.2.2.2.1 t htT i
  have ha := arr_congr (sys := sys) h i
  have hd := Dc_mono hsol i hs hst ht
  have hd' : sys.dep n ω s i ≤ sys.dep n ω t i := by
    rw [dep_eq, dep_eq]
    apply mul_le_mul_of_nonneg_left (by exact_mod_cast hd)
    positivity
  unfold System.arr at ha
  unfold System.dep at hd'
  linarith

/-- Near `t⁻`, the arrival count, the threshold, and a given coordinate of the occupancy and of
the departure count are constant, equal to their left limits. -/
lemma left_const (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω)) {t : ℝ}
    (ht : t ∈ Ioc 0 D.T) (i : ℕ) :
    ∃ s0 ∈ Ico 0 t, ∀ s ∈ Ico s0 t, sys.arrivals n ω s = sys.arrivals n ω s0 ∧
      Dc sys n ω i s = Dc sys n ω i s0 ∧ sys.q n ω s i = Primitives.qLeft (sys.q n ω) t i ∧
      sys.ℓ n ω s = Function.leftLim (sys.ℓ n ω) t ∧ sys.q n ω s i = sys.q n ω s0 i := by
  set f : ℝ → ℕ := fun s => sys.arrivals n ω s + Dc sys n ω i s with hf
  have hmono : ∀ s s', 0 ≤ s → s ≤ s' → s' < t → f s ≤ f s' := fun s s' hs hss' hs' =>
    add_le_add (N_mono sys.toPrimitives n ω hs hss' (hs'.le.trans ht.2))
      (Dc_mono hsol i hs hss' (hs'.le.trans ht.2))
  obtain ⟨s0, hs0, hc⟩ := evconst f ht.1 (f t) hmono
    (fun s hs hst => add_le_add (N_mono sys.toPrimitives n ω hs hst.le ht.2)
      (Dc_mono hsol i hs hst.le ht.2))
  have hboth : ∀ s ∈ Ico s0 t, sys.arrivals n ω s = sys.arrivals n ω s0 ∧
      Dc sys n ω i s = Dc sys n ω i s0 := by
    intro s hs
    have e := hc s hs
    have a1 := N_mono sys.toPrimitives n ω hs0.1 hs.1 (hs.2.le.trans ht.2)
    have a2 := Dc_mono hsol i hs0.1 hs.1 (hs.2.le.trans ht.2)
    simp only [hf] at e
    constructor <;> omega
  have hq : ∀ s ∈ Ico s0 t, sys.q n ω s i = sys.q n ω s0 i := by
    intro s hs
    obtain ⟨h1, h2⟩ := hboth s hs
    have hsT : s ∈ Icc 0 D.T := ⟨hs0.1.trans hs.1, hs.2.le.trans ht.2⟩
    have hs0T : s0 ∈ Icc 0 D.T := ⟨hs0.1, hs0.2.le.trans ht.2⟩
    rw [hsol.2.2.2.1 s hsT i, hsol.2.2.2.1 s0 hs0T i]
    have := arr_congr (sys := sys) h1 i
    unfold System.arr at this
    rw [this]
    have e1 := dep_eq sys n ω i s
    have e2 := dep_eq sys n ω i s0
    unfold System.dep at e1 e2
    rw [e1, e2, h2]
  have hℓ : ∀ s ∈ Ico s0 t, sys.ℓ n ω s = sys.ℓ n ω s0 := fun s hs =>
    ell_congr hsol ⟨hs0.1.trans hs.1, hs.2.le.trans ht.2⟩ ⟨hs0.1, hs0.2.le.trans ht.2⟩
      (hboth s hs).1
  have hmem : Ico s0 t ∈ 𝓝[<] t := Ico_mem_nhdsLT hs0.2
  have hqL : Primitives.qLeft (sys.q n ω) t i = sys.q n ω s0 i := by
    unfold Primitives.qLeft
    apply leftLim_eq_of_tendsto
    exact tendsto_const_nhds.congr' (eventually_of_mem hmem (fun s hs => (hq s hs).symm))
  have hℓL : Function.leftLim (sys.ℓ n ω) t = sys.ℓ n ω s0 := by
    apply leftLim_eq_of_tendsto
    exact tendsto_const_nhds.congr' (eventually_of_mem hmem (fun s hs => (hℓ s hs).symm))
  refine ⟨s0, hs0, fun s hs => ⟨(hboth s hs).1, (hboth s hs).2, ?_, ?_, hq s hs⟩⟩
  · rw [hqL]; exact hq s hs
  · rw [hℓL]; exact hℓ s hs

end sys

section jump

variable {sys : System D Ω P α} {n : ℕ} {ω : Ω}

lemma route_01 (Δ : ℕ) (u : ℝ) (q : ℕ → ℝ) (ℓ i : ℕ) :
    route Δ u q ℓ i = 0 ∨ route Δ u q ℓ i = 1 := by
  unfold route; split_ifs <;> simp

lemma route_nonneg (Δ : ℕ) (u : ℝ) (q : ℕ → ℝ) (ℓ i : ℕ) : 0 ≤ route Δ u q ℓ i := by
  rcases route_01 Δ u q ℓ i with h | h <;> rw [h] <;> norm_num

lemma route_le_one (Δ : ℕ) (u : ℝ) (q : ℕ → ℝ) (ℓ i : ℕ) : route Δ u q ℓ i ≤ 1 := by
  rcases route_01 Δ u q ℓ i with h | h <;> rw [h] <;> norm_num

/-- The left limit of the occupancy is an occupancy state. -/
lemma qLeft_mem (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω)) {t : ℝ}
    (ht : t ∈ Ioc 0 D.T) : Primitives.qLeft (sys.q n ω) t ∈ OccupancySpace := by
  have key : ∀ i j : ℕ, ∃ s ∈ Icc 0 D.T, sys.q n ω s i = Primitives.qLeft (sys.q n ω) t i ∧
      sys.q n ω s j = Primitives.qLeft (sys.q n ω) t j := by
    intro i j
    obtain ⟨s1, hs1, h1⟩ := left_const hsol ht i
    obtain ⟨s2, hs2, h2⟩ := left_const hsol ht j
    refine ⟨max s1 s2, ⟨le_max_of_le_left hs1.1, (max_lt hs1.2 hs2.2).le.trans ht.2⟩,
      (h1 _ ⟨le_max_left _ _, max_lt hs1.2 hs2.2⟩).2.2.1,
      (h2 _ ⟨le_max_right _ _, max_lt hs1.2 hs2.2⟩).2.2.1⟩
  refine ⟨?_, fun i => ?_, fun i => ?_⟩
  · obtain ⟨s, hs, h1, -⟩ := key 0 0
    rw [← h1]; exact (hsol.2.2.1 s hs).1
  · obtain ⟨s, hs, h1, -⟩ := key i i
    rw [← h1]; exact (hsol.2.2.1 s hs).2.1 i
  · obtain ⟨s, hs, h1, h2⟩ := key (i + 1) i
    rw [← h1, ← h2]; exact (hsol.2.2.1 s hs).2.2 i

/-- The jump of the system at an arrival epoch `t`. -/
lemma arrival_jump (hn : 1 ≤ n) (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω))
    (hsimp : sys.SimpleEvents n ω) {t : ℝ} (ht : t ∈ Ioc 0 D.T)
    (harr : ∀ s ∈ Ico 0 t, sys.arrivals n ω s < sys.arrivals n ω t) :
    1 ≤ sys.arrivals n ω t ∧ sys.jumpTime n ω (sys.arrivals n ω t) = t ∧
    (∃ s0 ∈ Ico 0 t, ∀ s ∈ Ico s0 t, sys.arrivals n ω s + 1 = sys.arrivals n ω t) ∧
    (∀ i, i ≠ 0 → sys.q n ω t i = Primitives.qLeft (sys.q n ω) t i + (1 / (n : ℝ)) *
      route D.Δ (sys.U (sys.arrivals n ω t) ω) (Primitives.qLeft (sys.q n ω) t)
        (Function.leftLim (sys.ℓ n ω) t) i) ∧
    (sys.ℓ n ω t : ℝ) = ((Function.leftLim (sys.ℓ n ω) t : ℕ) : ℝ) + (D.Δ : ℝ) *
      ((if Primitives.qLeft (sys.q n ω) t (Function.leftLim (sys.ℓ n ω) t) = 1 ∧
            (n : ℝ) * Primitives.qLeft (sys.q n ω) t (Function.leftLim (sys.ℓ n ω) t + D.Δ) ≥
              (n : ℝ) - 1 then (1 : ℝ) else 0) -
        (if Primitives.qLeft (sys.q n ω) t (Function.leftLim (sys.ℓ n ω) t) ≤ α n
          then (1 : ℝ) else 0)) := by
  obtain ⟨s0, hs0, h0⟩ := left_const hsol ht 0
  set m := sys.arrivals n ω s0 with hm
  have hNl : Function.leftLim (fun s => (sys.arrivals n ω s : ℝ)) t = m := by
    apply leftLim_eq_of_tendsto
    exact tendsto_const_nhds.congr' (eventually_of_mem (Ico_mem_nhdsLT hs0.2)
      (fun s hs => by simp only; rw [(h0 s hs).1]))
  have hsimpt := hsimp t ht
  have hj1 := hsimpt.1
  unfold jumpAt at hj1
  rw [hNl] at hj1
  have hlt := harr s0 hs0
  have hNt : sys.arrivals n ω t = m + 1 := by
    have : (sys.arrivals n ω t : ℝ) ≤ m + 1 := by linarith
    have h2 : sys.arrivals n ω t ≤ m + 1 := by exact_mod_cast this
    omega
  have hjt : sys.jumpTime n ω (sys.arrivals n ω t) = t := by
    unfold Primitives.jumpTime
    rw [if_neg (by omega)]
    apply le_antisymm
    · exact csInf_le ⟨0, fun s hs => hs.1⟩ ⟨ht.1.le, le_rfl⟩
    · refine le_csInf ⟨t, ht.1.le, le_rfl⟩ (fun s hs => ?_)
      by_contra hst
      push Not at hst
      have := harr s ⟨hs.1, hst⟩
      have h2 : sys.arrivals n ω t ≤ sys.arrivals n ω s := hs.2
      omega
  have hNjump : jumpAt (fun s => (sys.arrivals n ω s : ℝ)) t ≠ 0 := by
    unfold jumpAt; rw [hNl]; simp only; rw [hNt]; push_cast; norm_num
  have hDnj : ∀ i, jumpAt (fun s => (n : ℝ) * sys.dep n ω s i) t = 0 :=
    hsimpt.2.2.1.resolve_left hNjump
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨by omega, hjt, ⟨s0, hs0, fun s hs => by rw [(h0 s hs).1, hNt]⟩, ?_, ?_⟩
  · intro i hi
    obtain ⟨s1, hs1, h1⟩ := left_const hsol ht i
    set s' := max s0 s1 with hs'
    have hs'm : s' ∈ Ico s1 t := ⟨le_max_right _ _, max_lt hs0.2 hs1.2⟩
    have hs'0 : s' ∈ Ico s0 t := ⟨le_max_left _ _, max_lt hs0.2 hs1.2⟩
    have hNs' : sys.arrivals n ω t = sys.arrivals n ω s' + 1 := by
      rw [(h0 s' hs'0).1, hNt]
    -- no departure at `t`
    have hdep : sys.dep n ω t i = sys.dep n ω s' i := by
      have hj := hDnj i
      unfold jumpAt at hj
      have hL : Function.leftLim (fun s => (n : ℝ) * sys.dep n ω s i) t =
          (n : ℝ) * sys.dep n ω s1 i := by
        apply leftLim_eq_of_tendsto
        refine tendsto_const_nhds.congr' (eventually_of_mem (Ico_mem_nhdsLT hs1.2)
          (fun s hs => ?_))
        simp only
        rw [dep_eq, dep_eq, (h1 s hs).2.1]
      rw [hL] at hj
      have e2 : sys.dep n ω s' i = sys.dep n ω s1 i := by
        rw [dep_eq, dep_eq, (h1 s' hs'm).2.1]
      rw [e2]
      have : (n : ℝ) * (sys.dep n ω t i - sys.dep n ω s1 i) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · linarith
    have htT : t ∈ Icc 0 D.T := ⟨ht.1.le, ht.2⟩
    have hs'T : s' ∈ Icc 0 D.T := ⟨hs0.1.trans hs'0.1, hs'0.2.le.trans ht.2⟩
    have e1 := hsol.2.2.2.1 t htT i
    have e2 := hsol.2.2.2.1 s' hs'T i
    have ha := arr_succ (sys := sys) hNs' i hi
    rw [hjt] at ha
    unfold System.arr at ha
    unfold System.dep at hdep
    rw [← (h1 s' hs'm).2.2.1]
    rw [e1, e2, ha, hdep]
    ring
  · have htT : t ∈ Icc 0 D.T := ⟨ht.1.le, ht.2⟩
    have hs0T : s0 ∈ Icc 0 D.T := ⟨hs0.1, hs0.2.le.trans ht.2⟩
    have e1 := hsol.2.2.2.2 t htT
    have e2 := hsol.2.2.2.2 s0 hs0T
    rw [hNt, Finset.sum_Icc_succ_top (by omega), ← hNt, hjt] at e1
    have hl : ((Function.leftLim (sys.ℓ n ω) t : ℕ) : ℝ) = (sys.ℓ n ω s0 : ℝ) := by
      rw [(h0 s0 ⟨le_rfl, hs0.2⟩).2.2.2.1]
    rw [hl, e1, e2]
    ring

/-- Integrality: `n qₙ(t, i) ∈ ℤ`. -/
lemma q_integral (hn : 1 ≤ n) (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω))
    (hinit : ∀ i, ∃ k : ℕ, (n : ℝ) * sys.qInit n ω i = k) {t : ℝ} (ht : t ∈ Icc 0 D.T)
    (i : ℕ) : ∃ z : ℤ, (n : ℝ) * sys.q n ω t i = z := by
  have hnpos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨k, hk⟩ := hinit i
  have e := hsol.2.2.2.1 t ht i
  have hd := dep_eq sys n ω i t
  unfold System.dep at hd
  have harr : ∃ z : ℤ, (n : ℝ) * sys.arrivalProc n ω (sys.q n ω) (sys.ℓ n ω) t i = z := by
    unfold Primitives.arrivalProc
    split_ifs
    · exact ⟨0, by simp⟩
    · rw [← mul_assoc, mul_one_div_cancel hnpos, one_mul]
      refine Finset.sum_induction _ (fun x : ℝ => ∃ z : ℤ, x = z) ?_ ⟨0, by simp⟩ ?_
      · rintro a b ⟨za, rfl⟩ ⟨zb, rfl⟩; exact ⟨za + zb, by push_cast; ring⟩
      · intro j _
        rcases route_01 D.Δ (sys.U j ω) (Primitives.qLeft (sys.q n ω) (sys.jumpTime n ω j))
          (Function.leftLim (sys.ℓ n ω) (sys.jumpTime n ω j)) i with h | h
        · exact ⟨0, by rw [h]; simp⟩
        · exact ⟨1, by rw [h]; simp⟩
  obtain ⟨za, hza⟩ := harr
  refine ⟨k + za - Dc sys n ω i t, ?_⟩
  rw [e, hd, mul_sub, mul_add, hk, hza, ← mul_assoc, mul_one_div_cancel hnpos, one_mul]
  push_cast; ring

lemma qLeft_integral (hn : 1 ≤ n) (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω))
    (hinit : ∀ i, ∃ k : ℕ, (n : ℝ) * sys.qInit n ω i = k) {t : ℝ} (ht : t ∈ Ioc 0 D.T)
    (i : ℕ) : ∃ z : ℤ, (n : ℝ) * Primitives.qLeft (sys.q n ω) t i = z := by
  obtain ⟨s0, hs0, h0⟩ := left_const hsol ht i
  rw [← (h0 s0 ⟨le_rfl, hs0.2⟩).2.2.1]
  exact q_integral hn hsol hinit ⟨hs0.1, hs0.2.le.trans ht.2⟩ i

end jump

section r2

variable {sys : System D Ω P α} {n : ℕ} {ω : Ω}

/-- The first arrival after `s` (when there is one by time `t`). -/
lemma next_arrival {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ D.T)
    (hlt : sys.arrivals n ω s < sys.arrivals n ω t) :
    ∃ τ ∈ Ioc s t, sys.arrivals n ω s < sys.arrivals n ω τ ∧
      (∀ r ∈ Ico 0 τ, sys.arrivals n ω r < sys.arrivals n ω τ) ∧
      (∀ r ∈ Ico s τ, sys.arrivals n ω r = sys.arrivals n ω s) := by
  set k := sys.arrivals n ω s + 1 with hk
  set S := {r : ℝ | 0 ≤ r ∧ k ≤ sys.arrivals n ω r} with hS
  have htS : t ∈ S := ⟨hs.trans hst, hlt⟩
  have hbdd : BddBelow S := ⟨0, fun r hr => hr.1⟩
  set τ := sInf S with hτ
  have hτt : τ ≤ t := csInf_le hbdd htS
  have hgt : ∀ r ∈ S, s < r := by
    intro r hr
    by_contra h
    push Not at h
    have := N_mono sys.toPrimitives n ω hr.1 h (hst.trans ht)
    have := hr.2
    omega
  have hτs : s ≤ τ := le_csInf ⟨t, htS⟩ (fun r hr => (hgt r hr).le)
  have hτ0 : 0 ≤ τ := hs.trans hτs
  -- the infimum is attained
  have hNτ : k ≤ sys.arrivals n ω τ := by
    rcases lt_or_eq_of_le (hτt.trans ht) with hτT | hτT
    · obtain ⟨δ, hδ, hδr⟩ := N_right sys.toPrimitives n ω hτ0 hτT
      have hδ' : τ < τ + min δ (D.T - τ) := by
        have := lt_min hδ (sub_pos.mpr hτT); linarith
      obtain ⟨r, hrS, hr⟩ := exists_lt_of_csInf_lt ⟨t, htS⟩ hδ'
      have hrτ : τ ≤ r := csInf_le hbdd hrS
      have hr1 : r < τ + δ := lt_of_lt_of_le hr (by linarith [min_le_left δ (D.T - τ)])
      have hrt : r ≤ D.T := by linarith [min_le_right δ (D.T - τ)]
      rw [← hδr r ⟨hrτ, hr1⟩ hrt]
      exact hrS.2
    · have : τ = t := le_antisymm hτt (hτT ▸ ht)
      rw [this]; exact hlt
  have hτgt : s < τ := by
    rcases lt_or_eq_of_le hτs with h | h
    · exact h
    · rw [← h] at hNτ; omega
  have hbelow : ∀ r ∈ Ico 0 τ, sys.arrivals n ω r < k := by
    intro r hr
    by_contra h
    push Not at h
    have := csInf_le hbdd ⟨hr.1, h⟩
    linarith [hr.2]
  refine ⟨τ, ⟨hτgt, hτt⟩, by omega, fun r hr => (hbelow r hr).trans_le hNτ, fun r hr => ?_⟩
  have a1 := N_mono sys.toPrimitives n ω hs hr.1 (hr.2.le.trans (hτt.trans ht))
  have a2 := hbelow r ⟨hs.trans hr.1, hr.2⟩
  omega

/-- Remark 2, one arrival: if fewer than `n` pools have at least `hₙ` tasks right before an
arrival, the same holds right after it (when `αₙ < 1 − 1/n`). -/
lemma r2_step (hn : 1 ≤ n) (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω))
    (hsimp : sys.SimpleEvents n ω) (hα : α n < 1 - 1 / (n : ℝ))
    (hinit : ∀ i, ∃ k : ℕ, (n : ℝ) * sys.qInit n ω i = k) {t : ℝ} (ht : t ∈ Ioc 0 D.T)
    (harr : ∀ s ∈ Ico 0 t, sys.arrivals n ω s < sys.arrivals n ω t)
    (hP : Primitives.qLeft (sys.q n ω) t (Function.leftLim (sys.ℓ n ω) t + D.Δ) < 1) :
    sys.q n ω t (sys.ℓ n ω t + D.Δ) < 1 := by
  obtain ⟨-, -, -, hq, hℓ⟩ := arrival_jump hn hsol hsimp ht harr
  set Q' := Primitives.qLeft (sys.q n ω) t with hQ'
  set l' := Function.leftLim (sys.ℓ n ω) t with hl'
  set u := sys.U (sys.arrivals n ω t) ω with hu
  have hQ := qLeft_mem hsol ht
  have hΔ := D.one_le_Δ
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hα1 : α n < 1 := by
    have : 0 < 1 / (n : ℝ) := by positivity
    linarith
  have hanti := antitone_nat_of_succ_le hQ.2.2
  by_cases hinc : Q' l' = 1 ∧ (n : ℝ) * Q' (l' + D.Δ) ≥ (n : ℝ) - 1
  · have hndec : ¬ Q' l' ≤ α n := by rw [hinc.1]; linarith
    rw [if_pos hinc, if_neg hndec] at hℓ
    have hℓt : sys.ℓ n ω t = l' + D.Δ := by
      have : (sys.ℓ n ω t : ℝ) = ((l' + D.Δ : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    rw [hℓt, hq _ (by omega)]
    have hr : route D.Δ u Q' l' (l' + D.Δ + D.Δ) = 0 := by
      unfold route
      rw [if_neg (by omega), if_neg (by omega), if_neg (fun h => by linarith [h.1])]
    rw [hr, mul_zero, add_zero]
    exact lt_of_le_of_lt (hanti (by omega)) hP
  · rw [if_neg hinc] at hℓ
    by_cases hdec : Q' l' ≤ α n
    · rw [if_pos hdec] at hℓ
      have hℓt : sys.ℓ n ω t + D.Δ = l' := by
        have : ((sys.ℓ n ω t + D.Δ : ℕ) : ℝ) = (l' : ℝ) := by push_cast; linarith
        exact_mod_cast this
      rw [hℓt, hq _ (by omega)]
      have h1 := route_le_one D.Δ u Q' l' l'
      have h2 : (1 / (n : ℝ)) * route D.Δ u Q' l' l' ≤ 1 / (n : ℝ) := by
        calc (1 / (n : ℝ)) * route D.Δ u Q' l' l' ≤ (1 / (n : ℝ)) * 1 :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 1 / (n : ℝ) := mul_one _
      linarith
    · rw [if_neg hdec] at hℓ
      have hℓt : sys.ℓ n ω t = l' := by
        have : (sys.ℓ n ω t : ℝ) = (l' : ℝ) := by linarith
        exact_mod_cast this
      rw [hℓt, hq _ (by omega)]
      rcases route_01 D.Δ u Q' l' (l' + D.Δ) with hr | hr
      · rw [hr, mul_zero, add_zero]; exact hP
      · -- the task went to a pool with `hₙ − 1` tasks: then `ℓ(t⁻)` was full
        have hfull : Q' l' = 1 := by
          unfold route at hr
          rw [if_neg (by omega), if_pos (by omega)] at hr
          by_contra hne
          rw [if_neg (fun h => hne h.1)] at hr
          norm_num at hr
        have hlow : (n : ℝ) * Q' (l' + D.Δ) < (n : ℝ) - 1 := by
          by_contra h; push Not at h; exact hinc ⟨hfull, h⟩
        obtain ⟨z, hz⟩ := qLeft_integral hn hsol hinit ht (l' + D.Δ)
        rw [← hQ'] at hz
        rw [hz] at hlow
        have hz2 : (z : ℝ) ≤ (n : ℝ) - 2 := by
          have : z < (n : ℤ) - 1 := by exact_mod_cast hlow
          have : z ≤ (n : ℤ) - 2 := by omega
          exact_mod_cast this
        rw [hr, mul_one]
        have : Q' (l' + D.Δ) = z / n := by rw [← hz]; field_simp
        rw [this, ← add_div, div_lt_one hnpos]
        linarith

/-- Remark 2: once fewer than `n` pools have at least `hₙ` tasks, this persists (when
`αₙ < 1 − 1/n`). -/
lemma r2 (hn : 1 ≤ n) (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω))
    (hsimp : sys.SimpleEvents n ω) (hα : α n < 1 - 1 / (n : ℝ))
    (hinit : ∀ i, ∃ k : ℕ, (n : ℝ) * sys.qInit n ω i = k) :
    ∀ (d : ℕ) {s t : ℝ}, 0 ≤ s → s ≤ t → t ≤ D.T →
      sys.arrivals n ω t - sys.arrivals n ω s ≤ d →
      sys.q n ω s (sys.ℓ n ω s + D.Δ) < 1 → sys.q n ω t (sys.ℓ n ω t + D.Δ) < 1 := by
  intro d
  induction d with
  | zero =>
    intro s t hs hst ht hd hP
    have hmono := N_mono sys.toPrimitives n ω hs hst ht
    have heq : sys.arrivals n ω s = sys.arrivals n ω t := by omega
    obtain ⟨hℓ, hq⟩ := no_arrival hsol hs hst ht heq
    rw [hℓ]; exact lt_of_le_of_lt (hq _) hP
  | succ d ih =>
    intro s t hs hst ht hd hP
    by_cases heq : sys.arrivals n ω s = sys.arrivals n ω t
    · obtain ⟨hℓ, hq⟩ := no_arrival hsol hs hst ht heq
      rw [hℓ]; exact lt_of_le_of_lt (hq _) hP
    · have hmono := N_mono sys.toPrimitives n ω hs hst ht
      have hlt : sys.arrivals n ω s < sys.arrivals n ω t := lt_of_le_of_ne hmono heq
      obtain ⟨τ, hτ, hNτ, harr, hconst⟩ := next_arrival hs hst ht hlt
      have hτT : τ ∈ Ioc 0 D.T := ⟨hs.trans_lt hτ.1, hτ.2.trans ht⟩
      -- the property right before `τ`
      obtain ⟨s0, hs0, h0⟩ := left_const hsol hτT (Function.leftLim (sys.ℓ n ω) τ + D.Δ)
      set s' := max s0 s with hs'
      have hs'1 : s' ∈ Ico s0 τ := ⟨le_max_left _ _, max_lt hs0.2 hτ.1⟩
      have hs'2 : s' ∈ Ico s τ := ⟨le_max_right _ _, max_lt hs0.2 hτ.1⟩
      obtain ⟨-, -, hqs', hℓs', -⟩ := h0 s' hs'1
      obtain ⟨hℓ2, hq2⟩ := no_arrival hsol hs hs'2.1 (hs'2.2.le.trans hτT.2)
        (hconst s' hs'2).symm
      have hPm : Primitives.qLeft (sys.q n ω) τ (Function.leftLim (sys.ℓ n ω) τ + D.Δ) < 1 := by
        rw [← hqs', ← hℓs', hℓ2]
        exact lt_of_le_of_lt (hq2 _) hP
      have hPτ := r2_step hn hsol hsimp hα hinit hτT harr hPm
      have hmono2 := N_mono sys.toPrimitives n ω (hs.trans hτ.1.le) hτ.2 ht
      exact ih (hs.trans hτ.1.le) hτ.2 ht (by omega) hPτ

end r2

section dvd

variable {sys : System D Ω P α} {n : ℕ} {ω : Ω}

lemma ell_dvd (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω))
    (hdvd : D.Δ ∣ sys.ℓInit n ω) {t : ℝ} (ht : t ∈ Icc 0 D.T) : D.Δ ∣ sys.ℓ n ω t := by
  have e := hsol.2.2.2.2 t ht
  obtain ⟨c, hc⟩ := hdvd
  have hz : ∃ z : ℤ, ∑ k ∈ Finset.Icc 1 (sys.arrivals n ω t), (D.Δ : ℝ) *
      ((if Primitives.qLeft (sys.q n ω) (sys.jumpTime n ω k)
            (Function.leftLim (sys.ℓ n ω) (sys.jumpTime n ω k)) = 1 ∧
          (n : ℝ) * Primitives.qLeft (sys.q n ω) (sys.jumpTime n ω k)
              (Function.leftLim (sys.ℓ n ω) (sys.jumpTime n ω k) + D.Δ) ≥ (n : ℝ) - 1
        then (1 : ℝ) else 0) -
        (if Primitives.qLeft (sys.q n ω) (sys.jumpTime n ω k)
            (Function.leftLim (sys.ℓ n ω) (sys.jumpTime n ω k)) ≤ α n
          then (1 : ℝ) else 0)) = (D.Δ : ℝ) * z := by
    refine Finset.sum_induction _ (fun x : ℝ => ∃ z : ℤ, x = (D.Δ : ℝ) * z) ?_ ⟨0, by simp⟩ ?_
    · rintro a b ⟨za, rfl⟩ ⟨zb, rfl⟩; exact ⟨za + zb, by push_cast; ring⟩
    · intro k _
      split_ifs
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · exact ⟨-1, by simp⟩
      · exact ⟨0, by simp⟩
  obtain ⟨z, hz⟩ := hz
  rw [hz, hc] at e
  push_cast at e
  have : ((sys.ℓ n ω t : ℤ) : ℝ) = ((D.Δ * c + D.Δ * z : ℤ) : ℝ) := by push_cast; linarith
  have h2 : (sys.ℓ n ω t : ℤ) = D.Δ * (c + z) := by rw [mul_add]; exact_mod_cast this
  have : (D.Δ : ℤ) ∣ (sys.ℓ n ω t : ℤ) := ⟨c + z, h2⟩
  exact Int.natCast_dvd_natCast.mp this

end dvd

end UnknownLoads.Refined.Ev


open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Interval

namespace UnknownLoads.Refined.P9

open UnknownLoads.Refined UnknownLoads.Refined.Ev

variable {D : LoadData} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α : ℕ → ℝ}
variable {sys : System D Ω P α} {n : ℕ} {ω : Ω}

lemma arr_zero : sys.arrivals n ω 0 = 0 := by
  simp [Primitives.arrivals, LoadData.cumRate, (sys.N 0).zero]

/-- The `k`-th arrival epoch `τ_{n,k}`: it lies in `(0, t]` when `k ≤ 𝒩(t)`, the arrival count
there equals `k`, and it is smaller before. -/
lemma jt_props (hn : 1 ≤ n) (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω))
    (hsimp : sys.SimpleEvents n ω) {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : t ∈ Icc 0 D.T)
    (hkt : k ≤ sys.arrivals n ω t) :
    sys.jumpTime n ω k ∈ Ioc 0 t ∧ sys.arrivals n ω (sys.jumpTime n ω k) = k ∧
      ∀ s ∈ Ico 0 (sys.jumpTime n ω k), sys.arrivals n ω s < k := by
  set S := {r : ℝ | 0 ≤ r ∧ k ≤ sys.arrivals n ω r} with hS
  have htS : t ∈ S := ⟨ht.1, hkt⟩
  have hbdd : BddBelow S := ⟨0, fun r hr => hr.1⟩
  have hτdef : sys.jumpTime n ω k = sInf S := by
    unfold Primitives.jumpTime; rw [if_neg (by omega)]
  set τ := sys.jumpTime n ω k with hτ
  have hτt : τ ≤ t := hτdef ▸ csInf_le hbdd htS
  have hτ0 : 0 ≤ τ := hτdef ▸ le_csInf ⟨t, htS⟩ (fun r hr => hr.1)
  have hNτ : k ≤ sys.arrivals n ω τ := by
    rcases lt_or_eq_of_le (hτt.trans ht.2) with hτT | hτT
    · obtain ⟨δ, hδ, hδr⟩ := N_right sys.toPrimitives n ω hτ0 hτT
      have hδ' : sInf S < τ + min δ (D.T - τ) := by
        have := lt_min hδ (sub_pos.mpr hτT); rw [← hτdef]; linarith
      obtain ⟨r, hrS, hr⟩ := exists_lt_of_csInf_lt ⟨t, htS⟩ hδ'
      have hrτ : τ ≤ r := hτdef ▸ csInf_le hbdd hrS
      have hr1 : r < τ + δ := lt_of_lt_of_le hr (by linarith [min_le_left δ (D.T - τ)])
      have hrt : r ≤ D.T := by linarith [min_le_right δ (D.T - τ)]
      rw [← hδr r ⟨hrτ, hr1⟩ hrt]
      exact hrS.2
    · have : τ = t := le_antisymm hτt (hτT ▸ ht.2)
      rw [this]; exact hkt
  have hbelow : ∀ r ∈ Ico 0 τ, sys.arrivals n ω r < k := by
    intro r hr
    by_contra h
    push Not at h
    have := hτdef ▸ csInf_le hbdd ⟨hr.1, h⟩
    linarith [hr.2]
  have hτpos : 0 < τ := by
    rcases lt_or_eq_of_le hτ0 with h | h
    · exact h
    · rw [← h, arr_zero] at hNτ; omega
  have harr : ∀ s ∈ Ico 0 τ, sys.arrivals n ω s < sys.arrivals n ω τ :=
    fun s hs => (hbelow s hs).trans_le hNτ
  obtain ⟨-, -, ⟨s0, hs0, h0⟩, -⟩ :=
    arrival_jump hn hsol hsimp ⟨hτpos, hτt.trans ht.2⟩ harr
  have e := h0 s0 ⟨le_rfl, hs0.2⟩
  have := hbelow s0 hs0
  exact ⟨⟨hτpos, hτt⟩, by omega, hbelow⟩

/-- `Δ ∣ a`, `Δ ∣ b`, `a < b` give `a + Δ ≤ b`. -/
lemma dvd_add_le {Δ a b : ℕ} (ha : Δ ∣ a) (hb : Δ ∣ b) (hab : a < b) : a + Δ ≤ b := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  have hxy : x < y := by
    by_contra h; push Not at h
    have := Nat.mul_le_mul_left Δ h; omega
  have := Nat.mul_le_mul_left Δ (show x + 1 ≤ y by omega)
  rw [mul_add, mul_one] at this; exact this

/-- If `ℓ ≤ j` (both multiples of `Δ`), `q(j) < 1` and `q(ℓ + Δ) < 1`, no arrival is routed to
a column `i > j`. -/
lemma route_zero_above (Δ : ℕ) (u : ℝ) (q : ℕ → ℝ) {ℓ j i : ℕ} (hℓj : ℓ ≤ j) (hdl : Δ ∣ ℓ)
    (hdj : Δ ∣ j) (hqj : q j < 1) (hh : q (ℓ + Δ) ≠ 1) (hi : j < i) : route Δ u q ℓ i = 0 := by
  unfold route
  rw [if_neg (by omega)]
  by_cases hb : i - 1 < ℓ + Δ
  · rw [if_pos hb]
    have hlj : ℓ = j := by
      by_contra hne
      have := dvd_add_le hdl hdj (lt_of_le_of_ne hℓj hne)
      omega
    subst hlj
    rw [if_neg (fun h => by linarith [h.1])]
  · rw [if_neg hb, if_neg (fun h => hh h.1)]

/-- At an arrival epoch where all pools have at least `hₙ` tasks right before the arrival, the
threshold increases by `Δ`. -/
lemma incr_of_mis (hn : 1 ≤ n) (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω))
    (hsimp : sys.SimpleEvents n ω) (hα1 : α n < 1) {t : ℝ} (ht : t ∈ Ioc 0 D.T)
    (harr : ∀ s ∈ Ico 0 t, sys.arrivals n ω s < sys.arrivals n ω t)
    (hmis : Primitives.qLeft (sys.q n ω) t (Function.leftLim (sys.ℓ n ω) t + D.Δ) = 1) :
    sys.ℓ n ω t = Function.leftLim (sys.ℓ n ω) t + D.Δ := by
  obtain ⟨-, -, -, -, hℓ⟩ := arrival_jump hn hsol hsimp ht harr
  have hQ := qLeft_mem hsol ht
  set Q' := Primitives.qLeft (sys.q n ω) t with hQ'
  set l' := Function.leftLim (sys.ℓ n ω) t with hl'
  have h1 : Q' l' = 1 := by
    have a := antitone_nat_of_succ_le hQ.2.2 (show l' ≤ l' + D.Δ by omega)
    have b := (hQ.2.1 l').2
    rw [hmis] at a; linarith
  have hinc : Q' l' = 1 ∧ (n : ℝ) * Q' (l' + D.Δ) ≥ (n : ℝ) - 1 := ⟨h1, by rw [hmis]; linarith⟩
  have hndec : ¬ Q' l' ≤ α n := by rw [h1]; linarith
  rw [if_pos hinc, if_neg hndec] at hℓ
  have : (sys.ℓ n ω t : ℝ) = ((l' + D.Δ : ℕ) : ℝ) := by push_cast; linarith
  exact_mod_cast this

/-- If the invariant of Remark 2 fails right before the `k`-th arrival, then it failed before
every earlier arrival, each of which raised the threshold: `ℓₙ(τ_{n,k}) ≥ kΔ`. -/
lemma mis_ell (hn : 1 ≤ n) (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω))
    (hsimp : sys.SimpleEvents n ω) (hα : α n < 1 - 1 / (n : ℝ))
    (hinit : ∀ i, ∃ k : ℕ, (n : ℝ) * sys.qInit n ω i = k) :
    ∀ k : ℕ, 1 ≤ k → k ≤ sys.arrivals n ω D.T →
      Primitives.qLeft (sys.q n ω) (sys.jumpTime n ω k)
        (Function.leftLim (sys.ℓ n ω) (sys.jumpTime n ω k) + D.Δ) = 1 →
      k * D.Δ ≤ sys.ℓ n ω (sys.jumpTime n ω k) := by
  have hTT : D.T ∈ Icc 0 D.T := ⟨D.T_pos.le, le_rfl⟩
  have hα1 : α n < 1 := by
    have : 0 < 1 / (n : ℝ) := by
      have : (0 : ℝ) < n := by exact_mod_cast hn
      positivity
    linarith
  have harr_of : ∀ k, 1 ≤ k → k ≤ sys.arrivals n ω D.T →
      ∀ s ∈ Ico 0 (sys.jumpTime n ω k),
        sys.arrivals n ω s < sys.arrivals n ω (sys.jumpTime n ω k) := by
    intro k hk hkT s hs
    obtain ⟨-, h2, h3⟩ := jt_props hn hsol hsimp hk hTT hkT
    rw [h2]; exact h3 s hs
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro hkT hmis
    obtain ⟨h1, -, -⟩ := jt_props hn hsol hsimp le_rfl hTT hkT
    rw [incr_of_mis hn hsol hsimp hα1 ⟨h1.1, h1.2⟩ (harr_of 1 le_rfl hkT) hmis]
    omega
  | succ k hk ih =>
    intro hkT hmis
    have hkT' : k ≤ sys.arrivals n ω D.T := by omega
    obtain ⟨a1, a2, a3⟩ := jt_props hn hsol hsimp hk hTT hkT'
    obtain ⟨b1, b2, b3⟩ := jt_props hn hsol hsimp (by omega : 1 ≤ k + 1) hTT hkT
    set τ' := sys.jumpTime n ω k with hτ'
    set τ := sys.jumpTime n ω (k + 1) with hτ
    have hlt : τ' < τ := by
      by_contra h; push Not at h
      rcases lt_or_eq_of_le h with h | h
      · have := a3 τ ⟨b1.1.le, h⟩; omega
      · rw [h] at b2; omega
    -- between `τ'` and `τ` there is no arrival
    have hflat : ∀ s ∈ Ico τ' τ, sys.arrivals n ω s = sys.arrivals n ω τ' := by
      intro s hs
      have c1 := N_mono sys.toPrimitives n ω a1.1.le hs.1 (hs.2.le.trans b1.2)
      have c2 := b3 s ⟨a1.1.le.trans hs.1, hs.2⟩
      omega
    have hτI : τ ∈ Ioc 0 D.T := ⟨b1.1, b1.2⟩
    obtain ⟨s0, hs0, hc⟩ := left_const hsol hτI (Function.leftLim (sys.ℓ n ω) τ + D.Δ)
    set s := max s0 τ' with hs
    have hsI : s ∈ Ico s0 τ := ⟨le_max_left _ _, max_lt hs0.2 hlt⟩
    have hsI' : s ∈ Ico τ' τ := ⟨le_max_right _ _, max_lt hs0.2 hlt⟩
    obtain ⟨-, -, hqs, hℓs, -⟩ := hc s hsI
    have hsT : s ∈ Icc 0 D.T := ⟨a1.1.le.trans hsI'.1, hsI'.2.le.trans b1.2⟩
    have hτ'T : τ' ∈ Icc 0 D.T := ⟨a1.1.le, a1.2⟩
    -- the invariant also failed before the `k`-th arrival
    have hmis' : Primitives.qLeft (sys.q n ω) τ'
        (Function.leftLim (sys.ℓ n ω) τ' + D.Δ) = 1 := by
      by_contra hne
      have hQ := qLeft_mem hsol (t := τ') ⟨a1.1, a1.2⟩
      have hlt1 := lt_of_le_of_ne ((hQ.2.1 _).2) hne
      have hstep := r2_step hn hsol hsimp hα hinit ⟨a1.1, a1.2⟩ (harr_of k hk hkT') hlt1
      have hr := r2 hn hsol hsimp hα hinit 0 a1.1.le hsI'.1 hsT.2
        (by rw [hflat s hsI']; omega) hstep
      rw [hℓs, hqs, hmis] at hr
      exact lt_irrefl _ hr
    have ih' := ih hkT' hmis'
    have hℓeq : Function.leftLim (sys.ℓ n ω) τ = sys.ℓ n ω τ' := by
      rw [← hℓs]; exact ell_congr hsol hsT hτ'T (hflat s hsI')
    rw [incr_of_mis hn hsol hsimp hα1 hτI (harr_of (k + 1) (by omega) hkT) hmis, hℓeq]
    rw [add_mul, one_mul]; omega

/-- On an interval where `ℓₙ ≤ j` and `qₙ(j) < 1` (with `j ∈ Δℕ`), the columns `i > j` receive at
most `j/n` arrivals (scaled), all of them before Remark 2's invariant sets in. -/
lemma arr_tail (hn : 1 ≤ n) (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω))
    (hsimp : sys.SimpleEvents n ω) (hα : α n < 1 - 1 / (n : ℝ))
    (hinit : ∀ i, ∃ k : ℕ, (n : ℝ) * sys.qInit n ω i = k) (hdvd : D.Δ ∣ sys.ℓInit n ω)
    {j : ℕ} (hdj : D.Δ ∣ j) {t0 t1 : ℝ} (ht0 : 0 ≤ t0) (_h01 : t0 ≤ t1) (ht1 : t1 ≤ D.T)
    (hb : ∀ t ∈ Icc t0 t1, sys.ℓ n ω t ≤ j ∧ sys.q n ω t j < 1) {t : ℝ} (ht : t ∈ Icc t0 t1)
    {i : ℕ} (hi : j < i) :
    0 ≤ sys.arr n ω t i - sys.arr n ω t0 i ∧
      sys.arr n ω t i - sys.arr n ω t0 i ≤ (j : ℝ) / n := by
  have hi0 : i ≠ 0 := by omega
  have htT : t ∈ Icc 0 D.T := ⟨ht0.trans ht.1, ht.2.trans ht1⟩
  set m := sys.arrivals n ω t0 with hm
  set M := sys.arrivals n ω t with hM
  have hmM : m ≤ M := N_mono sys.toPrimitives n ω ht0 ht.1 htT.2
  have hMT : M ≤ sys.arrivals n ω D.T := N_mono sys.toPrimitives n ω htT.1 htT.2 le_rfl
  set r : ℕ → ℝ := fun k => route D.Δ (sys.U k ω)
    (Primitives.qLeft (sys.q n ω) (sys.jumpTime n ω k))
    (Function.leftLim (sys.ℓ n ω) (sys.jumpTime n ω k)) i with hr
  have hsplit : sys.arr n ω t i - sys.arr n ω t0 i =
      (1 / (n : ℝ)) * ∑ k ∈ Finset.Ioc m M, r k := by
    unfold System.arr Primitives.arrivalProc
    simp only [hi0, if_false]
    have hI : ∀ a b : ℕ, Finset.Icc (a + 1) b = Finset.Ioc a b := fun a b => by
      ext x; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [← hm, ← hM, show (1 : ℕ) = 0 + 1 from rfl, hI, hI]
    rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le m) hmM]
    simp only [hr]
    ring
  have hsupp : ∀ k ∈ Finset.Ioc m M, r k ≠ 0 → k ≤ j := by
    intro k hk hrk
    rw [Finset.mem_Ioc] at hk
    have hk1 : 1 ≤ k := by omega
    obtain ⟨c1, c2, c3⟩ := jt_props hn hsol hsimp hk1 htT hk.2
    set τ := sys.jumpTime n ω k with hτ
    have hτ0 : t0 < τ := by
      by_contra h; push Not at h
      have := N_mono sys.toPrimitives n ω c1.1.le h (ht.1.trans htT.2) |>.trans_eq hm.symm
      omega
    have hτI : τ ∈ Ioc 0 D.T := ⟨c1.1, c1.2.trans htT.2⟩
    obtain ⟨s0, hs0, hc⟩ := left_const hsol hτI j
    set s := max s0 t0 with hs
    have hsI : s ∈ Ico s0 τ := ⟨le_max_left _ _, max_lt hs0.2 hτ0⟩
    obtain ⟨-, -, hqs, hℓs, -⟩ := hc s hsI
    have hst : s ∈ Icc t0 t1 := ⟨le_max_right _ _, (hsI.2.le.trans c1.2).trans ht.2⟩
    have hsT : s ∈ Icc 0 D.T := ⟨ht0.trans hst.1, hst.2.trans ht1⟩
    obtain ⟨hbl, hbq⟩ := hb s hst
    have hdl := ell_dvd hsol hdvd hsT
    rw [hℓs] at hbl hdl
    rw [hqs] at hbq
    by_cases hmis : Primitives.qLeft (sys.q n ω) τ (Function.leftLim (sys.ℓ n ω) τ + D.Δ) = 1
    · have h1 : k * D.Δ ≤ sys.ℓ n ω τ := mis_ell hn hsol hsimp hα hinit k hk1 (hk.2.trans hMT) hmis
      have h2 := (hb τ ⟨hτ0.le, c1.2.trans ht.2⟩).1
      have h3 : k ≤ k * D.Δ := Nat.le_mul_of_pos_right k D.one_le_Δ
      omega
    · exact absurd (route_zero_above D.Δ (sys.U k ω) _ hbl hdl hdj hbq hmis hi) hrk
  have hsum : ∑ k ∈ Finset.Ioc m M, r k ≤ j := by
    calc ∑ k ∈ Finset.Ioc m M, r k ≤ ∑ k ∈ Finset.Ioc m M, (if k ≤ j then (1 : ℝ) else 0) := by
          apply Finset.sum_le_sum
          intro k hk
          by_cases hkj : k ≤ j
          · rw [if_pos hkj]; exact route_le_one _ _ _ _ _
          · rw [if_neg hkj]
            by_contra h; push Not at h
            exact hkj (hsupp k hk (ne_of_gt (lt_of_le_of_ne (route_nonneg _ _ _ _ _)
              (Ne.symm (by intro h'; rw [h'] at h; exact lt_irrefl _ h)))))
      _ = ((Finset.Ioc m M).filter (fun k => k ≤ j)).card := by
          rw [Finset.sum_boole]
      _ ≤ (Finset.Icc 1 j).card := by
          exact_mod_cast Finset.card_le_card (fun k hk => by
            rw [Finset.mem_filter, Finset.mem_Ioc] at hk
            rw [Finset.mem_Icc]; omega)
      _ = j := by simp
  have hnn : 0 ≤ ∑ k ∈ Finset.Ioc m M, r k :=
    Finset.sum_nonneg (fun k _ => route_nonneg _ _ _ _ _)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [hsplit]
  refine ⟨by positivity, ?_⟩
  calc (1 / (n : ℝ)) * ∑ k ∈ Finset.Ioc m M, r k ≤ (1 / (n : ℝ)) * j :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (j : ℝ) / n := by ring

/-- The departure clock `∫₀ᵗ µ i [q(s, i) − q(s, i+1)] ds` lies in `[0, µ i T]`. -/
lemma clock_mem (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω)) (i : ℕ) {t : ℝ}
    (ht : t ∈ Icc 0 D.T) :
    (∫ s in (0 : ℝ)..t, D.mu * i * (sys.q n ω s i - sys.q n ω s (i + 1))) ∈
      Icc 0 (D.mu * i * D.T) := by
  have hmi : 0 ≤ D.mu * (i : ℝ) := mul_nonneg D.mu_pos.le i.cast_nonneg
  have hb : ∀ s ∈ Icc 0 D.T, 0 ≤ D.mu * i * (sys.q n ω s i - sys.q n ω s (i + 1)) ∧
      D.mu * i * (sys.q n ω s i - sys.q n ω s (i + 1)) ≤ D.mu * i := by
    intro s hs
    have hQ := hsol.2.2.1 s hs
    have h1 := hQ.2.2 i
    have h2 := (hQ.2.1 i).2
    have h3 := (hQ.2.1 (i + 1)).1
    constructor
    · exact mul_nonneg hmi (by linarith)
    · calc D.mu * i * (sys.q n ω s i - sys.q n ω s (i + 1)) ≤ D.mu * i * 1 :=
            mul_le_mul_of_nonneg_left (by linarith) hmi
        _ = D.mu * i := mul_one _
  constructor
  · exact intervalIntegral.integral_nonneg ht.1 (fun s hs => (hb s ⟨hs.1, hs.2.trans ht.2⟩).1)
  · have hint : IntervalIntegrable (fun s => D.mu * i * (sys.q n ω s i - sys.q n ω s (i + 1)))
        volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
      have h1 := (q_int hsol i).mono_set (Icc_subset_Icc le_rfl ht.2)
      have h2 := (q_int hsol (i + 1)).mono_set (Icc_subset_Icc le_rfl ht.2)
      exact (h1.sub h2).const_mul _
    have := intervalIntegral.integral_mono_on ht.1 hint intervalIntegrable_const
      (fun s hs => (hb s ⟨hs.1, hs.2.trans ht.2⟩).2)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at this
    calc _ ≤ t * (D.mu * i) := this
      _ ≤ D.T * (D.mu * i) := mul_le_mul_of_nonneg_right ht.2 hmi
      _ = D.mu * i * D.T := by ring

/-- Abel summation: `∑_{i<N} (a+i)(zᵢ − zᵢ₊₁) = ∑_{i<N} zᵢ + (a−1) z₀ − (a+N−1) z_N`. -/
lemma abel_id (z : ℕ → ℝ) (a : ℝ) (N : ℕ) :
    ∑ i ∈ Finset.range N, (a + i) * (z i - z (i + 1)) =
      ∑ i ∈ Finset.range N, z i + (a - 1) * z 0 - (a + N - 1) * z N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    push_cast; ring

/-- (12c)-type control of the departures: `|𝒟ₙ(t, i) − ∫₀ᵗ µ i [qₙ(s,i) − qₙ(s,i+1)] ds| ≤ ε`. -/
lemma dep_close (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω)) {i : ℕ} (hi : 1 ≤ i)
    {ε : ℝ} (h : ∀ x ∈ Icc 0 (D.mu * i * D.T),
      (n : ℝ) ^ (0 : ℝ) * |(1 / (n : ℝ)) * ((sys.N i).count ((n : ℝ) * x) ω : ℝ) - x| ≤ ε)
    {t : ℝ} (ht : t ∈ Icc 0 D.T) :
    |sys.dep n ω t i - ∫ s in (0 : ℝ)..t, D.mu * i * (sys.q n ω s i - sys.q n ω s (i + 1))| ≤ ε := by
  have := h _ (clock_mem hsol i ht)
  rw [Real.rpow_zero, one_mul] at this
  unfold System.dep Primitives.departureProc
  rw [if_neg (by omega)]
  exact this

end UnknownLoads.Refined.P9

namespace UnknownLoads.Refined.P9

open UnknownLoads.Refined UnknownLoads.Refined.Ev

variable {D : LoadData} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α : ℕ → ℝ}

/-- The limit equation `y(t,i) = y(t₀,i) − ∫_{t₀}^t µ i [y(s,i) − y(s,i+1)] ds` for `i > j`. -/
lemma inteq (sys : System D Ω P α) (BT : ℕ) (ω : Ω) (hω : sys.IsNicePath BT ω)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (hφ₀ : 1 ≤ φ 0)
    (hα : ∀ k, α (φ k) < 1 - 1 / (φ k : ℝ)) (y : ℝ → ℕ → ℝ)
    (ha : ∀ i, TendstoUniformlyOn (fun k t => sys.q (φ k) ω t i) (fun t => y t i) atTop
      (Icc 0 D.T))
    (hcont : ∀ i, ContinuousOn (fun t => y t i) (Icc 0 D.T))
    (j : ℕ) (hdj : D.Δ ∣ j) (t₀ t₁ : ℝ)
    (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ < t₁) (ht₁ : t₁ ≤ D.T)
    (hb : ∀ t ∈ Icc t₀ t₁, ∀ k, sys.ℓ (φ k) ω t ≤ j ∧ sys.q (φ k) ω t j < 1)
    (i : ℕ) (hi : j < i) (t : ℝ) (ht : t ∈ Icc t₀ t₁) :
    y t i = y t₀ i - ∫ s in t₀..t, D.mu * i * (y s i - y s (i + 1)) := by
  obtain ⟨hinitω, hss, -, -, -, -, -, -, h12c⟩ := hω
  have hφ1 : ∀ k, 1 ≤ φ k := fun k => hφ₀.trans (hφ.monotone (Nat.zero_le k))
  have hi1 : 1 ≤ i := by omega
  have htT : t ∈ Icc 0 D.T := ⟨ht₀.trans ht.1, ht.2.trans ht₁⟩
  have ht0T : t₀ ∈ Icc 0 D.T := ⟨ht₀, ht₀₁.le.trans ht₁⟩
  have hsub : uIcc t₀ t ⊆ Icc 0 D.T := by
    rw [uIcc_of_le ht.1]; exact Icc_subset_Icc ht₀ htT.2
  set g : ℝ → ℝ := fun s => D.mu * i * (y s i - y s (i + 1)) with hg
  have hgc : ContinuousOn g (Icc 0 D.T) :=
    continuousOn_const.mul ((hcont i).sub (hcont (i + 1)))
  have hgint : IntervalIntegrable g volume t₀ t := (hgc.mono hsub).intervalIntegrable
  set X := y t i - y t₀ i + ∫ s in t₀..t, g s with hX
  suffices hXle : ∀ ε > 0, |X| ≤ 6 * ε by
    have : X = 0 := by
      by_contra hne
      have hpos : 0 < |X| := abs_pos.mpr hne
      have := hXle (|X| / 12) (by positivity)
      linarith
    simp only [hX] at this
    linarith
  intro ε hε
  have hmi : 0 ≤ D.mu * (i : ℝ) := mul_nonneg D.mu_pos.le i.cast_nonneg
  set η := ε / (2 * (D.mu * i) * D.T + 1) with hη
  have hden : 0 < 2 * (D.mu * i) * D.T + 1 := by
    have := D.T_pos; positivity
  have hηpos : 0 < η := div_pos hε hden
  have hηε : η ≤ ε := div_le_self hε.le (by have := D.T_pos; nlinarith)
  have hηT : 2 * (D.mu * i) * η * D.T ≤ ε := by
    have e : η * (2 * (D.mu * i) * D.T + 1) = ε := div_mul_cancel₀ ε hden.ne'
    nlinarith
  have F1 := Metric.tendstoUniformlyOn_iff.mp (ha i) η hηpos
  have F2 := Metric.tendstoUniformlyOn_iff.mp (ha (i + 1)) η hηpos
  have F3 := hφ.tendsto_atTop.eventually (h12c 0 ⟨le_rfl, by norm_num⟩ i hi1 ε hε)
  have F4 : ∀ᶠ k in atTop, (j : ℝ) / (φ k : ℝ) < ε := by
    have h : Tendsto (fun n : ℕ => (j : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (j : ℝ)
    exact hφ.tendsto_atTop.eventually ((tendsto_order.1 h).2 ε hε)
  obtain ⟨k, f1, f2, f3, f4⟩ := (F1.and (F2.and (F3.and F4))).exists
  set n := φ k with hn
  obtain ⟨hsol, hsimp⟩ := hss n (hφ1 k)
  obtain ⟨-, hinit, hdvd, -, -⟩ := hinitω n (hφ1 k)
  -- arrivals
  obtain ⟨hA1, hA2⟩ := arr_tail (hφ1 k) hsol hsimp (hα k) hinit hdvd hdj ht₀ ht₀₁.le ht₁
    (fun s hs => hb s hs k) ht hi
  -- departures
  have hD1 := dep_close hsol hi1 f3 htT
  have hD0 := dep_close hsol hi1 f3 ht0T
  set gn : ℝ → ℝ := fun s => D.mu * i * (sys.q n ω s i - sys.q n ω s (i + 1)) with hgn
  have hgnint : ∀ a b, 0 ≤ a → a ≤ b → b ≤ D.T → IntervalIntegrable gn volume a b := by
    intro a b ha' hab hb'
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    have h1 := (q_int hsol i).mono_set (Icc_subset_Icc ha' hb')
    have h2 := (q_int hsol (i + 1)).mono_set (Icc_subset_Icc ha' hb')
    exact (h1.sub h2).const_mul _
  have hsplit : (∫ s in (0 : ℝ)..t, gn s) - ∫ s in (0 : ℝ)..t₀, gn s = ∫ s in t₀..t, gn s :=
    intervalIntegral.integral_interval_sub_left (hgnint 0 t le_rfl htT.1 htT.2)
      (hgnint 0 t₀ le_rfl ht₀ ht0T.2)
  -- integrals
  have hI : |(∫ s in t₀..t, gn s) - ∫ s in t₀..t, g s| ≤ ε := by
    rw [← intervalIntegral.integral_sub (hgnint t₀ t ht₀ ht.1 htT.2) hgint]
    have hbound : ∀ s ∈ Ι t₀ t, ‖gn s - g s‖ ≤ 2 * (D.mu * i) * η := by
      intro s hs
      rw [uIoc_of_le ht.1] at hs
      have hsT : s ∈ Icc 0 D.T := ⟨ht₀.trans hs.1.le, hs.2.trans htT.2⟩
      have e1 := f1 s hsT
      have e2 := f2 s hsT
      rw [Real.dist_eq] at e1 e2
      simp only [hgn, hg, Real.norm_eq_abs]
      rw [show D.mu * i * (sys.q n ω s i - sys.q n ω s (i + 1)) - D.mu * i * (y s i - y s (i + 1))
        = (D.mu * i) * ((sys.q n ω s i - y s i) - (sys.q n ω s (i + 1) - y s (i + 1))) by ring,
        abs_mul, abs_of_nonneg hmi]
      have : |(sys.q n ω s i - y s i) - (sys.q n ω s (i + 1) - y s (i + 1))| ≤ 2 * η := by
        rw [abs_sub_comm] at e1 e2
        have := abs_sub (sys.q n ω s i - y s i) (sys.q n ω s (i + 1) - y s (i + 1))
        linarith
      nlinarith
    have := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1)] at this
    have h3 : 2 * (D.mu * i) * η * (t - t₀) ≤ 2 * (D.mu * i) * η * D.T := by
      apply mul_le_mul_of_nonneg_left (by linarith [htT.2]) (by positivity)
    linarith
  -- the equations of the `n`-th system
  have eqt := hsol.2.2.2.1 t htT i
  have eq0 := hsol.2.2.2.1 t₀ ht0T i
  have e1 := f1 t htT
  have e0 := f1 t₀ ht0T
  rw [Real.dist_eq] at e1 e0
  unfold System.arr at hA1 hA2
  unfold System.dep at hD1 hD0
  simp only [hgn] at hsplit hI
  rw [abs_le] at hD1 hD0 hI
  rw [abs_lt] at e1 e0
  rw [abs_le]
  constructor <;> simp only [hX] <;> nlinarith

lemma tuo_sum (G : ℕ → ℕ → ℝ → ℝ) (g : ℕ → ℝ → ℝ) (S : Set ℝ)
    (h : ∀ i, TendstoUniformlyOn (fun k t => G i k t) (g i) atTop S) (s : Finset ℕ) :
    TendstoUniformlyOn (fun k t => ∑ i ∈ s, G i k t) (fun t => ∑ i ∈ s, g i t) atTop S := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Metric.tendstoUniformlyOn_iff.mpr (fun ε hε => Eventually.of_forall
      (fun _ _ _ => by simpa using hε))
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

theorem prop9a (D : LoadData) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α : ℕ → ℝ}
    (sys : System D Ω P α)
    (BT : ℕ) (ω : Ω) (hω : sys.IsNicePath BT ω)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (hφ₀ : 1 ≤ φ 0)
    (hα : ∀ k, α (φ k) < 1 - 1 / (φ k : ℝ))
    (y : ℝ → ℕ → ℝ)
    (ha : ∀ i, TendstoUniformlyOn (fun k t => sys.q (φ k) ω t i) (fun t => y t i) atTop
      (Icc 0 D.T))
    (j : ℕ) (hj : ∃ i : ℕ, 1 ≤ i ∧ j = i * D.Δ) (t₀ t₁ : ℝ)
    (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ < t₁) (ht₁ : t₁ ≤ D.T)
    (hb : ∀ t ∈ Icc t₀ t₁, ∀ k, sys.ℓ (φ k) ω t ≤ j ∧ sys.q (φ k) ω t j < 1)
    (hu : 0 < D.fluidU sys.q0 t₀) :
    (∀ i, j < i → ∀ t ∈ Ioo t₀ t₁,
      HasDerivAt (fun s => y s i) (-(D.mu * i) * (y t i - y t (i + 1))) t) ∧
    ∃ v : ℝ → ℝ,
      TendstoUniformlyOn (fun k t => sys.tailMass (φ k) ω t (j + 1)) v atTop (Icc 0 D.T) ∧
      ∀ t ∈ Icc t₀ t₁, v t < D.fluidU sys.q0 t₀ * Real.exp (-D.mu * (t - t₀)) := by
  have hω' := hω
  obtain ⟨-, hss, -, -, hQ, ⟨nT, hnT⟩, -, -, -⟩ := hω'
  have hφ1 : ∀ k, 1 ≤ φ k := fun k => hφ₀.trans (hφ.monotone (Nat.zero_le k))
  obtain ⟨i0, hi0, hj⟩ := hj
  have hdj : D.Δ ∣ j := hj ▸ Dvd.intro_left _ rfl
  have hj1 : 1 ≤ j := hj ▸ Nat.mul_le_mul hi0 D.one_le_Δ
  have hμ := D.mu_pos
  have ht0T : t₀ ∈ Icc 0 D.T := ⟨ht₀, ht₀₁.le.trans ht₁⟩
  have hcont : ∀ i, ContinuousOn (fun t => y t i) (Icc 0 D.T) := fun i => by
    obtain ⟨K, hK⟩ := hQ.2 φ hφ y ha i
    exact hK.continuousOn
  have hlim : ∀ i, ∀ t ∈ Icc 0 D.T, Tendsto (fun k => sys.q (φ k) ω t i) atTop (𝓝 (y t i)) :=
    fun i t ht => (ha i).tendsto_at ht
  have hocc : ∀ k, ∀ t ∈ Icc 0 D.T, sys.q (φ k) ω t ∈ OccupancySpace :=
    fun k t ht => (hss (φ k) (hφ1 k)).1.2.2.1 t ht
  have hy0 : ∀ t ∈ Icc 0 D.T, ∀ i, 0 ≤ y t i := fun t ht i =>
    ge_of_tendsto (hlim i t ht) (Eventually.of_forall fun k => ((hocc k t ht).2.1 i).1)
  have hyanti : ∀ t ∈ Icc 0 D.T, ∀ i, y t (i + 1) ≤ y t i := fun t ht i =>
    le_of_tendsto_of_tendsto (hlim (i + 1) t ht) (hlim i t ht)
      (Eventually.of_forall fun k => (hocc k t ht).2.2 i)
  have hev : ∀ᶠ k in atTop, nT ≤ φ k := hφ.tendsto_atTop.eventually (eventually_ge_atTop nT)
  have hqz : ∀ k, nT ≤ φ k → ∀ t ∈ Icc 0 D.T, ∀ i, BT + 1 ≤ i → sys.q (φ k) ω t i = 0 := by
    intro k hk t ht i hi
    have h0 := (hnT (φ k) hk t ht).1
    have h1 := antitone_nat_of_succ_le (hocc k t ht).2.2 hi
    have h2 := ((hocc k t ht).2.1 i).1
    linarith
  have hyz : ∀ t ∈ Icc 0 D.T, ∀ i, BT + 1 ≤ i → y t i = 0 := fun t ht i hi =>
    tendsto_nhds_unique (hlim i t ht) (tendsto_const_nhds.congr' (by
      filter_upwards [hev] with k hk; exact (hqz k hk t ht i hi).symm))
  -- part 1: the limit ODE above `j`
  have hint := inteq sys BT ω hω φ hφ (hφ1 0) hα y ha hcont j hdj t₀ t₁ ht₀ ht₀₁ ht₁ hb
  have hsub : Icc t₀ t₁ ⊆ Icc 0 D.T := Icc_subset_Icc ht₀ ht₁
  have hderiv : ∀ i, j < i → ∀ t ∈ Ioo t₀ t₁,
      HasDerivAt (fun s => y s i) (-(D.mu * i) * (y t i - y t (i + 1))) t := by
    intro i hi t ht
    set g : ℝ → ℝ := fun s => D.mu * i * (y s i - y s (i + 1)) with hg
    have hgc : ContinuousOn g (Icc 0 D.T) :=
      continuousOn_const.mul ((hcont i).sub (hcont (i + 1)))
    have hgint : IntervalIntegrable g volume t₀ t :=
      (hgc.mono (by rw [uIcc_of_le ht.1.le]
                    exact (Icc_subset_Icc le_rfl ht.2.le).trans hsub)).intervalIntegrable
    have hgca : ContinuousAt g t :=
      hgc.continuousAt (Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2]))
    have hsm : StronglyMeasurableAtFilter g (𝓝 t) volume :=
      (hgc.mono (Ioo_subset_Icc_self.trans hsub)).stronglyMeasurableAtFilter isOpen_Ioo t ht
    have hF := intervalIntegral.integral_hasDerivAt_right hgint hsm hgca
    have h2 := (hasDerivAt_const t (y t₀ i)).sub hF
    have heq : (fun s => y s i) =ᶠ[𝓝 t] (fun s => y t₀ i - ∫ r in t₀..s, g r) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact hint i hi s ⟨hs.1.le, hs.2.le⟩
    have h3 := h2.congr_of_eventuallyEq heq
    have e : -(D.mu * i) * (y t i - y t (i + 1)) = 0 - g t := by simp only [hg]; ring
    rw [e]; exact h3
  -- part 2: the tail mass
  set N := BT + 1 with hN
  set v : ℝ → ℝ := fun t => ∑ i ∈ Finset.range N, y t (i + (j + 1)) with hv
  refine ⟨hderiv, v, ?_, ?_⟩
  · have h1 := tuo_sum (fun i k t => sys.q (φ k) ω t (i + (j + 1))) (fun i t => y t (i + (j + 1)))
      (Icc 0 D.T) (fun i => ha (i + (j + 1))) (Finset.range N)
    refine h1.congr ?_
    filter_upwards [hev] with k hk t ht
    simp only [System.tailMass]
    refine (tsum_eq_sum (s := Finset.range N) (fun b hb => ?_)).symm
    rw [Finset.mem_range] at hb
    exact hqz k hk t ht _ (by omega)
  · -- `u(t₀) = ∑_{i ≤ BT+1} y(t₀, i)` by Proposition 8
    set U0 := ∑ i ∈ Finset.range N, y t₀ (i + 1) with hU0
    have hUeq : D.fluidU sys.q0 t₀ = U0 := by
      have hU := ((proposition_8 D sys BT ω hω).tendsto_at ht0T).comp hφ.tendsto_atTop
      have hS : Tendsto (fun k => ∑ i ∈ Finset.range N, sys.q (φ k) ω t₀ (i + 1)) atTop (𝓝 U0) :=
        tendsto_finsetSum _ (fun i _ => hlim (i + 1) t₀ ht0T)
      refine tendsto_nhds_unique (hU.congr' ?_) hS
      filter_upwards [hev] with k hk
      simp only [Function.comp_apply, System.totalMass]
      refine tsum_eq_sum (s := Finset.range N) (fun b hb => ?_)
      rw [Finset.mem_range] at hb
      exact hqz k hk t₀ ht0T _ (by omega)
    have hy1 : 0 < y t₀ 1 := by
      by_contra h; push Not at h
      have : U0 = 0 := by
        rw [hU0]
        apply Finset.sum_eq_zero
        intro i _
        have a := antitone_nat_of_succ_le (hyanti t₀ ht0T) (show 1 ≤ i + 1 by omega)
        linarith [hy0 t₀ ht0T (i + 1)]
      rw [hUeq, this] at hu; exact lt_irrefl _ hu
    have hvU : v t₀ + y t₀ 1 ≤ U0 := by
      have e1 : v t₀ ≤ ∑ i ∈ Finset.range N, y t₀ (i + 2) := by
        apply Finset.sum_le_sum
        intro i _
        exact antitone_nat_of_succ_le (hyanti t₀ ht0T) (by omega)
      have e2 : ∑ i ∈ Finset.range N, y t₀ (i + 2) = ∑ i ∈ Finset.range BT, y t₀ (i + 2) := by
        rw [hN, Finset.sum_range_succ, hyz t₀ ht0T (BT + 2) (by omega), add_zero]
      have e3 : U0 = ∑ i ∈ Finset.range BT, y t₀ (i + 2) + y t₀ 1 := by
        rw [hU0, hN, Finset.sum_range_succ']
      linarith
    -- `w(t) = v(t) e^{µ (t - t₀)}` is nonincreasing on `[t₀, t₁]`
    set w : ℝ → ℝ := fun t => v t * Real.exp (D.mu * (t - t₀)) with hw
    have hvc : ContinuousOn v (Icc 0 D.T) :=
      continuousOn_finsetSum _ (fun i _ => hcont (i + (j + 1)))
    have hwc : ContinuousOn w (Icc t₀ t₁) :=
      (hvc.mono hsub).mul (by fun_prop)
    set v' : ℝ → ℝ := fun t => ∑ i ∈ Finset.range N,
      (-(D.mu * ((i + (j + 1) : ℕ) : ℝ)) * (y t (i + (j + 1)) - y t (i + (j + 1) + 1))) with hv'
    have hvd : ∀ t ∈ Ioo t₀ t₁, HasDerivAt v (v' t) t := by
      intro t ht
      have := HasDerivAt.fun_sum (u := Finset.range N)
        (fun i _ => hderiv (i + (j + 1)) (by omega) t ht)
      exact this
    have hv'le : ∀ t ∈ Ioo t₀ t₁, v' t + D.mu * v t ≤ 0 := by
      intro t ht
      have htT : t ∈ Icc 0 D.T := hsub ⟨ht.1.le, ht.2.le⟩
      have hab := abel_id (fun m => y t (m + (j + 1))) ((j : ℝ) + 1) N
      have hzN : y t (N + (j + 1)) = 0 := hyz t htT _ (by omega)
      have hz0 := hy0 t htT (0 + (j + 1))
      rw [hzN] at hab
      have hS : v' t = -D.mu * ∑ i ∈ Finset.range N, ((j : ℝ) + 1 + i) *
          (y t (i + (j + 1)) - y t (i + 1 + (j + 1))) := by
        rw [hv', Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [show i + 1 + (j + 1) = i + (j + 1) + 1 by omega]
        push_cast; ring
      rw [hS, hab]
      have : 0 ≤ ((j : ℝ) + 1 - 1) * y t (0 + (j + 1)) := by
        apply mul_nonneg _ hz0; simp
      simp only [hv]
      nlinarith
    have hanti : AntitoneOn w (Icc t₀ t₁) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₀ t₁) hwc
        (f' := fun t => (v' t + D.mu * v t) * Real.exp (D.mu * (t - t₀)))
      · intro t ht
        rw [interior_Icc] at ht
        have h1 := hvd t ht
        have h2 : HasDerivAt (fun s => Real.exp (D.mu * (s - t₀)))
            (Real.exp (D.mu * (t - t₀)) * D.mu) t := by
          have := ((hasDerivAt_id t).sub_const t₀).const_mul D.mu
          simpa using this.exp
        have h3 := h1.mul h2
        refine (h3.congr_deriv ?_).hasDerivWithinAt
        ring
      · intro t ht
        rw [interior_Icc] at ht
        exact mul_nonpos_of_nonpos_of_nonneg (hv'le t ht) (Real.exp_pos _).le
    intro t ht
    have hwt := hanti ⟨le_rfl, ht₀₁.le⟩ ht ht.1
    simp only [hw, sub_self, mul_zero, Real.exp_zero, mul_one] at hwt
    have hvt : v t = v t * Real.exp (D.mu * (t - t₀)) * Real.exp (-D.mu * (t - t₀)) := by
      rw [mul_assoc, ← Real.exp_add]; ring_nf; simp
    have he := Real.exp_pos (-D.mu * (t - t₀))
    rw [hUeq]
    calc v t = v t * Real.exp (D.mu * (t - t₀)) * Real.exp (-D.mu * (t - t₀)) := hvt
      _ ≤ v t₀ * Real.exp (-D.mu * (t - t₀)) := mul_le_mul_of_nonneg_right hwt he.le
      _ < U0 * Real.exp (-D.mu * (t - t₀)) := by
          apply mul_lt_mul_of_pos_right _ he; linarith

end UnknownLoads.Refined.P9


open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Interval

namespace UnknownLoads.Refined.P5

open UnknownLoads.Refined UnknownLoads.Refined.Ev UnknownLoads.Refined.P9

lemma tele (y : ℕ → ℝ) (hy : Monotone y) (u : ℝ) (M : ℕ) :
    ∑ i ∈ Finset.Icc 1 M, (if u ∈ Ico (y (i - 1)) (y i) then (1 : ℝ) else 0) =
      (if u < y M then 1 else 0) - (if u < y 0 then 1 else 0) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    simp only [Nat.add_sub_cancel, mem_Ico]
    have h := hy (Nat.le_succ M)
    by_cases h1 : u < y M
    · have h2 : u < y (M + 1) := lt_of_lt_of_le h1 h
      simp [h1, h2, not_le.mpr h1]
    · by_cases h2 : u < y (M + 1)
      · simp [h1, h2, not_lt.mp h1]; ring
      · simp [h1, h2]

lemma occ_anti {q : ℕ → ℝ} (hq : q ∈ OccupancySpace) : Antitone q :=
  antitone_nat_of_succ_le hq.2.2

lemma occ_eq_one {q : ℕ → ℝ} (hq : q ∈ OccupancySpace) {a b : ℕ} (hab : a ≤ b) (hb : q b = 1) :
    q a = 1 :=
  le_antisymm (hq.2.1 a).2 (hb ▸ occ_anti hq hab)

lemma occ_eq_zero {q : ℕ → ℝ} (hq : q ∈ OccupancySpace) {a b : ℕ} (hab : a ≤ b) (ha : q a = 0) :
    q b = 0 :=
  le_antisymm (ha ▸ occ_anti hq hab) (hq.2.1 b).1

/-- At most one column receives an arriving task: `∑_{i ≤ M} r_{ij} ≤ 1` for every `M`. -/
lemma route_sum_le_aux (Δ : ℕ) (u : ℝ) (hu : u ∈ Ico (0 : ℝ) 1) (q : ℕ → ℝ)
    (hq : q ∈ OccupancySpace) (ℓ M : ℕ) (hℓM : ℓ + Δ ≤ M) :
    ∑ i ∈ Finset.Icc 1 M, route Δ u q ℓ i ≤ 1 := by
  have hq0 : q 0 = 1 := hq.1
  have hℓh : ℓ ≤ ℓ + Δ := Nat.le_add_right ℓ Δ
  suffices H : ∃ y : ℕ → ℝ, Monotone y ∧ y 0 = 0 ∧
      ∀ i ∈ Finset.Icc 1 M, route Δ u q ℓ i = if u ∈ Ico (y (i - 1)) (y i) then 1 else 0 by
    obtain ⟨y, hy, hy0, hr⟩ := H
    rw [Finset.sum_congr rfl hr, tele y hy u M, hy0]
    split_ifs <;> norm_num
  by_cases hA : q ℓ < 1
  · have hd : 0 < 1 - q ℓ := by linarith
    refine ⟨fun i => (1 - q (min i ℓ)) / (1 - q ℓ), ?_, ?_, ?_⟩
    · intro a b hab
      apply div_le_div_of_nonneg_right _ hd.le
      have := occ_anti hq (min_le_min_right ℓ hab)
      linarith
    · simp [hq0]
    · intro i hi
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hqh : ¬ q (ℓ + Δ) = 1 := fun e => by
        have := occ_eq_one hq hℓh e; linarith
      unfold route intJ
      by_cases c1 : i - 1 < ℓ
      · have e1 : min (i - 1) ℓ = i - 1 := min_eq_left c1.le
        have e2 : min i ℓ = i := min_eq_left (by omega)
        simp [c1, hA, e1, e2]
      · have e1 : min (i - 1) ℓ = ℓ := min_eq_right (by omega)
        have e2 : min i ℓ = ℓ := min_eq_right (by omega)
        simp [c1, hA.ne, hqh, e1, e2]
  · have hℓ1 : q ℓ = 1 := le_antisymm (hq.2.1 ℓ).2 (not_lt.mp hA)
    by_cases hB : q (ℓ + Δ) < 1
    · have hd : 0 < 1 - q (ℓ + Δ) := by linarith
      refine ⟨fun i => (1 - q (min i (ℓ + Δ))) / (1 - q (ℓ + Δ)), ?_, ?_, ?_⟩
      · intro a b hab
        apply div_le_div_of_nonneg_right _ hd.le
        have := occ_anti hq (min_le_min_right (ℓ + Δ) hab)
        linarith
      · simp [hq0]
      · intro i hi
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        unfold route intJ
        by_cases c1 : i - 1 < ℓ
        · have e1 : min (i - 1) (ℓ + Δ) = i - 1 := min_eq_left (by omega)
          have e2 : min i (ℓ + Δ) = i := min_eq_left (by omega)
          have q1 : q (i - 1) = 1 := occ_eq_one hq (by omega) hℓ1
          have q2 : q i = 1 := occ_eq_one hq (by omega) hℓ1
          simp [c1, hA, e1, e2, q1, q2]
        · by_cases c2 : i - 1 < ℓ + Δ
          · have e1 : min (i - 1) (ℓ + Δ) = i - 1 := min_eq_left (by omega)
            have e2 : min i (ℓ + Δ) = i := min_eq_left (by omega)
            simp [c1, c2, hℓ1, hB, e1, e2]
          · have e1 : min (i - 1) (ℓ + Δ) = (ℓ + Δ) := min_eq_right (by omega)
            have e2 : min i (ℓ + Δ) = (ℓ + Δ) := min_eq_right (by omega)
            simp [c1, c2, hB.ne, e1, e2]
    · have hh1 : q (ℓ + Δ) = 1 := le_antisymm (hq.2.1 (ℓ + Δ)).2 (not_lt.mp hB)
      refine ⟨fun i => 1 - q i, ?_, ?_, ?_⟩
      · intro a b hab
        have := occ_anti hq hab
        simp only; linarith
      · simp [hq0]
      · intro i hi
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        unfold route intJ intI
        by_cases c1 : i - 1 < ℓ
        · have q1 : q (i - 1) = 1 := occ_eq_one hq (by omega) hℓ1
          have q2 : q i = 1 := occ_eq_one hq (by omega) hℓ1
          simp [c1, hA, q1, q2]
        · by_cases c2 : i - 1 < ℓ + Δ
          · have q1 : q (i - 1) = 1 := occ_eq_one hq (by omega) hh1
            have q2 : q i = 1 := occ_eq_one hq (by omega) hh1
            simp [c1, c2, hℓ1, hB, q1, q2]
          · simp [c1, c2, hh1]

lemma route_sum_le (Δ : ℕ) (u : ℝ) (hu : u ∈ Ico (0 : ℝ) 1) (q : ℕ → ℝ)
    (hq : q ∈ OccupancySpace) (ℓ M : ℕ) :
    ∑ i ∈ Finset.Icc 1 M, route Δ u q ℓ i ≤ 1 := by
  refine le_trans ?_ (route_sum_le_aux Δ u hu q hq ℓ (max M (ℓ + Δ)) (le_max_right _ _))
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc le_rfl (le_max_left _ _)) (fun i _ _ => route_nonneg _ _ _ _ _)

variable {D : LoadData} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α : ℕ → ℝ}
variable {sys : System D Ω P α} {n : ℕ} {ω : Ω}

lemma qInit_sum (hQ : sys.qInit n ω ∈ OccupancySpace) (hB : sys.qInit n ω (sys.B + 1) = 0)
    (K : ℕ) : ∑ i ∈ Finset.Icc 1 K, sys.qInit n ω i ≤ sys.B := by
  calc ∑ i ∈ Finset.Icc 1 K, sys.qInit n ω i
      ≤ ∑ i ∈ Finset.Icc 1 K, (if i ≤ sys.B then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        split_ifs with h
        · exact (hQ.2.1 i).2
        · rw [occ_eq_zero hQ (by omega) hB]
    _ = ((Finset.Icc 1 K).filter (fun i => i ≤ sys.B)).card := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_one]
    _ ≤ (Finset.Icc 1 sys.B).card := by
        exact_mod_cast Finset.card_le_card (fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_Icc] at hi ⊢; omega)
    _ = sys.B := by simp

/-- The mass bound `∑_{i ≤ K} qₙ(t, i) ≤ B + 𝒩^λ_n(t)/n`. -/
lemma mass_bound (hn : 1 ≤ n) (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω))
    (hsimp : sys.SimpleEvents n ω)
    (hQ : sys.qInit n ω ∈ OccupancySpace) (hB : sys.qInit n ω (sys.B + 1) = 0)
    {t : ℝ} (ht : t ∈ Icc 0 D.T) (K : ℕ) :
    ∑ i ∈ Finset.Icc 1 K, sys.q n ω t i ≤ sys.B + (1 / (n : ℝ)) * sys.arrivals n ω t := by
  have hdep : ∀ i, 0 ≤ sys.dep n ω t i := fun i => by
    rw [dep_eq]; positivity
  have h1 : ∑ i ∈ Finset.Icc 1 K, sys.q n ω t i ≤
      ∑ i ∈ Finset.Icc 1 K, (sys.qInit n ω i + sys.arr n ω t i) := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    have := hsol.2.2.2.1 t ht i
    have h2 := hdep i
    simp only [System.arr, System.dep] at h2 ⊢
    linarith
  have h2 : ∑ i ∈ Finset.Icc 1 K, sys.arr n ω t i ≤ (1 / (n : ℝ)) * sys.arrivals n ω t := by
    have e : ∀ i ∈ Finset.Icc 1 K, sys.arr n ω t i = (1 / (n : ℝ)) *
        ∑ j ∈ Finset.Icc 1 (sys.arrivals n ω t), route D.Δ (sys.U j ω)
          (Primitives.qLeft (sys.q n ω) (sys.jumpTime n ω j))
          (Function.leftLim (sys.ℓ n ω) (sys.jumpTime n ω j)) i := by
      intro i hi
      have : i ≠ 0 := by have := (Finset.mem_Icc.1 hi).1; omega
      simp [System.arr, Primitives.arrivalProc, this]
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum, Finset.sum_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc _ ≤ ∑ j ∈ Finset.Icc 1 (sys.arrivals n ω t), (1 : ℝ) := by
          refine Finset.sum_le_sum (fun j hj => ?_)
          have hj1 := (Finset.mem_Icc.1 hj)
          obtain ⟨c1, -, -⟩ := jt_props hn hsol hsimp hj1.1 ht hj1.2
          exact route_sum_le _ _ (sys.U_mem j ω) _
            (qLeft_mem hsol ⟨c1.1, c1.2.trans ht.2⟩) _ _
      _ = sys.arrivals n ω t := by simp
  have h3 := qInit_sum hQ hB K
  rw [Finset.sum_add_distrib] at h1
  linarith

/-- The mass bound passes to left limits. -/
lemma mass_left (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω)) {τ : ℝ}
    (hτ : τ ∈ Ioc 0 D.T) (K : ℕ) (c : ℝ)
    (hm : ∀ s ∈ Icc 0 D.T, ∑ i ∈ Finset.Icc 1 K, sys.q n ω s i ≤ c) :
    ∑ i ∈ Finset.Icc 1 K, Primitives.qLeft (sys.q n ω) τ i ≤ c := by
  have ht : ∀ i, Tendsto (fun s => sys.q n ω s i) (𝓝[<] τ)
      (𝓝 (Primitives.qLeft (sys.q n ω) τ i)) := by
    intro i
    obtain ⟨L, hL⟩ := (hsol.1 i).2 τ hτ
    have : Primitives.qLeft (sys.q n ω) τ i = L := leftLim_eq_of_tendsto hL
    rw [this]; exact hL
  have hsum := tendsto_finsetSum (Finset.Icc 1 K) (fun i _ => ht i)
  refine le_of_tendsto hsum ?_
  filter_upwards [Ioo_mem_nhdsLT hτ.1] with s hs
  exact hm s ⟨hs.1.le, hs.2.le.trans hτ.2⟩

section inv

variable (hn2 : 2 ≤ n) (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω))
  (hsimp : sys.SimpleEvents n ω) (hα : α n < 1 - 1 / (n : ℝ))
  (hinit : ∀ i, ∃ k : ℕ, (n : ℝ) * sys.qInit n ω i = k)
  (hQ : sys.qInit n ω ∈ OccupancySpace) (hB : sys.qInit n ω (sys.B + 1) = 0)
  {R : ℝ} (hR : (1 / (n : ℝ)) * sys.arrivals n ω D.T ≤ R) {L G0 : ℕ}
  (hL : 2 * ((sys.B : ℝ) + R) ≤ L) (hG0 : L + D.Δ ≤ G0)

include hn2 hsol hsimp hα hinit hQ hB hR hL hG0 in
lemma inv_step {τ : ℝ} (hτ : τ ∈ Ioc 0 D.T)
    (harr : ∀ s ∈ Ico 0 τ, sys.arrivals n ω s < sys.arrivals n ω τ)
    (hℓl : Function.leftLim (sys.ℓ n ω) τ ≤ L)
    (hql : ∀ c, G0 + min (sys.arrivals n ω τ - 1) L < c →
      Primitives.qLeft (sys.q n ω) τ c = 0) :
    sys.ℓ n ω τ ≤ L ∧ ∀ c, G0 + min (sys.arrivals n ω τ) L < c → sys.q n ω τ c = 0 := by
  have hn : 1 ≤ n := by omega
  obtain ⟨hk1, hjt, -, hqτ, hℓτ⟩ := arrival_jump hn hsol hsimp hτ harr
  set k := sys.arrivals n ω τ with hk
  set ℓm := Function.leftLim (sys.ℓ n ω) τ with hℓm
  set qL := Primitives.qLeft (sys.q n ω) τ with hqLdef
  have hqL : qL ∈ OccupancySpace := qLeft_mem hsol hτ
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hα1 : α n < 1 := by
    have : 0 < 1 / (n : ℝ) := by positivity
    linarith
  have hkT : k ≤ sys.arrivals n ω D.T := N_mono sys.toPrimitives n ω hτ.1.le hτ.2 le_rfl
  have hmassL : ∀ K, ∑ i ∈ Finset.Icc 1 K, qL i ≤ sys.B + R := by
    intro K
    refine mass_left hsol hτ K _ (fun s hs => (mass_bound hn hsol hsimp hQ hB hs K).trans ?_)
    have : (sys.arrivals n ω s : ℝ) ≤ sys.arrivals n ω D.T := by
      exact_mod_cast N_mono sys.toPrimitives n ω hs.1 hs.2 le_rfl
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
    linarith
  have hℓ : sys.ℓ n ω τ ≤ L := by
    by_cases hinc : qL ℓm = 1 ∧ (n : ℝ) * qL (ℓm + D.Δ) ≥ (n : ℝ) - 1
    · have hdec : ¬ qL ℓm ≤ α n := by rw [hinc.1]; linarith
      rw [if_pos hinc, if_neg hdec] at hℓτ
      have hlow : ((ℓm + D.Δ : ℕ) : ℝ) * qL (ℓm + D.Δ) ≤ ∑ i ∈ Finset.Icc 1 (ℓm + D.Δ), qL i := by
        calc ((ℓm + D.Δ : ℕ) : ℝ) * qL (ℓm + D.Δ)
            = ∑ i ∈ Finset.Icc 1 (ℓm + D.Δ), qL (ℓm + D.Δ) := by
              rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
          _ ≤ _ := Finset.sum_le_sum (fun i hi => occ_anti hqL (Finset.mem_Icc.1 hi).2)
      have h1 := hmassL (ℓm + D.Δ)
      have hq' : 1 / 2 ≤ qL (ℓm + D.Δ) := by
        have h2 : (n : ℝ) - 1 ≤ (n : ℝ) * qL (ℓm + D.Δ) := hinc.2
        by_contra hc; push Not at hc
        nlinarith
      have hpos : (0 : ℝ) ≤ ((ℓm + D.Δ : ℕ) : ℝ) := Nat.cast_nonneg _
      have h3 : ((ℓm + D.Δ : ℕ) : ℝ) ≤ L := by nlinarith
      have h4 : (sys.ℓ n ω τ : ℝ) = ((ℓm + D.Δ : ℕ) : ℝ) := by rw [hℓτ]; push_cast; ring
      exact_mod_cast h4 ▸ h3
    · rw [if_neg hinc] at hℓτ
      have hΔ : (0 : ℝ) ≤ D.Δ := Nat.cast_nonneg _
      have : (sys.ℓ n ω τ : ℝ) ≤ ℓm := by
        split_ifs at hℓτ <;> nlinarith
      have : (sys.ℓ n ω τ : ℝ) ≤ L := this.trans (by exact_mod_cast hℓl)
      exact_mod_cast this
  refine ⟨hℓ, fun c hc => ?_⟩
  have hc0 : c ≠ 0 := by omega
  rw [hqτ c hc0]
  have hqLc : qL c = 0 := hql c (by omega)
  rw [hqLc, zero_add]
  suffices hr : route D.Δ (sys.U k ω) qL ℓm c = 0 by rw [hr]; ring
  unfold route
  have c1 : ¬ (c - 1 < ℓm) := by omega
  have c2 : ¬ (c - 1 < ℓm + D.Δ) := by omega
  rw [if_neg c1, if_neg c2]
  split_ifs with h3
  · exfalso
    have hmis := mis_ell hn hsol hsimp hα hinit k hk1 hkT (by rw [hjt]; exact h3.1)
    rw [hjt] at hmis
    have hkL : k ≤ L := by
      have := Nat.le_mul_of_pos_right k D.one_le_Δ
      omega
    have hq1 : qL (c - 1) = 0 := hql (c - 1) (by omega)
    have h4 := h3.2
    unfold intI at h4
    rw [hq1, hqLc] at h4
    simp at h4
  · rfl

include hn2 hsol hsimp hα hinit hQ hB hR hL hG0 in
lemma inv_all :
    ∀ (d : ℕ) {s t : ℝ}, 0 ≤ s → s ≤ t → t ≤ D.T →
      sys.arrivals n ω t - sys.arrivals n ω s ≤ d →
      (sys.ℓ n ω s ≤ L ∧ ∀ c, G0 + min (sys.arrivals n ω s) L < c → sys.q n ω s c = 0) →
      (sys.ℓ n ω t ≤ L ∧ ∀ c, G0 + min (sys.arrivals n ω t) L < c → sys.q n ω t c = 0) := by
  have noarr : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → t ≤ D.T →
      sys.arrivals n ω s = sys.arrivals n ω t →
      (sys.ℓ n ω s ≤ L ∧ ∀ c, G0 + min (sys.arrivals n ω s) L < c → sys.q n ω s c = 0) →
      (sys.ℓ n ω t ≤ L ∧ ∀ c, G0 + min (sys.arrivals n ω t) L < c → sys.q n ω t c = 0) := by
    intro s t hs hst ht heq hI
    obtain ⟨hℓ, hq⟩ := no_arrival hsol hs hst ht heq
    refine ⟨hℓ ▸ hI.1, fun c hc => ?_⟩
    rw [← heq] at hc
    have h1 := hq c
    rw [hI.2 c hc] at h1
    exact le_antisymm h1 ((hsol.2.2.1 t ⟨hs.trans hst, ht⟩).2.1 c).1
  intro d
  induction d with
  | zero =>
    intro s t hs hst ht hd hI
    have hmono := N_mono sys.toPrimitives n ω hs hst ht
    exact noarr hs hst ht (by omega) hI
  | succ d ih =>
    intro s t hs hst ht hd hI
    by_cases heq : sys.arrivals n ω s = sys.arrivals n ω t
    · exact noarr hs hst ht heq hI
    · have hmono := N_mono sys.toPrimitives n ω hs hst ht
      have hlt : sys.arrivals n ω s < sys.arrivals n ω t := lt_of_le_of_ne hmono heq
      obtain ⟨τ, hτ, hNτ, harr, hconst⟩ := next_arrival hs hst ht hlt
      have hτT : τ ∈ Ioc 0 D.T := ⟨hs.trans_lt hτ.1, hτ.2.trans ht⟩
      have hn : 1 ≤ n := by omega
      obtain ⟨-, -, ⟨s1, hs1, hs1c⟩, -, -⟩ := arrival_jump hn hsol hsimp hτT harr
      have hkτ : sys.arrivals n ω τ - 1 = sys.arrivals n ω s := by
        have h1 := hs1c (max s1 s) ⟨le_max_left _ _, max_lt hs1.2 hτ.1⟩
        have h2 := hconst (max s1 s) ⟨le_max_right _ _, max_lt hs1.2 hτ.1⟩
        omega
      have hleft : ∀ c, ∃ s' ∈ Ico s τ, sys.q n ω s' c = Primitives.qLeft (sys.q n ω) τ c ∧
          sys.ℓ n ω s' = Function.leftLim (sys.ℓ n ω) τ := by
        intro c
        obtain ⟨s0, hs0, h0⟩ := left_const hsol hτT c
        refine ⟨max s0 s, ⟨le_max_right _ _, max_lt hs0.2 hτ.1⟩, ?_⟩
        obtain ⟨-, -, a, b, -⟩ := h0 (max s0 s) ⟨le_max_left _ _, max_lt hs0.2 hτ.1⟩
        exact ⟨a, b⟩
      have hIs' : ∀ s' ∈ Ico s τ, sys.ℓ n ω s' ≤ L ∧
          ∀ c, G0 + min (sys.arrivals n ω s) L < c → sys.q n ω s' c = 0 := by
        intro s' hs'
        have := noarr hs hs'.1 (hs'.2.le.trans hτT.2) (hconst s' hs').symm hI
        rw [hconst s' hs'] at this
        exact this
      have hℓl : Function.leftLim (sys.ℓ n ω) τ ≤ L := by
        obtain ⟨s', hs', -, h2⟩ := hleft 0
        rw [← h2]; exact (hIs' s' hs').1
      have hql : ∀ c, G0 + min (sys.arrivals n ω τ - 1) L < c →
          Primitives.qLeft (sys.q n ω) τ c = 0 := by
        intro c hc
        obtain ⟨s', hs', h1, -⟩ := hleft c
        rw [← h1]; rw [hkτ] at hc; exact (hIs' s' hs').2 c hc
      have hIτ := inv_step hn2 hsol hsimp hα hinit hQ hB hR hL hG0 hτT harr hℓl hql
      have hmono2 := N_mono sys.toPrimitives n ω (hs.trans hτ.1.le) hτ.2 ht
      exact ih (hs.trans hτ.1.le) hτ.2 ht (by omega) hIτ

end inv

theorem lemma5_path (hn2 : 2 ≤ n) (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω))
    (hsimp : sys.SimpleEvents n ω) (hα : α n < 1 - 1 / (n : ℝ))
    (hinit : ∀ i, ∃ k : ℕ, (n : ℝ) * sys.qInit n ω i = k)
    (hQ : sys.qInit n ω ∈ OccupancySpace) (hB : sys.qInit n ω (sys.B + 1) = 0)
    (hℓ0 : sys.ℓInit n ω ≤ sys.B)
    {R : ℝ} (hR : (1 / (n : ℝ)) * sys.arrivals n ω D.T ≤ R) {L : ℕ}
    (hL : 2 * ((sys.B : ℝ) + R) ≤ L) (hLB : sys.B ≤ L) :
    ∀ t ∈ Icc 0 D.T, sys.q n ω t (max sys.B (L + D.Δ) + L + 1) = 0 ∧
      sys.ℓ n ω t ≤ max sys.B (L + D.Δ) + L := by
  intro t ht
  set G0 := max sys.B (L + D.Δ) with hG0
  have h0 : (0 : ℝ) ∈ Icc 0 D.T := ⟨le_rfl, D.T_pos.le⟩
  have ha0 : sys.arrivals n ω 0 = 0 := by
    simp [Primitives.arrivals, LoadData.cumRate, (sys.N 0).zero]
  have hI0 : sys.ℓ n ω 0 ≤ L ∧ ∀ c, G0 + min (sys.arrivals n ω 0) L < c → sys.q n ω 0 c = 0 := by
    constructor
    · have := hsol.2.2.2.2 0 h0
      rw [ha0] at this
      simp at this
      have : sys.ℓ n ω 0 = sys.ℓInit n ω := by exact_mod_cast this
      omega
    · intro c hc
      rw [ha0] at hc
      have e := hsol.2.2.2.1 0 h0 c
      have ha : sys.arrivalProc n ω (sys.q n ω) (sys.ℓ n ω) 0 c = 0 := by
        unfold Primitives.arrivalProc
        split_ifs
        · rfl
        · simp [Primitives.arrivals, LoadData.cumRate, (sys.N 0).zero]
      have hd : sys.departureProc n ω (sys.q n ω) 0 c = 0 := by
        unfold Primitives.departureProc
        split_ifs
        · rfl
        · simp [(sys.N c).zero]
      rw [e, ha, hd, occ_eq_zero hQ (by omega) hB]; ring
  obtain ⟨h1, h2⟩ := inv_all hn2 hsol hsimp hα hinit hQ hB hR hL (le_max_right _ _)
    (sys.arrivals n ω t) le_rfl ht.1 ht.2 (by omega) hI0
  exact ⟨h2 _ (by omega), by omega⟩

end UnknownLoads.Refined.P5


open UnknownLoads.Refined UnknownLoads.Refined.P5 in
theorem solution (D : LoadData) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α : ℕ → ℝ}
    (sys : System D Ω P α) (hα : ∀ᶠ n : ℕ in atTop, α n < 1 - 1 / (n : ℝ)) :
    ∃ BT : ℕ, 0 < BT ∧ ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc 0 D.T,
      sys.q n ω t (BT + 1) = 0 ∧ sys.ℓ n ω t ≤ BT := by
  set R : ℝ := D.cumRate D.T + 1 with hRdef
  set L : ℕ := max sys.B ⌈2 * ((sys.B : ℝ) + R)⌉₊ with hLdef
  have hΔ := D.one_le_Δ
  refine ⟨max sys.B (L + D.Δ) + L, by omega, ?_⟩
  have h0mem : (0 : ℝ) ∈ Ico (0 : ℝ) (1 / 2) := ⟨le_rfl, by norm_num⟩
  have hcrT : 0 ≤ D.cumRate D.T := Ev.cumRate_nonneg D D.T_pos.le le_rfl
  filter_upwards [sys.init_space, sys.init_integral, sys.init_bound, sys.solves,
    simple_events D sys, lemma_6 (sys.N 0) (D.cumRate D.T)]
    with ω hsp hint hbd hsol hsimp h6
  filter_upwards [hα, h6 0 h0mem 1 one_pos, eventually_ge_atTop 2] with n hαn hn6 hn2
  have hn1 : 1 ≤ n := by omega
  have hR : (1 / (n : ℝ)) * sys.arrivals n ω D.T ≤ R := by
    have := hn6 (D.cumRate D.T) ⟨hcrT, le_rfl⟩
    rw [Real.rpow_zero, one_mul, abs_le] at this
    have e : (1 / (n : ℝ)) * sys.arrivals n ω D.T =
        ((sys.N 0).count ((n : ℝ) * D.cumRate D.T) ω : ℝ) / n := by
      simp [Primitives.arrivals, div_eq_inv_mul]
    rw [e, hRdef]; linarith [this.2]
  have hL : 2 * ((sys.B : ℝ) + R) ≤ L := by
    rw [hLdef]
    exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  intro t ht
  exact lemma5_path hn2 (hsol n hn1) (hsimp n hn1) hαn (hint n hn1) (hsp n hn1) (hbd n hn1).1
    (hbd n hn1).2 hR hL (le_max_left _ _) t ht
