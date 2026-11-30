-- Prove2me | solution 1 for StochKolmogorov.Extinct.weighted_lyapunov_dynkin
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-11-03T17:40:15.36827+00:00
-- url     : https://prove2.me/submissions/3341f291-435f-4641-b724-13bf9b372ce7

import Mathlib
import Definitions.hex_a3.hex_69.Def_EthierKurtz_IsStandardBrownian
import Definitions.hex_b6.hex_94.Def_EthierKurtz_completedBrownianPast
import Definitions.hex_9c.hex_3d.Def_EthierKurtz_itoStepSum
import Definitions.hex_1f.hex_75.Def_EthierKurtz_itoStepValue
import Definitions.hex_98.hex_a1.Def_EthierKurtz_HasBrownianItoIntegral
import Definitions.hex_27.hex_06.Def_EthierKurtz_SDEDiffusion
import Definitions.hex_66.hex_44.Def_EthierKurtz_SolvesBrownianSDE
import Definitions.hex_8e.hex_e9.Def_StochKolmogorov_Persist_Model
import Definitions.hex_a2.hex_2b.Def_StochKolmogorov_Persist_Persistence
import Definitions.hex_45.hex_22.Def_StochKolmogorov_Extinct_Extinction
import Theorems.hex_4f.hex_37.Thm_StochKolmogorov_Extinct_lemma_3_1
import Theorems.hex_15.hex_58.Thm_EthierKurtz_brownian_ito_integral_and_formula

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators

set_option linter.all false
set_option Elab.async false


-- ===== ItoM1 =====
section FlatM_ItoM1

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators

set_option autoImplicit false

namespace ItoLib
open EthierKurtz

variable {Ω : Type*} {d : ℕ}

section BM
variable [MeasurableSpace Ω]

end BM

section AEC
variable {mΩ : MeasurableSpace Ω}

end AEC

section CP
variable [MeasurableSpace Ω]

end CP

section M2

variable [MeasurableSpace Ω]

end M2

section M3
variable [MeasurableSpace Ω]

theorem completedBrownianPast_mono (P : Measure Ω) (W : ℝ≥0 → Ω → SDEState d)
    (ξ : Ω → SDEState d) {s t : ℝ≥0} (hst : s ≤ t) :
    completedBrownianPast P W ξ s ≤ completedBrownianPast P W ξ t := by
  unfold completedBrownianPast
  refine sup_le_sup_right (sup_le_sup_right ?_ _) _
  refine iSup_le fun r => ?_
  have hr : r.val ≤ t := r.2.trans hst
  exact le_iSup (fun q : Set.Iic t => MeasurableSpace.comap (W q.val) inferInstance) ⟨r.val, hr⟩

end M3

section M4
variable [MeasurableSpace Ω]

end M4


section StopCoef

end StopCoef

section M5
variable [MeasurableSpace Ω]

end M5


section M5b



theorem itoStepValue_eq_sum_indicator (t : ℝ≥0) (n : ℕ) (c : ℕ → Ω → ℝ) (u : ℝ) (ω : Ω) :
    itoStepValue t n c u ω = ∑ k ∈ Finset.range (2 ^ n),
      (Set.Ioc ((k : ℝ) * t.val / (2 : ℝ) ^ n) (((k : ℝ) + 1) * t.val / (2 : ℝ) ^ n)).indicator
        (fun _ => c k ω) u := by
  unfold itoStepValue
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Set.indicator_apply, Set.mem_Ioc]

theorem intervalIntegrable_indicator_Ioc_const (T a b C : ℝ) (hT : 0 ≤ T) :
    IntervalIntegrable (fun u => (Set.Ioc a b).indicator (fun _ => C) u) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  exact (integrableOn_const (by simp)).indicator measurableSet_Ioc

theorem itoStepValue_intervalIntegrable (t : ℝ≥0) (n : ℕ) (c : ℕ → Ω → ℝ) (ω : Ω) :
    IntervalIntegrable (fun u => itoStepValue t n c u ω) volume 0 t.val := by
  have heq : (fun u => itoStepValue t n c u ω) = ∑ k ∈ Finset.range (2 ^ n), fun u =>
      (Set.Ioc ((k : ℝ) * t.val / (2 : ℝ) ^ n) (((k : ℝ) + 1) * t.val / (2 : ℝ) ^ n)).indicator
        (fun _ => c k ω) u := by
    funext u; rw [Finset.sum_apply, itoStepValue_eq_sum_indicator]
  rw [heq]
  exact IntervalIntegrable.sum _ (fun k _ => intervalIntegrable_indicator_Ioc_const _ _ _ _ t.2)

end M5b

section M5c
variable [MeasurableSpace Ω]

end M5c


section M6refine

end M6refine


section M6osc

/-- The dyadic time `j t / 2^N`. -/
noncomputable def dyTime (t : ℝ≥0) (N j : ℕ) : ℝ≥0 := (j : ℝ≥0) * t / (2 : ℝ≥0) ^ N

/-- Oscillation event: two dyadic times in `[0,t]` at distance at most `δ` at which `H` differs
by more than `η`. -/
def oscSet (H : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (δ η : ℝ) : Set Ω :=
  ⋃ p : (ℕ × ℕ) × (ℕ × ℕ), {ω | p.1.2 ≤ 2 ^ p.1.1 ∧ p.2.2 ≤ 2 ^ p.2.1 ∧
    |(dyTime t p.1.1 p.1.2 : ℝ) - dyTime t p.2.1 p.2.2| ≤ δ ∧
    η < |H (dyTime t p.1.1 p.1.2) ω - H (dyTime t p.2.1 p.2.2) ω|}

theorem dyTime_le (t : ℝ≥0) {N j : ℕ} (h : j ≤ 2 ^ N) : dyTime t N j ≤ t := by
  unfold dyTime
  rw [div_le_iff₀ (by positivity)]
  calc (j : ℝ≥0) * t ≤ (2 : ℝ≥0) ^ N * t :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h) zero_le
    _ = t * 2 ^ N := mul_comm _ _

theorem oscSet_mono (H : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) {δ δ' : ℝ} (hδ : δ ≤ δ') (η : ℝ) :
    oscSet H t δ η ⊆ oscSet H t δ' η := by
  intro ω hω
  obtain ⟨p, hp⟩ := Set.mem_iUnion.1 hω
  exact Set.mem_iUnion.2 ⟨p, hp.1, hp.2.1, hp.2.2.1.trans hδ, hp.2.2.2⟩

theorem iInter_oscSet_eq_empty {H : ℝ≥0 → Ω → ℝ} (hHc : ∀ ω, Continuous fun s => H s ω)
    (t : ℝ≥0) {η : ℝ} (hη : 0 < η) :
    (⋂ n : ℕ, oscSet H t ((t : ℝ) / 2 ^ n) η) = ∅ := by
  ext ω
  simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
  intro hall
  have huc : UniformContinuousOn (fun s => H s ω) (Set.Icc 0 t) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (hHc ω).continuousOn
  obtain ⟨δ, hδ, hδuc⟩ := Metric.uniformContinuousOn_iff.1 huc η hη
  obtain ⟨n, hn⟩ := exists_nat_gt ((t : ℝ) / δ)
  have h2n : (n : ℝ) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
  have htn : (t : ℝ) / 2 ^ n < δ := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hδ] at hn
    have h3 := mul_lt_mul_of_pos_left h2n hδ
    linarith
  obtain ⟨p, hp1, hp2, hp3, hp4⟩ := Set.mem_iUnion.1 (hall n)
  have := hδuc (dyTime t p.1.1 p.1.2) ⟨zero_le, dyTime_le t hp1⟩
    (dyTime t p.2.1 p.2.2) ⟨zero_le, dyTime_le t hp2⟩
    (by rw [NNReal.dist_eq]; exact lt_of_le_of_lt hp3 htn)
  rw [Real.dist_eq] at this
  linarith

end M6osc


section M6cauchy
variable [MeasurableSpace Ω]

end M6cauchy


section M6limit
variable [MeasurableSpace Ω]

end M6limit


section M6trunc

/-- Every `u ∈ (0,t]` lies in a cell `(t_k, t_{k+1}]` of the dyadic grid, where the step process
takes the value `c k`. -/
theorem itoStepValue_eq_cell (t : ℝ≥0) (n : ℕ) (c : ℕ → Ω → ℝ) {u : ℝ}
    (hu : u ∈ Set.Ioc 0 t.val) (ω : Ω) :
    ∃ k : ℕ, k < 2 ^ n ∧ (k : ℝ) * t.val / 2 ^ n < u ∧ u ≤ ((k : ℝ) + 1) * t.val / 2 ^ n ∧
      itoStepValue t n c u ω = c k ω := by
  have ht : (0 : ℝ) < t.val := lt_of_lt_of_le hu.1 hu.2
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hx0 : 0 < u * 2 ^ n / t.val := by have := hu.1; positivity
  have hxle : u * 2 ^ n / t.val ≤ 2 ^ n := by
    rw [div_le_iff₀ ht]
    have := mul_le_mul_of_nonneg_right hu.2 h2.le
    linarith only [this]
  have hc1 : 0 < ⌈u * 2 ^ n / t.val⌉₊ := Nat.ceil_pos.2 hx0
  obtain ⟨k, hk⟩ : ∃ k, k + 1 = ⌈u * 2 ^ n / t.val⌉₊ := ⟨⌈u * 2 ^ n / t.val⌉₊ - 1, by omega⟩
  have hkR : (k : ℝ) + 1 = ⌈u * 2 ^ n / t.val⌉₊ := by exact_mod_cast hk
  have hlt : (k : ℝ) < u * 2 ^ n / t.val := by
    have := Nat.ceil_lt_add_one hx0.le; linarith only [this, hkR]
  have hge : u * 2 ^ n / t.val ≤ (k : ℝ) + 1 := by rw [hkR]; exact Nat.le_ceil _
  have hk2 : k < 2 ^ n := by
    have : ⌈u * 2 ^ n / t.val⌉₊ ≤ 2 ^ n := Nat.ceil_le.2 (by exact_mod_cast hxle)
    omega
  have hlo : (k : ℝ) * t.val / 2 ^ n < u := by
    rw [div_lt_iff₀ h2]; rw [lt_div_iff₀ ht] at hlt; linarith only [hlt]
  have hhi : u ≤ ((k : ℝ) + 1) * t.val / 2 ^ n := by
    rw [le_div_iff₀ h2]; rw [div_le_iff₀ ht] at hge; linarith only [hge]
  refine ⟨k, hk2, hlo, hhi, ?_⟩
  unfold itoStepValue
  rw [Finset.sum_eq_single k]
  · rw [if_pos ⟨hlo, hhi⟩]
  · intro l _ hlk
    rw [if_neg]
    rintro ⟨h1, h1'⟩
    rcases lt_or_gt_of_ne hlk with hl | hl
    · have hl' : (l : ℝ) + 1 ≤ k := by exact_mod_cast hl
      have : ((l : ℝ) + 1) * t.val / 2 ^ n ≤ (k : ℝ) * t.val / 2 ^ n :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hl' ht.le) h2.le
      exact absurd hlo (not_lt.2 (h1'.trans this))
    · have hl' : (k : ℝ) + 1 ≤ l := by exact_mod_cast hl
      have : ((k : ℝ) + 1) * t.val / 2 ^ n ≤ (l : ℝ) * t.val / 2 ^ n :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hl' ht.le) h2.le
      exact absurd h1 (not_lt.2 (hhi.trans this))
  · intro hk'; exact absurd (Finset.mem_range.2 hk2) hk'

/-- Off the oscillation event of mesh `t/2^n`, `H` at the left grid point `t_k` is within `η` of
`H u` for every `u ∈ [t_k, t_{k+1}]` (dyadic approximation of `u` from the left + continuity). -/
theorem abs_H_sub_le_of_not_mem_oscSet {H : ℝ≥0 → Ω → ℝ} (hHc : ∀ ω, Continuous fun s => H s ω)
    (t : ℝ≥0) (n k : ℕ) {η : ℝ} (hη : 0 ≤ η) {ω : Ω}
    (hω : ω ∉ oscSet H t ((t : ℝ) / 2 ^ n) η) (hk : k < 2 ^ n) {u : ℝ} (hu0 : 0 ≤ u)
    (hlo : (k : ℝ) * t.val / 2 ^ n ≤ u) (hhi : u ≤ ((k : ℝ) + 1) * t.val / 2 ^ n)
    (hut : u ≤ t.val) :
    |H (dyTime t n k) ω - H u.toNNReal ω| ≤ η := by
  have ht : (0 : ℝ) ≤ t.val := t.2
  rcases ht.eq_or_lt with h0 | hpos
  · have hu : u = 0 := le_antisymm (h0 ▸ hut) hu0
    have hd : dyTime t n k = 0 := by
      have : t = 0 := NNReal.coe_eq_zero.1 h0.symm
      simp [dyTime, this]
    rw [hu, hd, Real.toNNReal_zero, sub_self, abs_zero]
    exact hη
  set y : ℕ → ℝ := fun m => u * 2 ^ (m + n) / t.val with hy
  set s : ℕ → ℝ≥0 := fun m => dyTime t (m + n) ⌊y m⌋₊ with hs
  have hsR : ∀ m, (s m : ℝ) = (⌊y m⌋₊ : ℝ) * t.val / 2 ^ (m + n) := fun m => by
    simp [hs, dyTime]
  have hy0 : ∀ m, 0 ≤ y m := fun m => by simp only [hy]; positivity
  have hyt : ∀ m, y m * t.val / 2 ^ (m + n) = u := fun m => by
    simp only [hy]; field_simp
  have hs_le : ∀ m, (s m : ℝ) ≤ u := fun m => by
    rw [hsR, ← hyt m]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.floor_le (hy0 m)) ht)
      (by positivity)
  have hs_gt : ∀ m, u - t.val / 2 ^ (m + n) ≤ (s m : ℝ) := fun m => by
    have h1 := Nat.lt_floor_add_one (y m)
    have h3 : u - t.val / 2 ^ (m + n) = (y m - 1) * t.val / 2 ^ (m + n) := by
      rw [← hyt m]; field_simp; try ring
    rw [hsR, h3]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [h1]) ht)
      (by positivity)
  have hs_ge : ∀ m, (dyTime t n k : ℝ) ≤ (s m : ℝ) := fun m => by
    have hkm : ((k * 2 ^ m : ℕ) : ℝ) ≤ y m := by
      push_cast
      simp only [hy]
      rw [le_div_iff₀ hpos, pow_add]
      rw [div_le_iff₀ (by positivity)] at hlo
      have hm2 := mul_le_mul_of_nonneg_left hlo (pow_pos (two_pos (α := ℝ)) m).le
      linarith only [hm2]
    have hfl : ((k * 2 ^ m : ℕ) : ℝ) ≤ (⌊y m⌋₊ : ℝ) := by exact_mod_cast Nat.le_floor hkm
    have e : (dyTime t n k : ℝ) = ((k * 2 ^ m : ℕ) : ℝ) * t.val / 2 ^ (m + n) := by
      simp only [dyTime]; push_cast; rw [pow_add]; field_simp; try rfl
    rw [e, hsR]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hfl ht) (by positivity)
  have hdk : (dyTime t n k : ℝ) = (k : ℝ) * t.val / 2 ^ n := by simp [dyTime]
  have hbound : ∀ m, |H (dyTime t n k) ω - H (s m) ω| ≤ η := fun m => by
    by_contra hc
    refine hω (Set.mem_iUnion.2 ⟨((n, k), (m + n, ⌊y m⌋₊)), hk.le, ?_, ?_, lt_of_not_ge hc⟩)
    · refine Nat.floor_le_of_le ?_
      simp only [hy]
      rw [div_le_iff₀ hpos]; push_cast
      exact (mul_le_mul_of_nonneg_right hut (by positivity)).trans_eq (mul_comm _ _)
    · show |(dyTime t n k : ℝ) - (s m : ℝ)| ≤ (t : ℝ) / 2 ^ n
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hs_ge m))]
      have e1 : ((k : ℝ) + 1) * t.val / 2 ^ n - (k : ℝ) * t.val / 2 ^ n = t.val / 2 ^ n := by ring
      have e2 := hs_le m
      rw [hdk]
      show (s m : ℝ) - (k : ℝ) * t.val / 2 ^ n ≤ t.val / 2 ^ n
      linarith only [e1, e2, hhi]
  have hreal : Tendsto (fun m => (s m : ℝ)) atTop (𝓝 u) := by
    have hpow : Tendsto (fun m : ℕ => t.val / 2 ^ (m + n)) atTop (𝓝 0) := by
      have h := (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).comp
        (tendsto_add_atTop_nat n)
      exact Tendsto.div_atTop tendsto_const_nhds h
    have hlow : Tendsto (fun m : ℕ => u - t.val / 2 ^ (m + n)) atTop (𝓝 u) := by
      simpa using (tendsto_const_nhds (x := u)).sub hpow
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds hs_gt hs_le
  have hnn : Tendsto s atTop (𝓝 u.toNNReal) := by
    have := (continuous_real_toNNReal.tendsto u).comp hreal
    simpa [Function.comp_def] using this
  have hcont : Continuous fun x : ℝ≥0 => |H (dyTime t n k) ω - H x ω| :=
    (continuous_const.sub (hHc ω)).abs
  exact le_of_tendsto' ((hcont.tendsto u.toNNReal).comp hnn) (fun m => hbound m)

end M6trunc

section M6exist
variable [MeasurableSpace Ω]

/-- M6: every continuous process adapted to the completed Brownian past has an Ito integral
against each Brownian coordinate. -/
theorem exists_hasBrownianItoIntegral {P : Measure Ω} {W : ℝ≥0 → Ω → SDEState d}
    (hW : IsStandardBrownian P W) (x₀ : SDEState d) (j : Fin d) {H : ℝ≥0 → Ω → ℝ}
    (hHm : ∀ s, Measurable[completedBrownianPast P W (fun _ => x₀) s] (H s))
    (hHc : ∀ ω, Continuous fun s => H s ω) :
    ∃ J : ℝ≥0 → Ω → ℝ, HasBrownianItoIntegral P (completedBrownianPast P W (fun _ => x₀))
      (fun s ω => W s ω j) H J := by
  exact (EthierKurtz.brownian_ito_integral_and_formula hW x₀).1 j H hHm hHc
end M6exist


section M7grid

end M7grid

section M7zero
variable [MeasurableSpace Ω]

end M7zero


section M7qv
variable [MeasurableSpace Ω]

end M7qv

section M7c
variable [MeasurableSpace Ω]

end M7c

section M8a
variable [MeasurableSpace Ω]


end M8a

section M8b
variable [MeasurableSpace Ω]

end M8b

section M8c
variable [MeasurableSpace Ω]

end M8c

section M8d
variable [MeasurableSpace Ω]

end M8d

section M8e
variable [MeasurableSpace Ω]

end M8e


section M8f
variable [MeasurableSpace Ω]

end M8f


section M8f2
variable [MeasurableSpace Ω]

theorem itoStepValue_integral (t : ℝ≥0) (n : ℕ) (c : ℕ → Ω → ℝ) (ω : Ω) :
    ∫ u in (0 : ℝ)..t.val, itoStepValue t n c u ω =
      (∑ k ∈ Finset.range (2 ^ n), c k ω) * ((t / (2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) := by
  have hT : (0 : ℝ) ≤ t.val := t.2
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  simp_rw [itoStepValue_eq_sum_indicator]
  rw [intervalIntegral.integral_finsetSum
    (fun k _ => intervalIntegrable_indicator_Ioc_const _ _ _ _ hT), Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk0 := Finset.mem_range.1 hk
  have hk' : (k : ℝ) + 1 ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.succ_le_of_lt hk0
  have ha : 0 ≤ (k : ℝ) * t.val / (2 : ℝ) ^ n :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg k) hT) h2.le
  have hab : (k : ℝ) * t.val / (2 : ℝ) ^ n ≤ ((k : ℝ) + 1) * t.val / (2 : ℝ) ^ n :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hT) h2.le
  have hbT : ((k : ℝ) + 1) * t.val / (2 : ℝ) ^ n ≤ t.val := by
    rw [div_le_iff₀ h2]
    have := mul_le_mul_of_nonneg_right hk' hT
    linarith
  rw [intervalIntegral.integral_of_le hT, integral_indicator_const _ measurableSet_Ioc,
    measureReal_restrict_apply measurableSet_Ioc,
    Set.inter_eq_left.2 (Set.Ioc_subset_Ioc ha hbT), Real.volume_real_Ioc_of_le hab, smul_eq_mul]
  simp only [NNReal.val_eq_coe, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat]
  field_simp
  ring

/-- M8f: left-point Riemann sums of a pathwise continuous process converge pathwise. -/
theorem riemann_tendsto {H : ℝ≥0 → Ω → ℝ} (hHc : ∀ ω, Continuous fun s => H s ω)
    (t : ℝ≥0) (ω : Ω) :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.range (2 ^ n), H (dyTime t n k) ω) *
      ((t / (2 : ℝ≥0) ^ n : ℝ≥0) : ℝ)) atTop (𝓝 (∫ u in (0 : ℝ)..t.val, H u.toNNReal ω)) := by
  have ht : (0 : ℝ) ≤ t.val := t.2
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η : ℝ := ε / (2 * (t.val + 1)) with hηdef
  have hη : 0 < η := by positivity
  have hempty := iInter_oscSet_eq_empty hHc t hη
  have hex : ∃ n0 : ℕ, ω ∉ oscSet H t ((t : ℝ) / 2 ^ n0) η := by
    by_contra h
    push_neg at h
    have hmem : ω ∈ (⋂ n : ℕ, oscSet H t ((t : ℝ) / 2 ^ n) η) := Set.mem_iInter.2 h
    rw [hempty] at hmem
    exact hmem
  obtain ⟨n0, hn0⟩ := hex
  refine ⟨n0, fun n hn => ?_⟩
  have hω : ω ∉ oscSet H t ((t : ℝ) / 2 ^ n) η := fun h => hn0 (oscSet_mono H t
    (div_le_div_of_nonneg_left (NNReal.coe_nonneg t) (by positivity)
      (pow_le_pow_right₀ one_le_two hn)) η h)
  have hI := itoStepValue_integral t n (fun k ω => H (dyTime t n k) ω) ω
  have hHi : IntervalIntegrable (fun u : ℝ => H u.toNNReal ω) volume 0 t.val :=
    ((hHc ω).comp continuous_real_toNNReal).intervalIntegrable _ _
  rw [Real.dist_eq, ← hI, ← intervalIntegral.integral_sub
    (itoStepValue_intervalIntegrable _ _ _ _) hHi]
  have hb : ∀ u ∈ Set.uIoc (0 : ℝ) t.val,
      ‖itoStepValue t n (fun k ω => H (dyTime t n k) ω) u ω - H u.toNNReal ω‖ ≤ η := by
    intro u hu
    rw [Set.uIoc_of_le ht] at hu
    obtain ⟨k, hk, hlo, hhi, hval⟩ :=
      itoStepValue_eq_cell t n (fun k ω => H (dyTime t n k) ω) hu ω
    rw [hval, Real.norm_eq_abs]
    exact abs_H_sub_le_of_not_mem_oscSet hHc t n k hη.le hω hk hu.1.le hlo.le hhi hu.2
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [sub_zero, abs_of_nonneg ht, Real.norm_eq_abs] at hle
  refine lt_of_le_of_lt hle ?_
  rw [hηdef, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  linarith only [hε, mul_nonneg hε.le ht]

end M8f2


section M8f3
variable [MeasurableSpace Ω]

end M8f3


section M8gTaylor
open Set

end M8gTaylor

section M8g
variable [MeasurableSpace Ω]

end M8g


section M8g2

end M8g2


section M8g3
variable [MeasurableSpace Ω]

end M8g3

section M8g4
variable [MeasurableSpace Ω]

/-- Coordinates of a linear functional on `SDEState d`. -/
theorem clm_coord (L : SDEState d →L[ℝ] ℝ) (v : SDEState d) :
    L v = ∑ i, v i * L (EuclideanSpace.single i 1) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v]
  simp [map_sum, map_smul, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]

theorem clm2_coord (B : SDEState d →L[ℝ] SDEState d →L[ℝ] ℝ) (v w : SDEState d) :
    B v w = ∑ i, ∑ i', v i * w i' *
      B (EuclideanSpace.single i 1) (EuclideanSpace.single i' 1) := by
  rw [clm_coord (B v) w]
  have h : ∀ i', B v (EuclideanSpace.single i' 1) =
      ∑ i, v i * B (EuclideanSpace.single i 1) (EuclideanSpace.single i' 1) := fun i' =>
    clm_coord (B.flip (EuclideanSpace.single i' 1)) v
  simp only [h, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring

end M8g4

section M8g5
variable [MeasurableSpace Ω]

/-- M8g5: **Ito's formula** for a `C²` function of a `d`-dimensional Ito process
`X^i = X^i_0 + Σ_j ∫ H^{ij} dW^j + ∫ b^i du` (continuous adapted coefficients). -/
theorem ito_formula {P : Measure Ω} [IsFiniteMeasure P] {W : ℝ≥0 → Ω → SDEState d}
    (hW : IsStandardBrownian P W) (x₀ : SDEState d) {e : ℕ} {X : ℝ≥0 → Ω → SDEState e}
    (hXm : ∀ s, Measurable (X s)) (hXc : ∀ ω, Continuous fun s => X s ω)
    (hXa : ∀ s, Measurable[completedBrownianPast P W (fun _ => x₀) s] (X s))
    {H J : Fin e → Fin d → ℝ≥0 → Ω → ℝ} {b : Fin e → ℝ≥0 → Ω → ℝ}
    (hHm : ∀ i j s, Measurable[completedBrownianPast P W (fun _ => x₀) s] (H i j s))
    (hHc : ∀ i j ω, Continuous fun s => H i j s ω)
    (hJ : ∀ i j, HasBrownianItoIntegral P (completedBrownianPast P W (fun _ => x₀))
      (fun s ω => W s ω j) (H i j) (J i j))
    (hbm : ∀ i s, Measurable[completedBrownianPast P W (fun _ => x₀) s] (b i s))
    (hbc : ∀ i ω, Continuous fun s => b i s ω)
    (hX : ∀ᵐ ω ∂P, ∀ (s : ℝ≥0) (i : Fin e), X s ω i = X 0 ω i + (∑ j, J i j s ω) +
      ∫ u in (0 : ℝ)..s.val, b i u.toNNReal ω)
    {f : SDEState e → ℝ} (hf : ContDiff ℝ 2 f) {K : Fin e → Fin d → ℝ≥0 → Ω → ℝ}
    (hK : ∀ i j, HasBrownianItoIntegral P (completedBrownianPast P W (fun _ => x₀))
      (fun s ω => W s ω j)
      (fun s ω => fderiv ℝ f (X s ω) (EuclideanSpace.single i 1) * H i j s ω) (K i j))
    (t : ℝ≥0) :
    ∀ᵐ ω ∂P, f (X t ω) = f (X 0 ω) + (∑ i, ∑ j, K i j t ω) +
      (∑ i, ∫ u in (0 : ℝ)..t.val,
        fderiv ℝ f (X u.toNNReal ω) (EuclideanSpace.single i 1) * b i u.toNNReal ω) +
      (1 / 2) * ∑ i, ∑ i', ∑ j, ∫ u in (0 : ℝ)..t.val,
        fderiv ℝ (fderiv ℝ f) (X u.toNNReal ω) (EuclideanSpace.single i 1)
          (EuclideanSpace.single i' 1) * H i j u.toNNReal ω * H i' j u.toNNReal ω := by
  exact (EthierKurtz.brownian_ito_integral_and_formula hW x₀).2.2 e X hXm hXc hXa H J b hHm hHc hJ hbm hbc hX f hf K hK t
end M8g5

section M9a
variable [MeasurableSpace Ω]

/-- M9a: the Ito integral of a bounded continuous adapted integrand is square integrable,
with `E[J_t²] ≤ C² t` and mean zero. -/
theorem ito_integral_memLp_meanZero {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → SDEState d} (hW : IsStandardBrownian P W) (x₀ : SDEState d) (j : Fin d)
    {H J : ℝ≥0 → Ω → ℝ}
    (hHm : ∀ s, Measurable[completedBrownianPast P W (fun _ => x₀) s] (H s))
    (hHc : ∀ ω, Continuous fun s => H s ω) {C : ℝ} (hC : ∀ s ω, |H s ω| ≤ C)
    (hJ : HasBrownianItoIntegral P (completedBrownianPast P W (fun _ => x₀))
      (fun s ω => W s ω j) H J) (t : ℝ≥0) :
    MemLp (J t) 2 P ∧ ∫ ω, J t ω ^ 2 ∂P ≤ C ^ 2 * t ∧ ∫ ω, J t ω ∂P = 0 := by
  exact (EthierKurtz.brownian_ito_integral_and_formula hW x₀).2.1 j H J hHm hHc C hC hJ t
end M9a


section M9c
/-! M9c: calculus for the pathwise-uniqueness test function (line derivatives, cutoff). -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem line_hasDerivAt {f : E → ℝ} (hf : Differentiable ℝ f) (u v : E) (s : ℝ) :
    HasDerivAt (fun r : ℝ => f (u + r • v)) (fderiv ℝ f (u + s • v) v) s := by
  have h := (hf (u + s • v)).hasFDerivAt.comp_hasDerivAt s
    (((hasDerivAt_id s).smul_const v).const_add u)
  simpa [Function.comp_def] using h

theorem line_hasDerivAt2 {f : E → ℝ} (hf : ContDiff ℝ 2 f) (u v : E) :
    HasDerivAt (fun r : ℝ => fderiv ℝ f (u + r • v) v) (fderiv ℝ (fderiv ℝ f) u v v) 0 := by
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hc : ∀ w, HasFDerivAt (fun w => fderiv ℝ f w v) ((fderiv ℝ (fderiv ℝ f) w).flip v) w :=
    fun w => by simpa using (hd w).hasFDerivAt.clm_apply (hasFDerivAt_const v w)
  have h := (hc (u + (0 : ℝ) • v)).comp_hasDerivAt (0 : ℝ)
    (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u)
  simpa [Function.comp_def] using h

/-- First directional derivative from an explicit line derivative. -/
theorem fderiv_eq_of_line {f : E → ℝ} (hf : Differentiable ℝ f) (u v : E) {c : ℝ}
    (h1 : HasDerivAt (fun r : ℝ => f (u + r • v)) c 0) : fderiv ℝ f u v = c := by
  have h := line_hasDerivAt hf u v 0
  simp only [zero_smul, add_zero] at h
  exact h.unique h1


end M9c

section M9cF
/-! The concrete test function on `SDEState (d + d + 1)` = (x, y, a). -/

def ixc (k : Fin d) : Fin (d + d + 1) := Fin.castSucc (Fin.castAdd d k)
def iyc (k : Fin d) : Fin (d + d + 1) := Fin.castSucc (Fin.natAdd d k)
def iac : Fin (d + d + 1) := Fin.last _

theorem coord_contDiff {e : ℕ} (i : Fin e) {n : ℕ∞} :
    ContDiff ℝ n (fun u : SDEState e => u i) :=
  (EuclideanSpace.proj i : SDEState e →L[ℝ] ℝ).contDiff

end M9cF


section M9c2
/-! Packing `(x, y, a)` into `SDEState (d + d + 1)` and the structure of `Ff`. -/

/-- `(x, y, a) ↦ u` with `u (ixc k) = x k`, `u (iyc k) = y k`, `u iac = a`. -/
noncomputable def pack (x y : SDEState d) (a : ℝ) : SDEState (d + d + 1) :=
  WithLp.toLp 2 (fun i => Fin.lastCases a (fun j => Fin.addCases (fun k => x k) (fun k => y k) j) i)

@[simp] theorem pack_ixc (x y : SDEState d) (a : ℝ) (k : Fin d) : pack x y a (ixc k) = x k := by
  simp [pack, ixc]

@[simp] theorem pack_iyc (x y : SDEState d) (a : ℝ) (k : Fin d) : pack x y a (iyc k) = y k := by
  show Fin.lastCases a (fun j => Fin.addCases (fun k => x k) (fun k => y k) j)
    (Fin.castSucc (Fin.natAdd d k)) = y k
  rw [Fin.lastCases_castSucc, Fin.addCases_right]

@[simp] theorem pack_iac (x y : SDEState d) (a : ℝ) : pack x y a iac = a := by
  simp [pack, iac]

end M9c2


section M9d
/-! The generator of `Ff` along the coupled pair (x, y, a) and its sign inside the ball. -/

/-- Column `j` of a diffusion matrix. -/
noncomputable def scol (s : SDEDiffusion d) (j : Fin d) : SDEState d :=
  WithLp.toLp 2 (fun k => s (k, j))

end M9d


section M9d2
/-! Global bounds for the generator and the integrands (compact support of `Ff` in (x, y)). -/

theorem pack_continuous {α : Type*} [TopologicalSpace α] {f g : α → SDEState d} {h : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous fun p => pack (f p) (g p) (h p) := by
  unfold pack
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  induction i using Fin.lastCases with
  | last => simp only [Fin.lastCases_last]; exact hh
  | cast j =>
    induction j using Fin.addCases with
    | left k =>
      simp only [Fin.lastCases_castSucc, Fin.addCases_left]
      exact (continuous_apply k).comp ((PiLp.continuous_ofLp 2 _).comp hf)
    | right k =>
      simp only [Fin.lastCases_castSucc, Fin.addCases_right]
      exact (continuous_apply k).comp ((PiLp.continuous_ofLp 2 _).comp hg)

theorem scol_continuous {α : Type*} [TopologicalSpace α] {s : α → SDEDiffusion d}
    (hs : Continuous s) (j : Fin d) : Continuous fun p => scol (s p) j := by
  unfold scol
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k =>
    (continuous_apply (k, j)).comp ((PiLp.continuous_ofLp 2 _).comp hs))

end M9d2



section M9e1
/-! Zero integral, measurability of time integrals, the exponential primitive identity, and the
pointwise generator bound with the localizing rate `kap`. -/

theorem hasBrownianItoIntegral_zero [MeasurableSpace Ω] (P : Measure Ω)
    (ℱ : ℝ≥0 → MeasurableSpace Ω) (W : ℝ≥0 → Ω → ℝ) :
    HasBrownianItoIntegral P ℱ W (fun _ _ => 0) (fun _ _ => 0) := by
  refine ⟨fun t ω => by simp, fun t => ⟨fun _ _ _ => 0, fun _ _ _ => measurable_const,
    fun _ => ⟨0, fun _ _ _ => by simp⟩, ?_, ?_⟩⟩
  · convert (show TendstoInMeasure P (fun (_ : ℕ) (_ : Ω) => (0 : ℝ)) atTop fun _ => 0 from
      fun ε hε => by simp [hε.ne']) using 1
    funext n ω
    have hz : ∀ u, itoStepValue t n (fun (_ : ℕ) (_ : Ω) => (0 : ℝ)) u ω = 0 := fun u =>
      Finset.sum_eq_zero fun k _ => ite_self _
    simp [hz]
  · convert (show TendstoInMeasure P (fun (_ : ℕ) (_ : Ω) => (0 : ℝ)) atTop fun _ => 0 from
      fun ε hε => by simp [hε.ne']) using 1
    funext n ω; simp [itoStepSum]

theorem measurable_intervalIntegral_of_continuous [MeasurableSpace Ω] (m : MeasurableSpace Ω)
    {H : ℝ≥0 → Ω → ℝ} (t : ℝ≥0) (hHm : ∀ s, s ≤ t → Measurable[m] (H s))
    (hHc : ∀ ω, Continuous fun s => H s ω) :
    Measurable[m] (fun ω => ∫ u in (0 : ℝ)..t.val, H u.toNNReal ω) := by
  refine measurable_of_tendsto_metrizable (f := fun n ω => (∑ k ∈ Finset.range (2 ^ n), H (dyTime t n k) ω) *
      ((t / (2 : ℝ≥0) ^ n : ℝ≥0) : ℝ)) (fun n => ?_)
    (tendsto_pi_nhds.2 fun ω => riemann_tendsto hHc t ω)
  refine Measurable.mul_const ?_ _
  exact Finset.measurable_sum _ fun k hk =>
    hHm _ (dyTime_le t (Finset.mem_range.1 hk).le)

end M9e1


section M9e2
/-! Ito formula for `Ff r (X, Y, A)` and pathwise uniqueness for time-homogeneous, locally
Lipschitz coefficients (no stopping times: localization through the rate `kap`). -/

end M9e2


end ItoLib

end FlatM_ItoM1
-- ===== E =====
section FlatM_E
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators
set_option autoImplicit false
namespace ItoLib
open EthierKurtz
variable {Ω : Type*} {d : ℕ}

section M10b1
/-! M10b-1: pathwise identification of Ito integrals. For an integrand that is an indefinite
integral in time (`h s = h 0 + ∫₀ˢ D`), left-point sums converge pathwise to the integration by
parts value `h t w t - h 0 w 0 - ∫₀ᵗ w D`; and pathwise limits of left-point sums are Ito
integrals in the sense of `HasBrownianItoIntegral`. -/

end M10b1

section M10b2
/-! M10b-2 (generic part): piecewise-linear interpolation of a sequence on the grid `k h`,
defined as a primitive of the piecewise-constant slope. -/

end M10b2

section M10b2s
/-! M10b-2: the truncated Euler scheme with lagged, linearly interpolated coefficients, driven by a
deterministic path `w`. `eulerZZ k = (Z_{k-1}, Z_k)`. -/

variable (s₁ : SDEState d → SDEDiffusion d) (b₁ : SDEState d → SDEState d) (h : ℝ)
  (w : ℝ≥0 → SDEState d)

variable {s₁ b₁ h w}

end M10b2s


section M10b2w
/-! M10b-2 (random part): the scheme driven by a Brownian path is adapted, continuous, and an
Ito process. Measurability is proved for any monotone family `G` of σ-algebras that sees the
past of `W` (used with `G = completedBrownianPast` and with the ambient σ-algebra). -/

variable {W : ℝ≥0 → Ω → SDEState d} {G : ℝ≥0 → MeasurableSpace Ω}
  {s₁ : SDEState d → SDEDiffusion d} {b₁ : SDEState d → SDEState d} {h : ℝ}

end M10b2w


section M10b2i
/-! M10b-2: the scheme driven by standard Brownian motion is an Ito process in the sense of
`ito_formula`. -/

variable [MeasurableSpace Ω] {W : ℝ≥0 → Ω → SDEState d}
  {s₁ : SDEState d → SDEDiffusion d} {b₁ : SDEState d → SDEState d} {h : ℝ}

end M10b2i


section M10b4a
/-! M10b-4 (a): Ito formula for `Ff r` along `(X, Y, A)` where `X`, `Y` are general Ito
processes (matrix integrands `HX`, `HY`, drifts `bX`, `bY`), `A = ∫ κ(X, Y)`. -/

end M10b4a


section M10b4b
/-! M10b-4 (b): pathwise bounds for the generator `driftG` when `X` has coefficients
`σ₀(X), b₀(X)` and `Y` has arbitrary coefficients `σy, by'`. -/

/-- Expectation bound from an Ito decomposition `F = c + Z + D` with `E Z = 0`, `F ≥ 0`. -/
theorem lintegral_le_of_ito [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F Z D E : Ω → ℝ} {c β : ℝ} (hF0 : ∀ᵐ ω ∂P, 0 ≤ F ω) (hZi : Integrable Z P)
    (hZ0 : ∫ ω, Z ω ∂P = 0) (hEq : ∀ᵐ ω ∂P, F ω = c + Z ω + D ω)
    (hD : ∀ᵐ ω ∂P, D ω ≤ β + E ω) (hE : Integrable E P) :
    ∫⁻ ω, ENNReal.ofReal (F ω) ∂P ≤ ENNReal.ofReal (c + β + ∫ ω, E ω ∂P) := by
  have hle : ∀ᵐ ω ∂P, F ω ≤ Z ω + (c + β) + E ω := by
    filter_upwards [hEq, hD] with ω h1 h2
    rw [h1]; linarith
  have hi : Integrable (fun ω => Z ω + (c + β) + E ω) P :=
    (hZi.add (integrable_const _)).add hE
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal (Z ω + (c + β) + E ω) ∂P :=
        lintegral_mono_ae (hle.mono fun ω h => ENNReal.ofReal_le_ofReal h)
    _ = ENNReal.ofReal (∫ ω, (Z ω + (c + β) + E ω) ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal hi
          (by filter_upwards [hle, hF0] with ω h h0 using h0.trans h)).symm
    _ = ENNReal.ofReal (c + β + ∫ ω, E ω ∂P) := by
        have e1 : ∫ ω, (Z ω + (c + β) + E ω) ∂P = ∫ ω, (Z ω + (c + β)) ∂P + ∫ ω, E ω ∂P :=
          integral_add (hZi.add (integrable_const _)) hE
        have e2 : ∫ ω, (Z ω + (c + β)) ∂P = ∫ ω, Z ω ∂P + ∫ _ω, (c + β) ∂P :=
          integral_add hZi (integrable_const _)
        rw [e1, e2, hZ0, integral_const]
        simp

end M10b4b

end ItoLib

end FlatM_E
-- ===== F =====
section FlatM_F
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators
set_option autoImplicit false

namespace ItoLib
open EthierKurtz
variable {Ω : Type*} {d : ℕ}

section M10c1
/-! M10c-1: the saturating profile `ψ(Q) = 1 - (1 - st(Q/4)) e^{-Q}` (`ψ(0) = 0`, `ψ = 1` for
`Q ≥ 4`, `ψ(Q) ≥ Q/5` on `[0,4]`) and the test function
`Gf r (x, y, a) = e^{-a} χ_r(|x|²) ψ(|x-y|²)` (cut-off in `x` only). -/

end M10c1

section M10c2
/-! M10c-2: the generator of `Gf r` along `(X, Y, A)` and its form inside the `x`-ball. -/

end M10c2

section M10c3
/-! M10c-3: pointwise bounds for the generator `driftH` of `Gf r`. -/

end M10c3

end ItoLib

end FlatM_F
-- ===== G =====
section FlatM_G
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators
set_option autoImplicit false

namespace ItoLib
open EthierKurtz
variable {Ω : Type*} {d : ℕ}

section M10c4
/-! M10c-4: the Ito formula along `(X, Y, A)` for an arbitrary `C²` test function `F` whose
martingale integrands are bounded (`ito_coupled_F`); applied to `Gf r`. -/

/-- Generator of a `C²` function `F` along `(X, Y, A)` with coefficient values `σx, bx` for `X`
and `σy, by'` for `Y`. -/
noncomputable def driftGen (F : SDEState (d + d + 1) → ℝ) (κ : ℝ) (σx : SDEDiffusion d) (bx : SDEState d) (σy : SDEDiffusion d)
    (by' : SDEState d) (x y : SDEState d) (a : ℝ) : ℝ :=
  fderiv ℝ F (pack x y a) (pack bx by' κ) +
    (1 / 2) * ∑ j, fderiv ℝ (fderiv ℝ F) (pack x y a)
      (pack (scol σx j) (scol σy j) 0) (pack (scol σx j) (scol σy j) 0)

theorem driftGen_coords (F : SDEState (d + d + 1) → ℝ) (κ : ℝ) (σx : SDEDiffusion d) (bx : SDEState d) (σy : SDEDiffusion d)
    (by' : SDEState d) (x y : SDEState d) (a : ℝ) :
    (∑ i, fderiv ℝ F (pack x y a) (EuclideanSpace.single i 1) * pack bx by' κ i) +
      (1 / 2) * ∑ i, ∑ i', ∑ j, fderiv ℝ (fderiv ℝ F) (pack x y a)
        (EuclideanSpace.single i 1) (EuclideanSpace.single i' 1) *
          pack (scol σx j) (scol σy j) 0 i * pack (scol σx j) (scol σy j) 0 i'
      = driftGen F κ σx bx σy by' x y a := by
  unfold driftGen
  rw [clm_coord (fderiv ℝ F (pack x y a)) (pack bx by' κ)]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · congr 1
    rw [Finset.sum_congr rfl fun j _ => clm2_coord (fderiv ℝ (fderiv ℝ F) (pack x y a))
      (pack (scol σx j) (scol σy j) 0) (pack (scol σx j) (scol σy j) 0)]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring

set_option maxHeartbeats 1000000 in
/-- Ito formula for a `C²` function `F` along `(X, Y, A)` for general Ito processes `X`, `Y`. -/
theorem ito_coupled_F [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → SDEState d} (hW : IsStandardBrownian P W) (x₀ : SDEState d)
    {X Y : ℝ≥0 → Ω → SDEState d} {HX HY JX JY : ℝ≥0 → Ω → SDEDiffusion d}
    {bX bY : ℝ≥0 → Ω → SDEState d}
    (hXm : ∀ s, Measurable (X s)) (hYm : ∀ s, Measurable (Y s))
    (hXc : ∀ ω, Continuous fun s => X s ω) (hYc : ∀ ω, Continuous fun s => Y s ω)
    (hXa : ∀ s, Measurable[completedBrownianPast P W (fun _ => x₀) s] (X s))
    (hYa : ∀ s, Measurable[completedBrownianPast P W (fun _ => x₀) s] (Y s))
    (hHXa : ∀ s, Measurable[completedBrownianPast P W (fun _ => x₀) s] (HX s))
    (hHYa : ∀ s, Measurable[completedBrownianPast P W (fun _ => x₀) s] (HY s))
    (hHXc : ∀ ω, Continuous fun s => HX s ω) (hHYc : ∀ ω, Continuous fun s => HY s ω)
    (hbXa : ∀ s, Measurable[completedBrownianPast P W (fun _ => x₀) s] (bX s))
    (hbYa : ∀ s, Measurable[completedBrownianPast P W (fun _ => x₀) s] (bY s))
    (hbXc : ∀ ω, Continuous fun s => bX s ω) (hbYc : ∀ ω, Continuous fun s => bY s ω)
    (hJX : ∀ i j, HasBrownianItoIntegral P (completedBrownianPast P W (fun _ => x₀))
      (fun s ω => W s ω j) (fun s ω => HX s ω (i, j)) (fun s ω => JX s ω (i, j)))
    (hJY : ∀ i j, HasBrownianItoIntegral P (completedBrownianPast P W (fun _ => x₀))
      (fun s ω => W s ω j) (fun s ω => HY s ω (i, j)) (fun s ω => JY s ω (i, j)))
    (hXeq : ∀ᵐ ω ∂P, ∀ (s : ℝ≥0) i, X s ω i = X 0 ω i + (∑ j, JX s ω (i, j)) +
      ∫ u in (0 : ℝ)..s.val, bX u.toNNReal ω i)
    (hYeq : ∀ᵐ ω ∂P, ∀ (s : ℝ≥0) i, Y s ω i = Y 0 ω i + (∑ j, JY s ω (i, j)) +
      ∫ u in (0 : ℝ)..s.val, bY u.toNNReal ω i)
    {x0 y0 : SDEState d} (hX0 : ∀ᵐ ω ∂P, X 0 ω = x0) (hY0 : ∀ᵐ ω ∂P, Y 0 ω = y0)
    {κ : SDEState d → SDEState d → ℝ}
    (hκ : Continuous fun p : SDEState d × SDEState d => κ p.1 p.2)
    (hκ0 : ∀ x y, 0 ≤ κ x y) {F : SDEState (d + d + 1) → ℝ} (hF : ContDiff ℝ 2 F)
    (hFb : ∀ i j, ∃ C, ∀ s ω (a : ℝ), 0 ≤ a →
      |fderiv ℝ F (pack (X s ω) (Y s ω) a) (EuclideanSpace.single i 1) *
        pack (scol (HX s ω) j) (scol (HY s ω) j) 0 i| ≤ C)
    (t : ℝ≥0) :
    ∃ Z : Ω → ℝ, Integrable Z P ∧ ∫ ω, Z ω ∂P = 0 ∧
      ∀ᵐ ω ∂P, F (pack (X t ω) (Y t ω)
          (∫ u in (0 : ℝ)..t.val, κ (X u.toNNReal ω) (Y u.toNNReal ω))) =
        F (pack x0 y0 0) + Z ω + ∫ u in (0 : ℝ)..t.val,
          driftGen F (κ (X u.toNNReal ω) (Y u.toNNReal ω)) (HX u.toNNReal ω) (bX u.toNNReal ω)
            (HY u.toNNReal ω) (bY u.toNNReal ω) (X u.toNNReal ω) (Y u.toNNReal ω)
            (∫ v in (0 : ℝ)..((u.toNNReal : ℝ≥0) : ℝ), κ (X v.toNNReal ω) (Y v.toNNReal ω)) := by
  have hXYc : ∀ ω, Continuous fun s => (X s ω, Y s ω) := fun ω => (hXc ω).prodMk (hYc ω)
  have hXYa : ∀ s, Measurable[completedBrownianPast P W (fun _ => x₀) s]
      fun ω => (X s ω, Y s ω) := fun s => (hXa s).prodMk (hYa s)
  have hXYm : ∀ s, Measurable fun ω => (X s ω, Y s ω) := fun s => (hXm s).prodMk (hYm s)
  have hκc : ∀ ω, Continuous fun s => κ (X s ω) (Y s ω) := fun ω => hκ.comp (hXYc ω)
  -- the clock `A`
  let A : ℝ≥0 → Ω → ℝ := fun s ω => ∫ u in (0 : ℝ)..s.val, κ (X u.toNNReal ω) (Y u.toNNReal ω)
  have hAa : ∀ s, Measurable[completedBrownianPast P W (fun _ => x₀) s] (A s) := fun s =>
    measurable_intervalIntegral_of_continuous _ s
      (fun u hu => hκ.measurable.comp ((hXYa u).mono (completedBrownianPast_mono P W _ hu) le_rfl))
      hκc
  have hAm : ∀ s, Measurable (A s) := fun s =>
    measurable_intervalIntegral_of_continuous _ s (fun u _ => hκ.measurable.comp (hXYm u)) hκc
  have hA0 : ∀ s ω, 0 ≤ A s ω := fun s ω =>
    intervalIntegral.integral_nonneg s.2 fun u _ => hκ0 _ _
  have hAc : ∀ ω, Continuous fun s => A s ω := fun ω => by
    have hgc : Continuous fun u : ℝ => κ (X u.toNNReal ω) (Y u.toNNReal ω) :=
      (hκc ω).comp continuous_real_toNNReal
    have hp : Continuous fun b : ℝ => ∫ u in (0 : ℝ)..b, κ (X u.toNNReal ω) (Y u.toNNReal ω) :=
      continuous_iff_continuousAt.2 fun b =>
        (hgc.integral_hasStrictDerivAt 0 b).hasDerivAt.continuousAt
    exact hp.comp NNReal.continuous_coe
  -- the coupled process `U`
  let U : ℝ≥0 → Ω → SDEState (d + d + 1) := fun s ω => pack (X s ω) (Y s ω) (A s ω)
  have hpk : Continuous fun q : SDEState d × SDEState d × ℝ => pack q.1 q.2.1 q.2.2 :=
    pack_continuous continuous_fst (continuous_fst.comp continuous_snd)
      (continuous_snd.comp continuous_snd)
  have hUm : ∀ s, Measurable (U s) := fun s =>
    (hpk.measurable.comp ((hXm s).prodMk ((hYm s).prodMk (hAm s))) :)
  have hUa : ∀ s, Measurable[completedBrownianPast P W (fun _ => x₀) s] (U s) := fun s =>
    (hpk.measurable.comp ((hXa s).prodMk ((hYa s).prodMk (hAa s))) :)
  have hUc : ∀ ω, Continuous fun s => U s ω := fun ω =>
    hpk.comp ((hXc ω).prodMk ((hYc ω).prodMk (hAc ω)))
  have hcol : ∀ (i : Fin (d + d + 1)) (j : Fin d),
      Continuous fun p : SDEDiffusion d × SDEDiffusion d =>
        pack (scol p.1 j) (scol p.2 j) 0 i := fun i j =>
    ((coord_contDiff i (n := 0)).continuous).comp
      (pack_continuous (scol_continuous continuous_fst j)
        (scol_continuous continuous_snd j) continuous_const)
  have hbf : ∀ i : Fin (d + d + 1), Continuous fun q : SDEState d × SDEState d × ℝ =>
      pack q.1 q.2.1 q.2.2 i := fun i =>
    ((coord_contDiff i (n := 0)).continuous).comp hpk
  have hHH : ∀ ω, Continuous fun s => (HX s ω, HY s ω) := fun ω => (hHXc ω).prodMk (hHYc ω)
  have hHHa : ∀ s, Measurable[completedBrownianPast P W (fun _ => x₀) s]
      fun ω => (HX s ω, HY s ω) := fun s => (hHXa s).prodMk (hHYa s)
  have hBB : ∀ ω, Continuous fun s => (bX s ω, bY s ω, κ (X s ω) (Y s ω)) := fun ω =>
    (hbXc ω).prodMk ((hbYc ω).prodMk (hκc ω))
  have hBBa : ∀ s, Measurable[completedBrownianPast P W (fun _ => x₀) s]
      fun ω => (bX s ω, bY s ω, κ (X s ω) (Y s ω)) := fun s =>
    (hbXa s).prodMk ((hbYa s).prodMk (hκ.measurable.comp (hXYa s)))
  let HU : Fin (d + d + 1) → Fin d → ℝ≥0 → Ω → ℝ := fun i j s ω =>
    pack (scol (HX s ω) j) (scol (HY s ω) j) 0 i
  let JU : Fin (d + d + 1) → Fin d → ℝ≥0 → Ω → ℝ := fun i j s ω =>
    pack (WithLp.toLp 2 fun k => JX s ω (k, j)) (WithLp.toLp 2 fun k => JY s ω (k, j)) 0 i
  let bU : Fin (d + d + 1) → ℝ≥0 → Ω → ℝ := fun i s ω =>
    pack (bX s ω) (bY s ω) (κ (X s ω) (Y s ω)) i
  have hHm : ∀ i j s, Measurable[completedBrownianPast P W (fun _ => x₀) s] (HU i j s) :=
    fun i j s => ((hcol i j).measurable.comp (hHHa s) :)
  have hHc : ∀ i j ω, Continuous fun s => HU i j s ω := fun i j ω => (hcol i j).comp (hHH ω)
  have hbm : ∀ i s, Measurable[completedBrownianPast P W (fun _ => x₀) s] (bU i s) :=
    fun i s => ((hbf i).measurable.comp (hBBa s) :)
  have hbc : ∀ i ω, Continuous fun s => bU i s ω := fun i ω => (hbf i).comp (hBB ω)
  have hJ : ∀ i j, HasBrownianItoIntegral P (completedBrownianPast P W (fun _ => x₀))
      (fun s ω => W s ω j) (HU i j) (JU i j) := by
    intro i j
    induction i using Fin.lastCases with
    | last =>
      have e1 : HU (Fin.last _) j = fun _ _ => 0 := by
        funext s ω; exact pack_iac _ _ _
      have e2 : JU (Fin.last _) j = fun _ _ => 0 := by
        funext s ω; exact pack_iac _ _ _
      rw [e1, e2]; exact hasBrownianItoIntegral_zero _ _ _
    | cast i' =>
      induction i' using Fin.addCases with
      | left k =>
        have e1 : HU (Fin.castSucc (Fin.castAdd d k)) j = fun s ω => HX s ω (k, j) := by
          funext s ω; exact pack_ixc _ _ _ k
        have e2 : JU (Fin.castSucc (Fin.castAdd d k)) j = fun s ω => JX s ω (k, j) := by
          funext s ω; exact pack_ixc _ _ _ k
        rw [e1, e2]; exact hJX k j
      | right k =>
        have e1 : HU (Fin.castSucc (Fin.natAdd d k)) j = fun s ω => HY s ω (k, j) := by
          funext s ω; exact pack_iyc _ _ _ k
        have e2 : JU (Fin.castSucc (Fin.natAdd d k)) j = fun s ω => JY s ω (k, j) := by
          funext s ω; exact pack_iyc _ _ _ k
        rw [e1, e2]; exact hJY k j
  have hUeq : ∀ᵐ ω ∂P, ∀ (s : ℝ≥0) (i : Fin (d + d + 1)), U s ω i = U 0 ω i +
      (∑ j, JU i j s ω) + ∫ u in (0 : ℝ)..s.val, bU i u.toNNReal ω := by
    filter_upwards [hXeq, hYeq] with ω hx hy s i
    induction i using Fin.lastCases with
    | last =>
      show U s ω iac = U 0 ω iac + (∑ j, JU iac j s ω) + ∫ u in (0 : ℝ)..s.val, bU iac u.toNNReal ω
      simp [U, JU, bU, A]
    | cast i' =>
      induction i' using Fin.addCases with
      | left k =>
        show U s ω (ixc k) = U 0 ω (ixc k) + (∑ j, JU (ixc k) j s ω) +
          ∫ u in (0 : ℝ)..s.val, bU (ixc k) u.toNNReal ω
        simp only [U, JU, bU, pack_ixc]
        exact hx s k
      | right k =>
        show U s ω (iyc k) = U 0 ω (iyc k) + (∑ j, JU (iyc k) j s ω) +
          ∫ u in (0 : ℝ)..s.val, bU (iyc k) u.toNNReal ω
        simp only [U, JU, bU, pack_iyc]
        exact hy s k
  -- the martingale integrals
  have hD1c : Continuous (fderiv ℝ F) :=
    hF.continuous_fderiv two_ne_zero
  have hD2c : Continuous (fderiv ℝ (fderiv ℝ F)) :=
    (hF.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  have hKf : ∀ (i : Fin (d + d + 1)) (j : Fin d),
      Continuous fun q : (SDEState d × SDEState d × ℝ) × (SDEDiffusion d × SDEDiffusion d) =>
        fderiv ℝ F (pack q.1.1 q.1.2.1 q.1.2.2) (EuclideanSpace.single i 1) *
          pack (scol q.2.1 j) (scol q.2.2 j) 0 i := fun i j =>
    ((hD1c.comp (hpk.comp continuous_fst)).clm_apply continuous_const).mul
      ((hcol i j).comp continuous_snd)
  have hKm : ∀ i j s, Measurable[completedBrownianPast P W (fun _ => x₀) s]
      (fun ω => fderiv ℝ F (U s ω) (EuclideanSpace.single i 1) * HU i j s ω) :=
    fun i j s => ((hKf i j).measurable.comp
      (((hXa s).prodMk ((hYa s).prodMk (hAa s))).prodMk (hHHa s)) :)
  have hKc : ∀ i j ω, Continuous
      (fun s => fderiv ℝ F (U s ω) (EuclideanSpace.single i 1) * HU i j s ω) :=
    fun i j ω => ((hKf i j).comp (((hXc ω).prodMk ((hYc ω).prodMk (hAc ω))).prodMk (hHH ω)) :)
  choose K hK using fun (i : Fin (d + d + 1)) (j : Fin d) =>
    exists_hasBrownianItoIntegral hW x₀ j (hKm i j) (hKc i j)
  have hito := ito_formula hW x₀ hUm hUc hUa hHm hHc hJ hbm hbc hUeq hF hK t
  have hKb : ∀ i j, ∃ C, ∀ s ω,
      |fderiv ℝ F (U s ω) (EuclideanSpace.single i 1) * HU i j s ω| ≤ C := fun i j => by
    obtain ⟨C, hC⟩ := hFb i j
    exact ⟨C, fun s ω => hC s ω (A s ω) (hA0 s ω)⟩
  have hKi : ∀ i j, Integrable (K i j t) P ∧ ∫ ω, K i j t ω ∂P = 0 := fun i j => by
    obtain ⟨C, hC⟩ := hKb i j
    obtain ⟨h1, -, h3⟩ := ito_integral_memLp_meanZero hW x₀ j (hKm i j) (hKc i j) hC (hK i j) t
    exact ⟨h1.integrable one_le_two, h3⟩
  refine ⟨fun ω => ∑ i, ∑ j, K i j t ω, ?_, ?_, ?_⟩
  · exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hKi i j).1
  · rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hKi i j).1]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (hKi i j).1]
    exact Finset.sum_eq_zero fun j _ => (hKi i j).2
  · filter_upwards [hito, hX0, hY0] with ω h hx0 hy0
    have hU0 : F (U 0 ω) = F (pack x0 y0 0) := by
      show F (pack (X 0 ω) (Y 0 ω) (A 0 ω)) = _
      rw [hx0, hy0]
      simp [A]
    show F (U t ω) = F (pack x0 y0 0) + (∑ i, ∑ j, K i j t ω) + _
    rw [h, hU0, add_assoc]
    congr 1
    have hφ : Continuous fun u : ℝ => U u.toNNReal ω := (hUc ω).comp continuous_real_toNNReal
    have hF1c : ∀ i, Continuous fun u : ℝ =>
        fderiv ℝ F (U u.toNNReal ω) (EuclideanSpace.single i 1) * bU i u.toNNReal ω :=
      fun i => ((hD1c.comp hφ).clm_apply continuous_const).mul
        ((hbc i ω).comp continuous_real_toNNReal)
    have hF2c : ∀ i i' j, Continuous fun u : ℝ =>
        fderiv ℝ (fderiv ℝ F) (U u.toNNReal ω) (EuclideanSpace.single i 1)
          (EuclideanSpace.single i' 1) * HU i j u.toNNReal ω * HU i' j u.toNNReal ω :=
      fun i i' j => ((((hD2c.comp hφ).clm_apply continuous_const).clm_apply
        continuous_const).mul ((hHc i j ω).comp continuous_real_toNNReal)).mul
        ((hHc i' j ω).comp continuous_real_toNNReal)
    have E1 : (∑ i, ∫ u in (0 : ℝ)..t.val,
        fderiv ℝ F (U u.toNNReal ω) (EuclideanSpace.single i 1) * bU i u.toNNReal ω) =
        ∫ u in (0 : ℝ)..t.val, ∑ i,
          fderiv ℝ F (U u.toNNReal ω) (EuclideanSpace.single i 1) * bU i u.toNNReal ω :=
      (intervalIntegral.integral_finsetSum fun i _ => (hF1c i).intervalIntegrable _ _).symm
    have E2 : (∑ i, ∑ i', ∑ j, ∫ u in (0 : ℝ)..t.val,
        fderiv ℝ (fderiv ℝ F) (U u.toNNReal ω) (EuclideanSpace.single i 1)
          (EuclideanSpace.single i' 1) * HU i j u.toNNReal ω * HU i' j u.toNNReal ω) =
        ∫ u in (0 : ℝ)..t.val, ∑ i, ∑ i', ∑ j,
        fderiv ℝ (fderiv ℝ F) (U u.toNNReal ω) (EuclideanSpace.single i 1)
          (EuclideanSpace.single i' 1) * HU i j u.toNNReal ω * HU i' j u.toNNReal ω := by
      rw [intervalIntegral.integral_finsetSum fun i _ =>
        (continuous_finsetSum _ fun i' _ => continuous_finsetSum _ fun j _ =>
          hF2c i i' j).intervalIntegrable _ _]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_finsetSum fun i' _ =>
        (continuous_finsetSum _ fun j _ => hF2c i i' j).intervalIntegrable _ _]
      refine Finset.sum_congr rfl fun i' _ => ?_
      rw [intervalIntegral.integral_finsetSum fun j _ => (hF2c i i' j).intervalIntegrable _ _]
    have hI1 := (continuous_finsetSum Finset.univ fun i _ => hF1c i).intervalIntegrable
      (μ := volume) 0 t.val
    have hI2 : IntervalIntegrable (fun u : ℝ => (1 / 2 : ℝ) * ∑ i, ∑ i', ∑ j,
        fderiv ℝ (fderiv ℝ F) (U u.toNNReal ω) (EuclideanSpace.single i 1)
          (EuclideanSpace.single i' 1) * HU i j u.toNNReal ω * HU i' j u.toNNReal ω)
        volume 0 t.val :=
      (continuous_const.mul (continuous_finsetSum Finset.univ fun i _ =>
        continuous_finsetSum Finset.univ fun i' _ => continuous_finsetSum Finset.univ
          fun j _ => hF2c i i' j)).intervalIntegrable _ _
    rw [E1, E2, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hI1 hI2]
    refine intervalIntegral.integral_congr fun u _ => ?_
    exact driftGen_coords F _ _ _ _ _ _ _ _


end M10c4


section M10c5
/-! M10c-5: expectation bound for `Gf r` along `(X, Y, A)`, `X` the SDE solution, `Y` a general
Ito process with globally bounded coefficients, clock rate `kapX` (penalising only `X`). -/

end M10c5


section M10c6
/-! M10c-6: pathwise error of the truncated Euler scheme: on `[0, T]` the coefficient errors
`s₁(Y_u) - H_u`, `b₁(Y_u) - b_u` are `O(osc_w(h) + h)` (lag start `a = y`). -/

theorem euc_norm_le_sum' {ι : Type*} [Fintype ι] (v : EuclideanSpace ℝ ι) :
    ‖v‖ ≤ ∑ k, |v k| := by
  rw [EuclideanSpace.norm_eq]
  calc √(∑ k, ‖v k‖ ^ 2) ≤ √((∑ k, |v k|) ^ 2) := by
        apply Real.sqrt_le_sqrt
        simp only [Real.norm_eq_abs]
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun k _ => abs_nonneg _
    _ = ∑ k, |v k| := Real.sqrt_sq (Finset.sum_nonneg fun k _ => abs_nonneg _)

variable {s₁ : SDEState d → SDEDiffusion d} {b₁ : SDEState d → SDEState d} {h : ℝ}
  {w : ℝ≥0 → SDEState d}

end M10c6

end ItoLib

end FlatM_G
-- ===== H =====
section FlatM_H
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators
set_option autoImplicit false

namespace ItoLib
open EthierKurtz
variable {Ω : Type*} {d : ℕ}

section M10c7
/-! M10c-7: the Euler scheme's coefficient error `‖s₁(Y_u) - H_u‖`, `‖b₁(Y_u) - b_u‖` is
`≤ 2 L K` with `K = d (3 d S δ + 2 S h)` (`δ` = oscillation of `w` over gaps `≤ h` on `[0, T]`). -/

variable {s₁ : SDEState d → SDEDiffusion d} {b₁ : SDEState d → SDEState d} {h : ℝ}
  {w : ℝ≥0 → SDEState d}

end M10c7

section M10c8
/-! M10c-8: the coupled expectation bound `lintegral_Gf_le` with `Y` the truncated Euler scheme
driven by `W` (lag start `a = y = x₀`), `s₁ = σ₀`, `b₁ = b₀` on `B̄_{R+3}`. -/

variable {s₁ : SDEState d → SDEDiffusion d} {b₁ : SDEState d → SDEState d} {h : ℝ}

end M10c8

section M10c9
/-! M10c-9: `E ∫₀ᵗ eulerErr → 0` along any mesh sequence `hₙ → 0` (globally Lipschitz,
bounded truncated coefficients). -/

variable {s₁ : SDEState d → SDEDiffusion d} {b₁ : SDEState d → SDEState d}

end M10c9

section M10c10
/-! M10c-10: the truncated Euler scheme converges to the SDE solution in probability on the
event that `X` stays in `B̄_R` (truncation radius `≥ R + 3`). -/

variable {s₁ : SDEState d → SDEDiffusion d} {b₁ : SDEState d → SDEState d}

end M10c10

end ItoLib

end FlatM_H
-- ===== I =====
section FlatM_I
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators
set_option autoImplicit false

namespace ItoLib
open EthierKurtz
variable {Ω : Type*} {d : ℕ}

section M10d1
/-! M10d-1 (b5 groundwork): the cell noise `ζ_j = (1/h) ∫₀ʰ (W(s+h) - W(s+u)) du`: measurable for
the future-increment σ-algebra (so independent of the completed past), mean zero, `E ζ² ≤ h/2`. -/

end M10d1

section M10d2
/-! M10d-2: one cell of the L² stability estimate: for completed-past-measurable `D` (L²) and
bounded `A, B`, `E‖D + N‖² ≤ E‖D‖² + 2 d h E(‖A‖² + ‖B‖²)` with the cell noise
`N_i = Σⱼ (A_ij ξ_j + B_ij ζ_j)`. -/

end M10d2

end ItoLib

end FlatM_I
-- ===== J =====
section FlatM_J
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators
set_option autoImplicit false

namespace ItoLib
open EthierKurtz
variable {Ω : Type*} {d : ℕ}

section M10d3
/-! M10d-3 (b5): one full cell of the Euler scheme in cell-noise form, and L² of the grid values. -/

variable {s₁ : SDEState d → SDEDiffusion d} {b₁ : SDEState d → SDEState d}

theorem coord_abs_le_state (x : SDEState d) (i : Fin d) : |x i| ≤ ‖x‖ := by
  have := PiLp.norm_apply_le x i; rwa [Real.norm_eq_abs] at this

end M10d3

end ItoLib

end FlatM_J
-- ===== K =====
section FlatM_K
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators
set_option autoImplicit false

namespace ItoLib
open EthierKurtz
variable {Ω : Type*} {d : ℕ}

section M10e1
/-! M10e-1 (b6 groundwork): the scheme as a deterministic recursion `zrec` driven by the cell
noises `(ξ_l, ζ_l)`; restart identity `Z_{m+k} = zrec_k(Z_{m-1}, Z_m; noises of cells m, m+1, ...)`;
the noises after cell `m` are measurable for the future-increment σ-algebra. -/

variable (s₁ : SDEState d → SDEDiffusion d) (b₁ : SDEState d → SDEState d) (h : ℝ)

variable {s₁ b₁ h}

end M10e1

section M10e2
/-! M10e-2 (b6): restart at a grid time. Independence of the past pair `(Z_{m-1}, Z_m)` and the
future noises gives `E f(Z_{m+k}) = E[ E' f(zrec_k(Z_{m-1}, Z_m; noises after m)) ]`. -/

variable {s₁ : SDEState d → SDEDiffusion d} {b₁ : SDEState d → SDEState d}

end M10e2

end ItoLib

end FlatM_K
-- ===== L =====
section FlatM_L
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators
set_option autoImplicit false

namespace ItoLib
open EthierKurtz
variable {Ω : Type*} {d : ℕ}

section M10e3
/-! M10e-3 (b6): time homogeneity. The restarted Brownian motion is standard; the noises after
cell `m` are the noises of the restarted motion; any two standard Brownian motions have the same
finite-dimensional laws. -/

variable [MeasurableSpace Ω] {P : Measure Ω}

end M10e3

section M10e4
/-! M10e-4 (b6 DONE): restart in law at a grid time: `E f(Z_{m+k}) = E G(Z_{m-1}, Z_m)` with
`G(a, y) = E f(Z_k from (a, y))`. -/

variable [MeasurableSpace Ω] {P : Measure Ω}
variable {s₁ : SDEState d → SDEDiffusion d} {b₁ : SDEState d → SDEState d}

end M10e4

end ItoLib

end FlatM_L
-- ===== CB =====
section FlatM_CB
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators
set_option autoImplicit false

namespace ItoLib

/-! CB (CORE route C2, s22): Cameron-Martin shift formula for centered Gaussians, one-dimensional
and for finite independent families (`Measure.pi`). -/

end ItoLib

end FlatM_CB
-- ===== CC =====
section FlatM_CC
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators
set_option autoImplicit false

namespace ItoLib
open EthierKurtz
variable {Ω : Type*} {d : ℕ}

section C2b
/-! CORE route C2b (s23): one-cell Cameron-Martin for the cell noise `(ξ, ζ)` with a constant shift:
weighting by `cmwPi h u ξ` and shifting `(ξ, ζ) ↦ (ξ + u, ζ + u/2)` preserves the law.
Route: dyadic increments are i.i.d. `N(0, h/2^n)` (`dInc_law`), the dyadic approximation of the
noise is a linear function `psiN` of them (`apx_eq_psiN`), finite-dimensional Cameron-Martin
(`gauss_pi_shift`) at each level, then the limit `n → ∞`. -/

end C2b

end ItoLib

end FlatM_CC
-- ===== CD =====
section FlatM_CD
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators
set_option autoImplicit false

namespace ItoLib
open EthierKurtz
variable {Ω : Type*} {d : ℕ}

section C3
/-! CORE route C3 (s23): adapted discrete Girsanov over the cells. The first `k` cell noises have
law `ν_k = ν_{k-1} ⊗ ν_1` (independence of the past and time homogeneity); shifting cell `l` by
`(u_l, u_l/2)` with `u_l` a measurable function of the earlier noises and weighting by
`∏ cmwPi h u_l ξ_l` preserves `ν_k` (`girsanov_cells`). -/

variable [MeasurableSpace Ω] {P : Measure Ω}

end C3

end ItoLib

end FlatM_CD
-- ===== CE =====
section FlatM_CE
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators
set_option autoImplicit false

namespace ItoLib
open EthierKurtz
variable {d : ℕ}

section C4a
/-! CORE route C4a (s23): the steered coupling, deterministic part. Two copies of the scheme are run
on one noise sequence; the second copy uses the shifted noise `n + (u, u/2)` with the adapted
steering `u_l = J(Ŷ pair)((X_l - Ŷ_l)/(m - l))`. The shift adds `avgApply p u` to a step
(`zstep_shift`), so with a right inverse `J` of `avgApply` the step adds `(X_l - Ŷ_l)/(m - l)`
(`cstep_steer`). The steered copy is the plain scheme driven by `shV (steerN ..)` (`shV_crec`). -/

variable (s₁ : SDEState d → SDEDiffusion d) (b₁ : SDEState d → SDEState d) (h : ℝ)

variable (J : SDEState d × SDEState d → SDEState d → (Fin d → ℝ)) (m : ℕ)

variable {s₁ b₁ h J m}

end C4a

end ItoLib

end FlatM_CE
-- ===== CF =====
section FlatM_CF
open Filter Set
open scoped BigOperators
set_option autoImplicit false

namespace ItoLib

/-! CORE route C4b (s23): the steered second-moment recursion. If
`e_{k+1} ≤ (1 - 1/(m-k))² e_k + c h (e_k + e_{k-1})` (with `e_{-1}` given by `e' 0`), then
`e_k ≤ G ((m-k)/m)² (1 + 13 c h)^k` for `k < m`. Key fact: `(j+1)² + (j+2)² ≤ 13 j²` for `j ≥ 1`. -/

end ItoLib

end FlatM_CF
-- ===== CG =====
section FlatM_CG
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators
set_option autoImplicit false

namespace ItoLib
open EthierKurtz
variable {Ω : Type*} {d : ℕ}

section C4c
/-! CORE route C4c (s24): the steered coupling driven by a Brownian motion. Past-measurability of
the coupled chain, the one-step identity `D_{k+1} = (1 - 1/(m-k)) D_k + h/2 Δb + cellNoise`,
and the second-moment step feeding `steer_rec` (CF.lean). -/

variable {s₁ : SDEState d → SDEDiffusion d} {b₁ : SDEState d → SDEState d}
  {J : SDEState d × SDEState d → SDEState d → (Fin d → ℝ)} {m : ℕ}

end C4c

end ItoLib

end FlatM_CG
-- ===== CH =====
section FlatM_CH
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators
set_option autoImplicit false

namespace ItoLib
variable {Ω : Type*}

section C4d
/-! CORE route C4d (s24): lower bound of a weighted event by the relative entropy, with no second
moment of the Girsanov martingale. If `f > 0`, `E f ≤ 1` and `E[-log f] ≤ K`, then
`E[1_E f] ≥ e^{-a} (P E - (K+1)/a)` (Markov on `-log f + f ≥ (-log f)⁺`). -/

end C4d

section C4d2
/-! C4d (s25): the relative entropy of the steering weight. -/
open EthierKurtz

variable {d : ℕ} {s₁ : SDEState d → SDEDiffusion d} {b₁ : SDEState d → SDEState d}
  {J : SDEState d × SDEState d → SDEState d → (Fin d → ℝ)} {m : ℕ}

end C4d2

end ItoLib

end FlatM_CH
-- ===== CI =====
section FlatM_CI
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators RealInnerProductSpace
set_option autoImplicit false

namespace ItoLib

section C5a
/-! CORE route C5a (s25): Kolmogorov's maximal inequality in the abstract form needed for the
exit estimate of the Euler chain. The only probabilistic input is the orthogonality of the
"stopped" value `1_{F_k} M_k` to the remaining increment `M_m - M_k`. -/

variable {Ω : Type*} {d : ℕ}

end C5a

end ItoLib

end FlatM_CI
-- ===== CK =====
section FlatM_CK
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators InnerProductSpace
set_option autoImplicit false

namespace ItoLib
open EthierKurtz
variable {Ω : Type*} {d : ℕ}

section C5c
/-! CORE route C5c (s26): exit estimate for the Euler chain with bounded coefficients.
`Z_k = Z_0 + M_k + D_k` with `M` the martingale part (orthogonal cell increments) and `D` the
drift part (`‖D_k‖ ≤ k h S`); Kolmogorov's maximal inequality on `M` gives
`(δ/2)^2 P(∃ k ≤ m, ‖Z_k - Z_0‖ ≥ δ) ≤ 16 d S^2 m h` once `m h S ≤ δ/2`. -/

variable {s₁ : SDEState d → SDEDiffusion d} {b₁ : SDEState d → SDEState d}

end C5c
end ItoLib

end FlatM_CK
-- ===== CL =====
section FlatM_CL
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators
set_option autoImplicit false

namespace ItoLib
open EthierKurtz

section C5d
/-! CORE route C5d (s26): a global, measurable, bounded right inverse of `avgApply` for diffusions
of the form `s x (i, j) = a i x * Γ j i` (the Kolmogorov diffusion read through a projection),
when `Γ` is invertible and `|a i x + a i y| ≥ κ > 0`. -/

variable {d : ℕ}

end C5d
end ItoLib

end FlatM_CL
-- ===== M =====
section FlatM_M
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators
set_option autoImplicit false

namespace ItoLib
open EthierKurtz
variable {Ω : Type*} {d : ℕ}

section M10f1
/-! M10f-1 (b7 groundwork): the restart function `G_k(a, y) = E f(Z_k from (a, y))` is Lipschitz
in the initial pair for Lipschitz `f`, uniformly in the mesh (via `euler_stab_exp`). -/

variable [MeasurableSpace Ω] {P : Measure Ω}
variable {s₁ : SDEState d → SDEDiffusion d} {b₁ : SDEState d → SDEState d}

end M10f1

end ItoLib

end FlatM_M
-- ===== N =====
section FlatM_N
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators
set_option autoImplicit false

namespace ItoLib
open EthierKurtz
variable {Ω : Type*} {d : ℕ}

section M10f2
/-! M10f-2 (b7): uniform smallness of Euler cell increments, and the exit probability
`P(path leaves B̄_R before T) → 0`. -/

variable {s₁ : SDEState d → SDEDiffusion d} {b₁ : SDEState d → SDEState d}
  {w : ℝ≥0 → SDEState d}

variable [MeasurableSpace Ω]

end M10f2

section M10f3
/-! M10f-3 (b7): the Euler scheme approximates `X_T` in law, up to the exit probability. -/

variable {s₁ : SDEState d → SDEDiffusion d} {b₁ : SDEState d → SDEState d}

variable [MeasurableSpace Ω] {P : Measure Ω}

end M10f3

section M10f4
/-! M10f-4 (b7): the real-analysis wrap-up of the Chapman-Kolmogorov limit
(reverse Fatou in `n`, dominated convergence in `R`). -/

variable [MeasurableSpace Ω]

end M10f4

section M10f5
/-! M10f-5 (b7): the restart function `eulerG`, its bound and uniform Lipschitz property, and the
approximation `eulerG(y, y) ≈ E f(X^y_t)` up to the exit probability. -/

variable [MeasurableSpace Ω]

variable {P : Measure Ω} {s₁ : SDEState d → SDEDiffusion d} {b₁ : SDEState d → SDEState d}

end M10f5

section M10f6
/-! M10f-6 (b7 DONE): Chapman-Kolmogorov in integrated form for bounded Lipschitz test functions,
with a measurable version `g` of `y ↦ E f(X^y_t)`. -/

variable [MeasurableSpace Ω] {P : Measure Ω}

end M10f6

end ItoLib

end FlatM_N
-- ===== O =====
section FlatM_O
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators
set_option autoImplicit false

namespace ItoLib
open EthierKurtz
variable {Ω : Type*} {d : ℕ}

section M10g
/-! M10g: from integrated Chapman-Kolmogorov identities for thickened indicators (bounded
Lipschitz test functions) to a Markov kernel and set-wise Chapman-Kolmogorov. -/

variable [MeasurableSpace Ω] {P : Measure Ω}

end M10g

end ItoLib

end FlatM_O
-- ===== P =====
section FlatM_P
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators
set_option autoImplicit false

namespace ItoLib
open EthierKurtz

section M10h
/-! M10h (b9/b11): local Lipschitz on compact sets, coordinate clamps, truncation families,
and the Kolmogorov coefficients. -/

/-- Local Lipschitz on `s` gives a Lipschitz bound on every compact `K ⊆ s`. -/
theorem lipOn_of_locLip_compact {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    {s K : Set α} {f : α → β} (hf : LocallyLipschitzOn s f) (hK : IsCompact K) (hKs : K ⊆ s) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ K, ∀ y ∈ K, dist (f x) (f y) ≤ L * dist x y := by
  classical
  have hloc : ∀ x : K, ∃ r > (0 : ℝ), ∃ L : ℝ≥0, LipschitzOnWith L f (Metric.ball (x : α) r ∩ s) := by
    intro x
    obtain ⟨L, t, ht, hL⟩ := hf (hKs x.2)
    obtain ⟨r, hr, hrt⟩ := Metric.mem_nhdsWithin_iff.1 ht
    exact ⟨r, hr, L, hL.mono hrt⟩
  choose r hr L hL using hloc
  have hcov : K ⊆ ⋃ x : K, Metric.ball (x : α) (r x / 2) := fun y hy =>
    Set.mem_iUnion.2 ⟨⟨y, hy⟩, Metric.mem_ball_self (half_pos (hr _))⟩
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover _ (fun _ => Metric.isOpen_ball) hcov
  -- bound on `f` over `K`
  have hbdd : Bornology.IsBounded (f '' K) :=
    (hK.image_of_continuousOn (hf.continuousOn.mono hKs)).isBounded
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.1 hbdd
  by_cases hTn : T.Nonempty
  · set δ : ℝ := T.inf' hTn (fun x => r x / 2) with hδ
    have hδpos : 0 < δ := by
      rw [hδ, Finset.lt_inf'_iff]; exact fun x _ => half_pos (hr x)
    set Lm : ℝ≥0 := T.sup L
    refine ⟨Lm + max C 0 / δ, by positivity, fun x hx y hy => ?_⟩
    by_cases hxy : dist x y < δ
    · obtain ⟨z, hzT, hxz⟩ : ∃ z ∈ T, x ∈ Metric.ball (z : α) (r z / 2) := by
        have := hT hx; simp only [Set.mem_iUnion] at this
        obtain ⟨z, hz, h⟩ := this; exact ⟨z, hz, h⟩
      have hδz : δ ≤ r z / 2 := Finset.inf'_le _ hzT
      have hx' : x ∈ Metric.ball (z : α) (r z) ∩ s :=
        ⟨Metric.ball_subset_ball (by linarith [hr z]) hxz, hKs hx⟩
      have hy' : y ∈ Metric.ball (z : α) (r z) ∩ s := by
        refine ⟨?_, hKs hy⟩
        rw [Metric.mem_ball] at hxz ⊢
        calc dist y z ≤ dist y x + dist x z := dist_triangle _ _ _
          _ < δ + r z / 2 := by rw [dist_comm]; exact add_lt_add hxy hxz
          _ ≤ r z := by linarith
      have h1 := (hL z).dist_le_mul x hx' y hy'
      have h2 : (L z : ℝ) ≤ Lm := by exact_mod_cast Finset.le_sup (f := L) hzT
      have h3 : 0 ≤ max C 0 / δ * dist x y := by positivity
      have h4 := mul_le_mul_of_nonneg_right h2 (dist_nonneg (x := x) (y := y))
      linarith
    · replace hxy := not_lt.1 hxy
      have h1 : dist (f x) (f y) ≤ max C 0 :=
        (hC ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩).trans (le_max_left _ _)
      have h2 : max C 0 ≤ max C 0 / δ * dist x y := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδpos]
        exact mul_le_mul_of_nonneg_left hxy (le_max_right _ _)
      have h3 : 0 ≤ (Lm : ℝ) * dist x y := by positivity
      linarith
  · have hK0 : K = ∅ := by
      rw [Finset.not_nonempty_iff_eq_empty] at hTn
      subst hTn; simpa using hT
    exact ⟨0, le_rfl, fun x hx => by simp [hK0] at hx⟩

variable {d : ℕ}

/-- Coordinatewise 1-Lipschitz maps are 1-Lipschitz in the Euclidean norm. -/
theorem norm_sub_le_of_coord {x y x' y' : SDEState d} (h : ∀ i, |x' i - y' i| ≤ |x i - y i|) :
    ‖x' - y'‖ ≤ ‖x - y‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  simp only [PiLp.sub_apply, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2

theorem clamp1_lip (M a b : ℝ) : |max (-M) (min M a) - max (-M) (min M b)| ≤ |a - b| := by
  rw [abs_le]
  have h1 := le_abs_self (a - b); have h2 := neg_abs_le (a - b)
  simp only [max_def, min_def]
  split_ifs <;> constructor <;> linarith

/-- Coordinate clamp to the box `[-M, M]^d`. -/
noncomputable def clampM (M : ℝ) (x : SDEState d) : SDEState d :=
  WithLp.toLp 2 (fun i => max (-M) (min M (x i)))

theorem clampM_apply (M : ℝ) (x : SDEState d) (i : Fin d) :
    clampM M x i = max (-M) (min M (x i)) := rfl

theorem clampM_lip (M : ℝ) (x y : SDEState d) : ‖clampM M x - clampM M y‖ ≤ ‖x - y‖ :=
  norm_sub_le_of_coord fun i => by rw [clampM_apply, clampM_apply]; exact clamp1_lip _ _ _

theorem clampM_abs_le {M : ℝ} (hM : 0 ≤ M) (x : SDEState d) (i : Fin d) : |clampM M x i| ≤ M := by
  rw [clampM_apply, abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

theorem clampM_eq {M : ℝ} {x : SDEState d} (hx : ‖x‖ ≤ M) : clampM M x = x := by
  ext i
  rw [clampM_apply]
  have := (coord_abs_le_state x i).trans hx
  rw [abs_le] at this
  rw [min_eq_right this.2, max_eq_right this.1]

theorem norm_le_card_mul {M : ℝ} {x : SDEState d} (hx : ∀ i, |x i| ≤ M) : ‖x‖ ≤ d * M := by
  calc ‖x‖ ≤ ∑ i, |x i| := euc_norm_le_sum' x
    _ ≤ ∑ _i : Fin d, M := Finset.sum_le_sum fun i _ => hx i
    _ = d * M := by simp

/-- b9: a truncation family for coordinate functions that are Lipschitz on every box. -/
theorem trunc_family {ι : Type*} [Fintype ι] (φ : ι → SDEState d → ℝ)
    (hL : ∀ M : ℝ, 0 ≤ M → ∃ L, 0 ≤ L ∧ ∀ k x y, (∀ i, |x i| ≤ M) → (∀ i, |y i| ≤ M) →
      |φ k x - φ k y| ≤ L * ‖x - y‖) :
    ∃ (s₁ : ℕ → SDEState d → EuclideanSpace ℝ ι) (S L : ℕ → ℝ), (∀ R, Continuous (s₁ R)) ∧
      (∀ R, 0 ≤ L R) ∧ (∀ R x, ‖s₁ R x‖ ≤ S R) ∧
      (∀ R x y, ‖s₁ R x - s₁ R y‖ ≤ L R * ‖x - y‖) ∧
      (∀ (R : ℕ) (x : SDEState d), ‖x‖ ≤ (R : ℝ) + 3 → s₁ R x = WithLp.toLp 2 (fun k => φ k x)) := by
  classical
  choose Lb hLb0 hLb using fun R : ℕ => hL ((R : ℝ) + 3) (by positivity)
  set s₁ : ℕ → SDEState d → EuclideanSpace ℝ ι :=
    fun R x => WithLp.toLp 2 (fun k => φ k (clampM ((R : ℝ) + 3) x)) with hs₁
  have hM : ∀ R : ℕ, (0 : ℝ) ≤ (R : ℝ) + 3 := fun R => by positivity
  have hlip : ∀ R x y, ‖s₁ R x - s₁ R y‖ ≤ (Fintype.card ι * Lb R) * ‖x - y‖ := by
    intro R x y
    calc ‖s₁ R x - s₁ R y‖ ≤ ∑ k, |(s₁ R x - s₁ R y) k| := euc_norm_le_sum' _
      _ ≤ ∑ _k : ι, Lb R * ‖x - y‖ := by
          apply Finset.sum_le_sum; intro k _
          simp only [hs₁, PiLp.sub_apply]
          exact (hLb R k _ _ (clampM_abs_le (hM R) x) (clampM_abs_le (hM R) y)).trans
            (mul_le_mul_of_nonneg_left (clampM_lip _ _ _) (hLb0 R))
      _ = (Fintype.card ι * Lb R) * ‖x - y‖ := by simp [mul_assoc]
  refine ⟨s₁, fun R => ∑ k : ι, (|φ k (clampM ((R : ℝ) + 3) 0)| + Lb R * (2 * (d * ((R : ℝ) + 3)))),
    fun R => Fintype.card ι * Lb R, fun R => ?_, fun R => by have := hLb0 R; positivity,
    fun R x => ?_, hlip, fun R x hx => ?_⟩
  · exact LipschitzWith.continuous (K := ⟨Fintype.card ι * Lb R, by have := hLb0 R; positivity⟩)
      (LipschitzWith.of_dist_le_mul fun x y => by
        rw [dist_eq_norm, dist_eq_norm]; exact hlip R x y)
  · calc ‖s₁ R x‖ ≤ ∑ k, |s₁ R x k| := euc_norm_le_sum' _
      _ ≤ _ := by
          apply Finset.sum_le_sum; intro k _
          simp only [hs₁]
          set M : ℝ := (R : ℝ) + 3
          have hc := hLb R k _ _ (clampM_abs_le (hM R) x) (clampM_abs_le (hM R) 0)
          have hn : ‖clampM M x - clampM M 0‖ ≤ 2 * (d * M) := by
            calc ‖clampM M x - clampM M 0‖ ≤ ‖clampM M x‖ + ‖clampM M 0‖ := norm_sub_le _ _
              _ ≤ d * M + d * M := add_le_add (norm_le_card_mul (clampM_abs_le (hM R) x))
                  (norm_le_card_mul (clampM_abs_le (hM R) 0))
              _ = 2 * (d * M) := by ring
          have := mul_le_mul_of_nonneg_left hn (hLb0 R)
          have h3 := abs_sub_abs_le_abs_sub (φ k (clampM M x)) (φ k (clampM M 0))
          linarith
  · simp only [hs₁, clampM_eq hx]

end M10h

section M10i
open StochKolmogorov.Persist
variable {n : ℕ}

theorem posPart_apply' (x : SDEState n) (i : Fin n) : posPart x i = max (x i) 0 := rfl

theorem posPart_lip (x y : SDEState n) : ‖posPart x - posPart y‖ ≤ ‖x - y‖ :=
  norm_sub_le_of_coord fun i => by
    rw [posPart_apply', posPart_apply']; exact abs_max_sub_max_le_abs _ _ _

theorem posPart_mem_orthant (x : SDEState n) : posPart x ∈ orthant n := fun i => by
  rw [posPart_apply']; exact le_max_right _ _

theorem continuous_posPart : Continuous (posPart (n := n)) :=
  LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]; exact posPart_lip x y)

/-- A locally Lipschitz function on the orthant, read at `x⁺`, is Lipschitz and bounded on boxes. -/
theorem locLip_posPart_box {h : SDEState n → ℝ} (hh : LocallyLipschitzOn (orthant n) h)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ L G : ℝ, 0 ≤ L ∧ 0 ≤ G ∧ ∀ x y : SDEState n, (∀ i, |x i| ≤ M) → (∀ i, |y i| ≤ M) →
      |h (posPart x) - h (posPart y)| ≤ L * ‖x - y‖ ∧ |h (posPart x)| ≤ G := by
  set K : Set (SDEState n) := {y | ∀ i, 0 ≤ y i ∧ y i ≤ M} with hKdef
  have hKc : IsClosed K := by
    have : K = ⋂ i, ({y : SDEState n | 0 ≤ y i} ∩ {y | y i ≤ M}) := by
      ext y; simp [hKdef, forall_and]
    rw [this]
    exact isClosed_iInter fun i => (isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)).inter
      (isClosed_le (PiLp.continuous_apply 2 _ i) continuous_const)
  have hKb : Bornology.IsBounded K := (Metric.isBounded_closedBall (x := (0 : SDEState n))
      (r := n * M)).subset fun y hy => by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_le_card_mul fun i => by rw [abs_of_nonneg (hy i).1]; exact (hy i).2
  have hKo : K ⊆ orthant n := fun y hy i => (hy i).1
  obtain ⟨L, hL0, hL⟩ := lipOn_of_locLip_compact hh (Metric.isCompact_of_isClosed_isBounded hKc hKb) hKo
  have hpK : ∀ x : SDEState n, (∀ i, |x i| ≤ M) → posPart x ∈ K := fun x hx i => by
    rw [posPart_apply']
    exact ⟨le_max_right _ _, max_le ((le_abs_self _).trans (hx i)) hM⟩
  have h0 : ∀ i, |(0 : SDEState n) i| ≤ M := fun i => by simpa using hM
  refine ⟨L, L * (n * M) + |h (posPart 0)|, hL0, by positivity, fun x y hx hy => ⟨?_, ?_⟩⟩
  · have := hL _ (hpK x hx) _ (hpK y hy)
    rw [Real.dist_eq, dist_eq_norm] at this
    exact this.trans (mul_le_mul_of_nonneg_left (posPart_lip x y) hL0)
  · have h1 := hL _ (hpK x hx) _ (hpK 0 h0)
    rw [Real.dist_eq, dist_eq_norm] at h1
    have h2 : ‖posPart x - posPart (0 : SDEState n)‖ ≤ n * M := by
      calc ‖posPart x - posPart (0 : SDEState n)‖ ≤ ‖x - 0‖ := posPart_lip x 0
        _ = ‖x‖ := by rw [sub_zero]
        _ ≤ n * M := norm_le_card_mul hx
    have h3 := abs_sub_abs_le_abs_sub (h (posPart x)) (h (posPart 0))
    have h4 := mul_le_mul_of_nonneg_left h2 hL0
    linarith

/-- Products `x_i · h(x⁺) · c` are Lipschitz on boxes. -/
theorem prod_box_lip {h : SDEState n → ℝ} (hh : LocallyLipschitzOn (orthant n) h) (c : ℝ) (i : Fin n)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : SDEState n, (∀ i, |x i| ≤ M) → (∀ i, |y i| ≤ M) →
      |x i * h (posPart x) * c - y i * h (posPart y) * c| ≤ L * ‖x - y‖ := by
  obtain ⟨L, G, hL0, hG0, hLG⟩ := locLip_posPart_box hh hM
  refine ⟨|c| * (M * L + G), by positivity, fun x y hx hy => ?_⟩
  obtain ⟨h1, -⟩ := hLG x y hx hy
  obtain ⟨-, h2⟩ := hLG y x hy hx
  have hxy : |x i - y i| ≤ ‖x - y‖ := by
    have := coord_abs_le_state (x - y) i; rwa [PiLp.sub_apply] at this
  have e : x i * h (posPart x) * c - y i * h (posPart y) * c =
      c * (x i * (h (posPart x) - h (posPart y)) + h (posPart y) * (x i - y i)) := by ring
  rw [e, abs_mul, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg c)
  calc |x i * (h (posPart x) - h (posPart y)) + h (posPart y) * (x i - y i)|
      ≤ |x i| * |h (posPart x) - h (posPart y)| + |h (posPart y)| * |x i - y i| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ M * (L * ‖x - y‖) + G * ‖x - y‖ := by
        gcongr
        · exact hx i
    _ = (M * L + G) * ‖x - y‖ := by ring

/-- b11: the Kolmogorov coefficients are continuous and have truncation families as needed by
`markov_core`. -/
theorem kolm_trunc (C : Coeffs n)
    (hC : ∀ i, LocallyLipschitzOn (orthant n) (C.f i) ∧ LocallyLipschitzOn (orthant n) (C.g i)) :
    Continuous (fun x : SDEState n => diffusion C (0, x)) ∧
    Continuous (fun x : SDEState n => drift C (0, x)) ∧
    ∃ (s₁ : ℕ → SDEState n → SDEDiffusion n) (b₁ : ℕ → SDEState n → SDEState n) (S L : ℕ → ℝ),
      (∀ R, Continuous (s₁ R)) ∧ (∀ R, Continuous (b₁ R)) ∧ (∀ R, 0 ≤ L R) ∧
      (∀ R x, ‖s₁ R x‖ ≤ S R ∧ ‖b₁ R x‖ ≤ S R) ∧
      (∀ R x y, ‖s₁ R x - s₁ R y‖ ≤ L R * ‖x - y‖ ∧ ‖b₁ R x - b₁ R y‖ ≤ L R * ‖x - y‖) ∧
      (∀ (R : ℕ) (x : SDEState n), ‖x‖ ≤ (R : ℝ) + 3 →
        s₁ R x = diffusion C (0, x) ∧ b₁ R x = drift C (0, x)) := by
  have hgc : ∀ i, Continuous fun x : SDEState n => C.g i (posPart x) := fun i =>
    (hC i).2.continuousOn.comp_continuous continuous_posPart posPart_mem_orthant
  have hfc : ∀ i, Continuous fun x : SDEState n => C.f i (posPart x) := fun i =>
    (hC i).1.continuousOn.comp_continuous continuous_posPart posPart_mem_orthant
  refine ⟨(PiLp.continuous_toLp 2 _).comp (continuous_pi fun k =>
      (((PiLp.continuous_apply 2 _ k.1).mul (hgc k.1)).mul continuous_const)),
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k =>
      ((PiLp.continuous_apply 2 _ k).mul (hfc k))), ?_⟩
  -- the two coordinate families
  have hLs : ∀ M : ℝ, 0 ≤ M → ∃ L, 0 ≤ L ∧ ∀ (k : Fin n × Fin n) (x y : SDEState n),
      (∀ i, |x i| ≤ M) → (∀ i, |y i| ≤ M) →
      |x k.1 * C.g k.1 (posPart x) * C.Γ k.2 k.1 - y k.1 * C.g k.1 (posPart y) * C.Γ k.2 k.1|
        ≤ L * ‖x - y‖ := by
    intro M hM
    choose L hL0 hL using fun k : Fin n × Fin n => prod_box_lip (hC k.1).2 (C.Γ k.2 k.1) k.1 hM
    refine ⟨∑ k, L k, Finset.sum_nonneg fun k _ => hL0 k, fun k x y hx hy => ?_⟩
    exact (hL k x y hx hy).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun k _ => hL0 k) (Finset.mem_univ k)) (norm_nonneg _))
  have hLb : ∀ M : ℝ, 0 ≤ M → ∃ L, 0 ≤ L ∧ ∀ (k : Fin n) (x y : SDEState n),
      (∀ i, |x i| ≤ M) → (∀ i, |y i| ≤ M) →
      |x k * C.f k (posPart x) * 1 - y k * C.f k (posPart y) * 1| ≤ L * ‖x - y‖ := by
    intro M hM
    choose L hL0 hL using fun k : Fin n => prod_box_lip (hC k).1 1 k hM
    refine ⟨∑ k, L k, Finset.sum_nonneg fun k _ => hL0 k, fun k x y hx hy => ?_⟩
    exact (hL k x y hx hy).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun k _ => hL0 k) (Finset.mem_univ k)) (norm_nonneg _))
  obtain ⟨s₁, S1, L1, hs1c, hL1, hS1, hl1, he1⟩ := trunc_family _ hLs
  obtain ⟨b₁, S2, L2, hb1c, hL2, hS2, hl2, he2⟩ := trunc_family _ hLb
  refine ⟨s₁, b₁, fun R => max (S1 R) (S2 R), fun R => max (L1 R) (L2 R), hs1c, hb1c,
    fun R => (hL1 R).trans (le_max_left _ _), fun R x => ⟨(hS1 R x).trans (le_max_left _ _),
      (hS2 R x).trans (le_max_right _ _)⟩, fun R x y => ⟨(hl1 R x y).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)), (hl2 R x y).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩, fun R x hx => ⟨?_, ?_⟩⟩
  · rw [he1 R x hx]; rfl
  · rw [he2 R x hx]; simp only [mul_one]; rfl

end M10i

section M10j
open StochKolmogorov.Persist
variable {n : ℕ}

theorem orthant_isClosed : IsClosed (orthant n) := by
  have : orthant n = ⋂ i, {y : SDEState n | 0 ≤ y i} := by ext y; simp [orthant]
  rw [this]
  exact isClosed_iInter fun i => isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)

end M10j

end ItoLib

end FlatM_P
-- ===== CM =====
section FlatM_CM
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators
set_option autoImplicit false

namespace ItoLib
open EthierKurtz

section C5dK
/-! CORE route C5d, Kolmogorov instance (s26): the coefficients read through the box clamp
`boxP α β` (box `[α, β]^n` inside the open orthant) are globally Lipschitz and bounded, have the
form `s x (i, j) = aK i x * Γ j i`, and `|aK i x + aK i y| ≥ κ > 0` (Assumption 1.1 part 1). -/

variable {n : ℕ}








open StochKolmogorov.Persist




end C5dK
end ItoLib

end FlatM_CM
-- ===== CN =====
section FlatM_CN
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators InnerProductSpace
set_option autoImplicit false

namespace ItoLib
open EthierKurtz
variable {Ω : Type*} {d : ℕ}

section C5g
/-! CORE route, s27: (1) `Γ` is invertible under Assumption 1.1 part 1; (2) a generic discrete
martingale `gmart` built from bounded past-measurable cell coefficients: measurability, second
moment, orthogonality and the Kolmogorov maximal inequality (used for the tracking estimate of
the steered chain). -/

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → SDEState d} {h : ℝ≥0} {A B : ℕ → Ω → SDEDiffusion d}

end C5g
end ItoLib

end FlatM_CN
-- ===== QA =====
section FlatM_QA
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators
set_option autoImplicit false

namespace ItoLib
open EthierKurtz
variable {Ω : Type*} {d : ℕ}

section QA
/-! lemma_3_1 (aaf23e78) toolkit, part QA: continuous versions of Ito integrals.
Dyadic grid `gpt m l = l / 2^m`, the horizon-free step integral `stepM` (mesh `2^{-q}` on
`[0,q]`), its values at finer grid points, and a continuous-time maximal inequality for
differences of step integrals (via `gmart_max`). -/

end QA
end ItoLib

end FlatM_QA
-- ===== QB =====
section FlatM_QB
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators
set_option autoImplicit false

namespace ItoLib
open EthierKurtz
variable {Ω : Type*} {d : ℕ}

section QB
/-! lemma_3_1 toolkit, part QB: uniform `L²`-continuity of a bounded continuous integrand, and
the pathwise identification of `stepM q t` as the limit of `t`-grid Riemann sums whose
coefficients are the level-`q` left values (grid comparison, step 1). -/

end QB
end ItoLib

end FlatM_QB
-- ===== QC =====
section FlatM_QC
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators
set_option autoImplicit false

namespace ItoLib
open EthierKurtz
variable {Ω : Type*} {d : ℕ}

section QC
/-! lemma_3_1 toolkit, part QC: grid comparison in `L²` and `stepM q t → J t` in probability
for every fixed `t` (bounded continuous adapted integrand). -/

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → SDEState d}

end QC
end ItoLib

end FlatM_QC
-- ===== QD =====
section FlatM_QD
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators
set_option autoImplicit false

namespace ItoLib
open EthierKurtz
variable {Ω : Type*} {d : ℕ}

section QDan
/-! Pure analysis: a sequence of continuous functions with geometrically small successive
differences on growing intervals converges pointwise to a continuous limit. -/

end QDan

section QD

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → SDEState d}

end QD

end ItoLib

end FlatM_QD
-- ===== Q =====
section FlatM_Q
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators
set_option autoImplicit false

namespace ItoLib
open EthierKurtz

section M10k
/-! M10k (b10 calculus): the cubic negative part `φ(v) = (v⁻)³` (C², `v φ' = 3φ`, `v² φ'' = 6φ`)
and the orthant test function `Hf r u = e^{-a} χ_r(|x|²) Σ_k φ(x_k)`. -/

variable {d : ℕ}

end M10k

section M10l
/-! M10l (b10 drift): generator of `Hf r` inside the ball and its global bound. -/
variable {d : ℕ}

end M10l

section M10m
/-! M10m (b10 expectation): `E Hf_r(X_t) ≤ Hf_r(x₀) + B/M` along `(X, X, A)`. -/
variable {Ω : Type*} {d : ℕ}

end M10m

end ItoLib

end FlatM_Q
-- ===== R =====
section FlatM_R
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators
set_option autoImplicit false

namespace ItoLib
open EthierKurtz

section M10n
/-! M10n (b10 expectation and Markov step): `E Hf_r(X_t, A_t) ≤ Hf_r(x₀) + B/M`, and
`P{X stays in B̄_R on [0,t], ε < Φ(X_t)} ≤ (Hf_r(x₀) + B/M) / (e^{-ct} ε)`. -/
variable {Ω : Type*} {d : ℕ}

end M10n

end ItoLib

end FlatM_R
-- ===== S =====
section FlatM_S
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators
set_option autoImplicit false

namespace ItoLib
open EthierKurtz

section M10o
/-! M10o (b10 done): orthant invariance of the Kolmogorov solutions, and the Markov statement. -/
open StochKolmogorov.Persist
variable {n : ℕ}

end M10o

end ItoLib

end FlatM_S
-- ===== U =====
section FlatM_U
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators
set_option autoImplicit false

namespace ItoLib
open EthierKurtz

section M11a
/-! M11a (lemma_3_1 clause 2): pathwise uniqueness for all times at once, and for the Kolmogorov
system. -/


open StochKolmogorov.Persist

end M11a

section M11b
/-! M11b (lemma_3_1 clause 4a): `H < ∞`, i.e. `bracket35` is bounded above on the orthant. -/
open StochKolmogorov.Persist
variable {n : ℕ}

theorem l1_continuous : Continuous (l1 (n := n)) :=
  continuous_finset_sum _ fun i _ => (PiLp.continuous_apply 2 _ i).abs

theorem bracket35_continuousOn (C : Coeffs n) (c : SDEState n) (γb δ₀ : ℝ)
    (hc : c ∈ openOrthant n)
    (hC : ∀ i, LocallyLipschitzOn (orthant n) (C.f i) ∧ LocallyLipschitzOn (orthant n) (C.g i)) :
    ContinuousOn (bracket35 C c γb δ₀) (orthant n) := by
  have hf : ∀ i, ContinuousOn (C.f i) (orthant n) := fun i => (hC i).1.continuousOn
  have hg : ∀ i, ContinuousOn (C.g i) (orthant n) := fun i => (hC i).2.continuousOn
  have hx : ∀ i, Continuous fun x : SDEState n => x i := fun i => PiLp.continuous_apply 2 _ i
  have hden : ∀ x ∈ orthant n, 1 + ∑ i, c i * x i ≠ 0 := fun x hx' => by
    have : 0 ≤ ∑ i, c i * x i := Finset.sum_nonneg fun i _ => mul_nonneg (hc i).le (hx' i)
    linarith
  have hD : Continuous fun x : SDEState n => 1 + ∑ i, c i * x i :=
    continuous_const.add (continuous_finset_sum _ fun i _ => continuous_const.mul (hx i))
  unfold bracket35 cBracket
  refine ((((ContinuousOn.div ?_ hD.continuousOn hden).sub
    (ContinuousOn.div ?_ (hD.pow 2).continuousOn fun x hx' => pow_ne_zero 2 (hden x hx'))).add
      continuousOn_const).add (continuousOn_const.mul ?_)).add (continuousOn_const.mul ?_)
  · exact continuousOn_finset_sum _ fun i _ =>
      ((continuous_const.mul (hx i)).continuousOn).mul (hf i)
  · refine continuousOn_const.mul (continuousOn_finset_sum _ fun i _ =>
      continuousOn_finset_sum _ fun j _ => ?_)
    exact ((((continuous_const.mul continuous_const).mul (hx i)).mul (hx j)).continuousOn.mul
      (hg i)).mul (hg j)
  · exact continuousOn_finset_sum _ fun i _ =>
      (continuousOn_const.mul (hf i).abs).add ((hg i).pow 2)
  · exact continuousOn_finset_sum _ fun i _ => continuousOn_finset_sum _ fun j _ =>
      (((hg i).mul (hg j)).mul continuousOn_const).abs

theorem bracket35_bddAbove (C : Coeffs n) (c : SDEState n) (γb δ₀ : ℝ)
    (hA : Assumption11 C c γb) (hδ : IsDelta0 C γb δ₀) :
    BddAbove ((bracket35 C c γb δ₀) '' orthant n) := by
  obtain ⟨-, hC, hc, hγ, ε, hε, R, hR⟩ := hA
  obtain ⟨hδ0, hδγ, hδg⟩ := hδ
  set K : Set (SDEState n) := orthant n ∩ {x | l1 x ≤ R} with hK
  have hKc : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded
      ((orthant_isClosed).inter (isClosed_le l1_continuous continuous_const)) ?_
    refine (Metric.isBounded_closedBall (x := (0 : SDEState n)) (r := R)).subset fun x hx => ?_
    rw [mem_closedBall_zero_iff]
    exact (euc_norm_le_sum' x).trans hx.2
  obtain ⟨M1, hM1⟩ := hKc.bddAbove_image
    ((bracket35_continuousOn C c γb δ₀ hc hC).mono Set.inter_subset_left)
  refine ⟨max M1 0, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  by_cases hl : l1 x ≤ R
  · exact (hM1 ⟨x, ⟨hx, hl⟩, rfl⟩).trans (le_max_left _ _)
  · have h1 := hR x hx (not_le.1 hl).le
    have h2 := hδg x hx
    have hfa : 0 ≤ ∑ i, |C.f i x| := Finset.sum_nonneg fun i _ => abs_nonneg _
    have hs : ∑ i, (|C.f i x| + C.g i x ^ 2) = ∑ i, |C.f i x| + ∑ i, C.g i x ^ 2 :=
      Finset.sum_add_distrib
    have hs2 : ∑ i, (2 * |C.f i x| + C.g i x ^ 2) = 2 * ∑ i, |C.f i x| + ∑ i, C.g i x ^ 2 := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    have h3 : 2 * δ₀ * ∑ i, |C.f i x| ≤ γb * ∑ i, |C.f i x| :=
      mul_le_mul_of_nonneg_right (by linarith) hfa
    unfold bracket35
    rw [hs2]
    rw [hs] at h1
    refine le_trans ?_ (le_max_right _ _)
    linarith only [h1, h2, h3, hε]

end M11b

end ItoLib

end FlatM_U
-- ===== QE =====
section FlatM_QE
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators
set_option autoImplicit false

namespace ItoLib
open EthierKurtz

section QEneg
variable {Ω : Type*} [MeasurableSpace Ω]


end QEneg

section QEF












end QEF

section QEface
open StochKolmogorov.Persist
variable {n : ℕ}











end QEface

end ItoLib

end FlatM_QE
-- ===== QF =====
section FlatM_QF
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators
set_option autoImplicit false

namespace ItoLib
open EthierKurtz

section QFgen
/-! Generic test function `F(x,y,a) = e^{-a} G(y)` along `(X, Y, A)`. -/
variable {d : ℕ}

/-- The `y`-block of a packed vector, as a continuous linear map. -/
noncomputable def yOfL : SDEState (d + d + 1) →L[ℝ] SDEState d :=
  haveI : ContinuousSMul ℝ (SDEState (d + d + 1)) := IsBoundedSMul.continuousSMul
  haveI : ContinuousSMul ℝ (SDEState d) := IsBoundedSMul.continuousSMul
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (fun k => v (iyc k))
      map_add' := fun u v => by ext k; simp
      map_smul' := fun r v => by ext k; simp }

@[simp] theorem yOfL_apply (v : SDEState (d + d + 1)) (k : Fin d) : yOfL v k = v (iyc k) := rfl

theorem yOfL_pack (x y : SDEState d) (a : ℝ) : yOfL (pack x y a) = y := by
  ext k; simp











/-- Local version of `fderiv2_eq_of_line`. -/
theorem fderiv2_eq_of_line_loc {f : SDEState d → ℝ} (hf : ContDiff ℝ 2 f) (u v : SDEState d)
    {φ' : ℝ → ℝ} {c : ℝ}
    (h1 : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun r : ℝ => f (u + r • v)) (φ' s) s)
    (h2 : HasDerivAt φ' c 0) :
    fderiv ℝ (fderiv ℝ f) u v v = c := by
  have hdf : Differentiable ℝ f := hf.differentiable two_ne_zero
  have e : (fun r : ℝ => fderiv ℝ f (u + r • v) v) =ᶠ[𝓝 0] φ' :=
    h1.mono fun s hs => (line_hasDerivAt hdf u v s).unique hs
  exact (line_hasDerivAt2 hf u v).unique (h2.congr_of_eventuallyEq e)

theorem deriv_nonneg_of_mono {f : ℝ → ℝ} {f' x : ℝ} (hf : Monotone f) (h : HasDerivAt f f' x) :
    0 ≤ f' := by
  refine ge_of_tendsto (hasDerivAt_iff_tendsto_slope.1 h)
    (eventually_nhdsWithin_of_forall fun y hy => ?_)
  rw [slope_def_field]
  rcases lt_or_gt_of_ne hy with h1 | h1
  · exact div_nonneg_of_nonpos (by linarith [hf h1.le]) (by linarith)
  · exact div_nonneg (by linarith [hf h1.le]) (by linarith)

end QFgen

section QFsat
/-! The concave saturation `h_m(u) = ∫₀ᵘ (1 - st(s - m)) ds`. -/

noncomputable def hsat (m u : ℝ) : ℝ := ∫ s in (0 : ℝ)..u, (1 - Real.smoothTransition (s - m))

theorem hsat_integrand_continuous (m : ℝ) :
    Continuous fun s : ℝ => 1 - Real.smoothTransition (s - m) :=
  continuous_const.sub (Real.smoothTransition.continuous.comp (continuous_id.sub continuous_const))

theorem hsat_hasDerivAt (m u : ℝ) :
    HasDerivAt (hsat m) (1 - Real.smoothTransition (u - m)) u :=
  ((hsat_integrand_continuous m).integral_hasStrictDerivAt 0 u).hasDerivAt

theorem hsat_deriv (m : ℝ) : deriv (hsat m) = fun u => 1 - Real.smoothTransition (u - m) :=
  funext fun u => (hsat_hasDerivAt m u).deriv

theorem hsat_contDiff (m : ℝ) : ContDiff ℝ 2 (hsat m) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl]
  refine contDiff_succ_iff_deriv.2 ⟨fun u => (hsat_hasDerivAt m u).differentiableAt,
    fun h => by simp at h, ?_⟩
  rw [hsat_deriv]
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

theorem hsat_d2 (m u : ℝ) :
    HasDerivAt (fun v => 1 - Real.smoothTransition (v - m))
      (-(deriv Real.smoothTransition (u - m))) u := by
  have h : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (u - m)) (u - m) :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero |>.differentiableAt
      |>.hasDerivAt
  have h2 := (h.comp u ((hasDerivAt_id u).sub_const m)).const_sub 1
  simpa using h2

theorem hsat_d2_nonpos (m u : ℝ) : -(deriv Real.smoothTransition (u - m)) ≤ 0 := by
  have h : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (u - m)) (u - m) :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero |>.differentiableAt
      |>.hasDerivAt
  linarith [deriv_nonneg_of_mono Real.smoothTransition.monotone h]

theorem hsat_d1_mem (m u : ℝ) :
    0 ≤ 1 - Real.smoothTransition (u - m) ∧ 1 - Real.smoothTransition (u - m) ≤ 1 :=
  ⟨by linarith [Real.smoothTransition.le_one (u - m)],
    by linarith [Real.smoothTransition.nonneg (u - m)]⟩

theorem hsat_eq_self {m u : ℝ} (hm : 0 ≤ m) (hu : u ≤ m) : hsat m u = u := by
  unfold hsat
  rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun s hs => ?_]
  · simp
  · have : s ≤ m := by
      rcases Set.mem_uIcc.1 hs with h | h
      · linarith [h.2]
      · linarith [h.2]
    simp [Real.smoothTransition.zero_of_nonpos (by linarith : s - m ≤ 0)]

theorem hsat_const {m u : ℝ} (hu : m + 1 ≤ u) : hsat m u = hsat m (m + 1) := by
  unfold hsat
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun s : ℝ => 1 - Real.smoothTransition (s - m))
      MeasureTheory.volume a b := fun a b => (hsat_integrand_continuous m).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (m + 1)) (hi (m + 1) u)]
  have h0 : ∫ s in (m + 1)..u, (1 - Real.smoothTransition (s - m)) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => ?_]
    · simp
    · rw [Set.uIcc_of_le hu] at hs
      simp [Real.smoothTransition.one_of_one_le (by linarith [hs.1] : 1 ≤ s - m)]
  rw [h0, add_zero]

theorem hsat_nonneg (m : ℝ) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ hsat m u :=
  intervalIntegral.integral_nonneg hu fun s _ => (hsat_d1_mem m s).1

theorem hsat_le_self (m : ℝ) {u : ℝ} (hu : 0 ≤ u) : hsat m u ≤ u := by
  unfold hsat
  calc _ ≤ ∫ _s in (0 : ℝ)..u, (1 : ℝ) :=
        intervalIntegral.integral_mono_on hu ((hsat_integrand_continuous m).intervalIntegrable _ _)
          intervalIntegrable_const fun s _ => (hsat_d1_mem m s).2
    _ = u := by simp


end QFsat

section QFell
/-! The logarithm `ℓ = log(1 + cᵀy) - Σ pᵢ log yᵢ` of `V`, its line derivatives, and bounds. -/
variable {n : ℕ}
open StochKolmogorov.Persist

noncomputable def Sf (c y : SDEState n) : ℝ := 1 + ∑ i, c i * y i
noncomputable def ellf (c p y : SDEState n) : ℝ := Real.log (Sf c y) - ∑ i, p i * Real.log (y i)
noncomputable def ell1 (c p y w : SDEState n) : ℝ :=
  (∑ i, c i * w i) / Sf c y - ∑ i, p i * (w i / y i)
noncomputable def ell2 (c p y w : SDEState n) : ℝ :=
  -((∑ i, c i * w i) ^ 2 / Sf c y ^ 2) + ∑ i, p i * (w i ^ 2 / y i ^ 2)

theorem line_apply (y w : SDEState n) (r : ℝ) (i : Fin n) : (y + r • w) i = y i + r * w i := by
  simp

theorem Sf_line (c y w : SDEState n) (r : ℝ) :
    Sf c (y + r • w) = Sf c y + r * ∑ i, c i * w i := by
  simp only [Sf, line_apply, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [add_assoc]; congr 2
  exact Finset.sum_congr rfl fun i _ => by ring

theorem one_le_Sf {c y : SDEState n} (hc : c ∈ openOrthant n) (hy : y ∈ orthant n) :
    1 ≤ Sf c y := by
  unfold Sf
  have : 0 ≤ ∑ i, c i * y i := Finset.sum_nonneg fun i _ => mul_nonneg (hc i).le (hy i)
  linarith

theorem openOrthant_sub {y : SDEState n} (hy : y ∈ openOrthant n) : y ∈ orthant n :=
  fun i => (hy i).le

theorem openOrthant_isOpen : IsOpen (openOrthant n) := by
  have : openOrthant n = ⋂ i, {x : SDEState n | 0 < x i} := by ext x; simp [openOrthant]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i)

theorem ell_hasDerivAt {c p y w : SDEState n} {s : ℝ} (hS : 0 < Sf c (y + s • w))
    (hy : ∀ i, 0 < (y + s • w) i) :
    HasDerivAt (fun r : ℝ => ellf c p (y + r • w)) (ell1 c p (y + s • w) w) s := by
  have h1 : HasDerivAt (fun r : ℝ => Sf c (y + r • w)) (∑ i, c i * w i) s := by
    simp only [Sf_line]
    simpa using ((hasDerivAt_id s).mul_const (∑ i, c i * w i)).const_add (Sf c y)
  have h2 : ∀ i, HasDerivAt (fun r : ℝ => (y + r • w) i) (w i) s := fun i => by
    simp only [line_apply]
    simpa using ((hasDerivAt_id s).mul_const (w i)).const_add (y i)
  have h3 := (h1.log hS.ne').sub
    (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => ((h2 i).log (hy i).ne').const_mul (p i))
  exact h3

theorem ell1_hasDerivAt {c p y w : SDEState n} {s : ℝ} (hS : 0 < Sf c (y + s • w))
    (hy : ∀ i, 0 < (y + s • w) i) :
    HasDerivAt (fun r : ℝ => ell1 c p (y + r • w) w) (ell2 c p (y + s • w) w) s := by
  have h1 : HasDerivAt (fun r : ℝ => Sf c (y + r • w)) (∑ i, c i * w i) s := by
    simp only [Sf_line]
    simpa using ((hasDerivAt_id s).mul_const (∑ i, c i * w i)).const_add (Sf c y)
  have h2 : ∀ i, HasDerivAt (fun r : ℝ => (y + r • w) i) (w i) s := fun i => by
    simp only [line_apply]
    simpa using ((hasDerivAt_id s).mul_const (w i)).const_add (y i)
  have h3 := ((hasDerivAt_const s (∑ i, c i * w i)).div h1 hS.ne').sub
    (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => ((hasDerivAt_const s (w i)).div (h2 i) (hy i).ne').const_mul (p i))
  refine h3.congr_deriv ?_
  have e : ∀ i ∈ Finset.univ, p i * ((0 * (y + s • w) i - w i * w i) / (y + s • w) i ^ 2) =
      -(p i * (w i ^ 2 / (y + s • w) i ^ 2)) := fun i _ => by ring
  rw [Finset.sum_congr rfl e, Finset.sum_neg_distrib]
  unfold ell2; ring

/-- `log yᵢ ≤ log S - log cᵢ`. -/
theorem log_coord_le {c y : SDEState n} (hc : c ∈ openOrthant n) (hy : y ∈ openOrthant n)
    (i : Fin n) : Real.log (y i) ≤ Real.log (Sf c y) - Real.log (c i) := by
  have hS := one_le_Sf hc (openOrthant_sub hy)
  have hle : c i * y i ≤ Sf c y := by
    unfold Sf
    have := Finset.single_le_sum (f := fun j => c j * y j)
      (fun j _ => mul_nonneg (hc j).le (hy j).le) (Finset.mem_univ i)
    simp only at this; linarith
  have := Real.log_le_log (mul_pos (hc i) (hy i)) hle
  rw [Real.log_mul (hc i).ne' (hy i).ne'] at this
  linarith

/-- The constant `A = 2 Σ |pᵢ log cᵢ|`. -/
noncomputable def Acst (c p : SDEState n) : ℝ := 2 * ∑ i, |p i * Real.log (c i)|

theorem ellf_ge_S {c p y : SDEState n} (hc : c ∈ openOrthant n) (hy : y ∈ openOrthant n)
    (hp : ∀ i, 0 ≤ p i) :
    (1 - ∑ i, p i) * Real.log (Sf c y) - Acst c p ≤ ellf c p y := by
  have h1 : ∑ i, p i * Real.log (y i) ≤ ∑ i, p i * (Real.log (Sf c y) - Real.log (c i)) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (log_coord_le hc hy i) (hp i)
  have h2 : ∑ i, p i * (Real.log (Sf c y) - Real.log (c i)) =
      (∑ i, p i) * Real.log (Sf c y) - ∑ i, p i * Real.log (c i) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h3 : -(∑ i, p i * Real.log (c i)) ≤ Acst c p := by
    unfold Acst
    have := Finset.abs_sum_le_sum_abs (fun i => p i * Real.log (c i)) Finset.univ
    have h0 : 0 ≤ ∑ i, |p i * Real.log (c i)| := Finset.sum_nonneg fun i _ => abs_nonneg _
    linarith [neg_abs_le (∑ i, p i * Real.log (c i))]
  unfold ellf; linarith

theorem ellf_ge_coord {c p y : SDEState n} (hc : c ∈ openOrthant n) (hy : y ∈ openOrthant n)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i ≤ 1) (k : Fin n) :
    -(p k * Real.log (y k)) - Acst c p ≤ ellf c p y := by
  have hS0 : 0 ≤ Real.log (Sf c y) := Real.log_nonneg (one_le_Sf hc (openOrthant_sub hy))
  set q : Fin n → ℝ := fun i => p i * (Real.log (Sf c y) - Real.log (c i) - Real.log (y i))
  have hq : ∀ i, 0 ≤ q i := fun i =>
    mul_nonneg (hp i) (by linarith [log_coord_le hc hy i])
  have hqk : q k ≤ ∑ i, q i := Finset.single_le_sum (fun i _ => hq i) (Finset.mem_univ k)
  have hsum : ∑ i, q i = (∑ i, p i) * Real.log (Sf c y) - ∑ i, p i * Real.log (c i)
      - ∑ i, p i * Real.log (y i) := by
    simp only [q, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hA1 : |p k * Real.log (c k)| ≤ ∑ i, |p i * Real.log (c i)| :=
    Finset.single_le_sum (f := fun i => |p i * Real.log (c i)|) (fun i _ => abs_nonneg _)
      (Finset.mem_univ k)
  have hA2 : -(∑ i, p i * Real.log (c i)) ≤ ∑ i, |p i * Real.log (c i)| := by
    have := Finset.abs_sum_le_sum_abs (fun i => p i * Real.log (c i)) Finset.univ
    linarith [neg_abs_le (∑ i, p i * Real.log (c i))]
  have hk1 : p k * Real.log (c k) ≤ |p k * Real.log (c k)| := le_abs_self _
  have hpk : p k ≤ ∑ i, p i := Finset.single_le_sum (fun i _ => hp i) (Finset.mem_univ k)
  have hprod : 0 ≤ (1 - ∑ i, p i + p k) * Real.log (Sf c y) :=
    mul_nonneg (by linarith [hp k]) hS0
  have hqk' : q k = p k * (Real.log (Sf c y) - Real.log (c k) - Real.log (y k)) := rfl
  unfold ellf Acst
  linarith

theorem coord_le_Sf {c y : SDEState n} (hc : c ∈ openOrthant n) (hy : y ∈ orthant n) (i : Fin n) :
    c i * y i ≤ Sf c y := by
  unfold Sf
  have := Finset.single_le_sum (f := fun j => c j * y j)
    (fun j _ => mul_nonneg (hc j).le (hy j)) (Finset.mem_univ i)
  simp only at this; linarith

noncomputable def Uf (δ : ℝ) (c p y : SDEState n) : ℝ := Real.exp (δ * ellf c p y)
noncomputable def Lcst (δ m : ℝ) : ℝ := Real.log (m + 1) / δ
noncomputable def etaK (δ m : ℝ) (c p : SDEState n) (i : Fin n) : ℝ :=
  Real.exp (-(Lcst δ m + Acst c p) / p i)
noncomputable def RSK (δ m : ℝ) (c p : SDEState n) : ℝ :=
  Real.exp ((Lcst δ m + Acst c p) / (1 - ∑ i, p i))
def boxK (δ m : ℝ) (c p : SDEState n) : Set (SDEState n) :=
  {z | ∀ i, etaK δ m c p i ≤ z i ∧ z i ≤ RSK δ m c p / c i}

theorem boxK_sub (δ m : ℝ) (c p : SDEState n) : boxK δ m c p ⊆ openOrthant n :=
  fun z hz i => lt_of_lt_of_le (Real.exp_pos _) (hz i).1

theorem boxK_isClosed (δ m : ℝ) (c p : SDEState n) : IsClosed (boxK δ m c p) := by
  have : boxK δ m c p = ⋂ i, ({z : SDEState n | etaK δ m c p i ≤ z i} ∩
      {z : SDEState n | z i ≤ RSK δ m c p / c i}) := by
    ext z; simp [boxK]
  rw [this]
  exact isClosed_iInter fun i => (isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)).inter
    (isClosed_le (PiLp.continuous_apply 2 _ i) continuous_const)

theorem boxK_isCompact (δ m : ℝ) (c p : SDEState n) : IsCompact (boxK δ m c p) := by
  have : boxK δ m c p = (WithLp.toLp 2) ''
      (Set.univ.pi fun i => Set.Icc (etaK δ m c p i) (RSK δ m c p / c i)) := by
    ext z
    refine ⟨fun hz => ⟨WithLp.ofLp z, fun i _ => hz i, by simp⟩, ?_⟩
    rintro ⟨x, hx, rfl⟩ i
    exact hx i (Set.mem_univ i)
  rw [this]
  exact (isCompact_univ_pi fun i => isCompact_Icc).image (PiLp.continuous_toLp 2 _)

theorem U_big_of_out {δ m : ℝ} {c p z : SDEState n} (hδ : 0 < δ) (hm : 0 ≤ m)
    (hc : c ∈ openOrthant n) (hp : ∀ i, 0 < p i) (hp1 : ∑ i, p i < 1)
    (hz : z ∈ openOrthant n) (hout : z ∉ boxK δ m c p) : m + 1 ≤ Uf δ c p z := by
  have hp0 : ∀ i, 0 ≤ p i := fun i => (hp i).le
  have hL : Lcst δ m ≤ ellf c p z := by
    simp only [boxK, Set.mem_setOf_eq, not_forall, not_and_or, not_le] at hout
    obtain ⟨i, hi | hi⟩ := hout
    · have h1 := Real.log_lt_log (hz i) hi
      simp only [etaK, Real.log_exp] at h1
      have h2 : p i * Real.log (z i) < -(Lcst δ m + Acst c p) := by
        have := mul_lt_mul_of_pos_left h1 (hp i)
        rwa [mul_div_cancel₀ _ (hp i).ne'] at this
      linarith [ellf_ge_coord hc hz hp0 hp1.le i]
    · have hci := hc i
      have h0 : RSK δ m c p < Sf c z := by
        have := coord_le_Sf hc (openOrthant_sub hz) i
        have h3 : RSK δ m c p < c i * z i := by
          rw [div_lt_iff₀ hci] at hi; linarith
        linarith
      have h1 := Real.log_lt_log (Real.exp_pos _) h0
      simp only [RSK, Real.log_exp] at h1
      have hq : 0 < 1 - ∑ i, p i := by linarith
      have h2 : Lcst δ m + Acst c p < (1 - ∑ i, p i) * Real.log (Sf c z) := by
        have := mul_lt_mul_of_pos_left h1 hq
        rwa [mul_div_cancel₀ _ hq.ne'] at this
      linarith [ellf_ge_S hc hz hp0]
  have h1 : Real.log (m + 1) ≤ δ * ellf c p z := by
    have := mul_le_mul_of_nonneg_left hL hδ.le
    rwa [Lcst, mul_div_cancel₀ _ hδ.ne'] at this
  have := Real.exp_le_exp.2 h1
  rwa [Real.exp_log (by linarith)] at this




theorem Sf_contDiff (c : SDEState n) : ContDiff ℝ 2 (Sf c) :=
  contDiff_const.add (ContDiff.sum fun i _ => contDiff_const.mul (coord_contDiff i))

theorem Uf_contDiffAt {δ : ℝ} {c p z : SDEState n} (hc : c ∈ openOrthant n)
    (hz : z ∈ openOrthant n) : ContDiffAt ℝ 2 (Uf δ c p) z := by
  have hS : ContDiffAt ℝ 2 (fun y => Real.log (Sf c y)) z :=
    (Sf_contDiff c).contDiffAt.log (by linarith [one_le_Sf hc (openOrthant_sub hz)])
  have hl : ContDiffAt ℝ 2 (fun y : SDEState n => ∑ i, p i * Real.log (y i)) z :=
    ContDiffAt.sum fun i _ => contDiffAt_const.mul
      ((coord_contDiff i).contDiffAt.log (hz i).ne')
  exact Real.contDiff_exp.contDiffAt.comp z (contDiffAt_const.mul (hS.sub hl))





theorem line_eventually {z w : SDEState n} (hz : z ∈ openOrthant n) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ᶠ r in 𝓝 s, z + r • w ∈ openOrthant n := by
  have ho : IsOpen {s : ℝ | z + s • w ∈ openOrthant n} :=
    openOrthant_isOpen.preimage (continuous_const.add (continuous_id.smul continuous_const))
  have h0 : (0 : ℝ) ∈ {s : ℝ | z + s • w ∈ openOrthant n} := by simpa using hz
  exact Filter.eventually_of_mem (ho.mem_nhds h0) fun s hs => ho.mem_nhds hs





end QFell

section QFalg
variable {n : ℕ}
open StochKolmogorov.Persist

theorem posPart_self {z : SDEState n} (hz : z ∈ orthant n) : posPart z = z := by
  ext i
  simp only [StochKolmogorov.Persist.posPart, PiLp.toLp_apply]
  exact max_eq_left (hz i)

theorem quad_sig (Γ : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    ∑ j, (∑ i, v i * Γ j i) ^ 2 = ∑ i, ∑ i', v i * v i' * (Γ.transpose * Γ) i i' := by
  simp_rw [sq, Finset.sum_mul_sum, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j _ => ?_
  try ring

theorem diag_sig (Γ : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    ∑ j, ∑ i, v i * Γ j i ^ 2 = ∑ i, v i * (Γ.transpose * Γ) i i := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- `cBracket` in terms of `aᵢ = cᵢ zᵢ / S`. -/
theorem cBracket_form (C : Coeffs n) {c z : SDEState n} (hc : c ∈ openOrthant n)
    (hz : z ∈ orthant n) :
    cBracket C c z = ∑ i, c i * z i / Sf c z * C.f i z -
      (1 / 2) * ∑ i, ∑ i', (c i * z i / Sf c z * C.g i z) * (c i' * z i' / Sf c z * C.g i' z) *
        C.sig i i' := by
  have hS : Sf c z ≠ 0 := by linarith [one_le_Sf hc hz]
  unfold cBracket
  have e1 : (∑ i, c i * z i * C.f i z) / (1 + ∑ i, c i * z i) =
      ∑ i, c i * z i / Sf c z * C.f i z := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by show _ / Sf c z = _; ring
  have e2 : (∑ i, ∑ j, C.sig i j * c i * c j * z i * z j * C.g i z * C.g j z) /
      (1 + ∑ i, c i * z i) ^ 2 = ∑ i, ∑ i', (c i * z i / Sf c z * C.g i z) *
        (c i' * z i' / Sf c z * C.g i' z) * C.sig i i' := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by show _ / (Sf c z) ^ 2 = _; ring
  rw [e1, mul_div_assoc, e2]
  try ring

theorem a_mem {c z : SDEState n} (hc : c ∈ openOrthant n) (hz : z ∈ orthant n) (i : Fin n) :
    0 ≤ c i * z i / Sf c z ∧ c i * z i / Sf c z ≤ 1 := by
  have hS := one_le_Sf hc hz
  refine ⟨div_nonneg (mul_nonneg (hc i).le (hz i)) (by linarith), ?_⟩
  rw [div_le_one (by linarith)]
  exact coord_le_Sf hc hz i

theorem dsum_le (u : Fin n → ℝ) (sig : Fin n → Fin n → ℝ) (i : Fin n) :
    |u i * u i * sig i i| ≤ ∑ i', |u i * u i' * sig i i'| :=
  Finset.single_le_sum (f := fun i' => |u i * u i' * sig i i'|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ i)

/-- Lower bound of the bracket used for `δ₀ < 1`. -/
theorem cBracket_ge (C : Coeffs n) {c z : SDEState n} (hc : c ∈ openOrthant n)
    (hz : z ∈ orthant n) :
    -(∑ i, |C.f i z|) - (1 / 2) * ∑ i, ∑ i', |C.g i z * C.g i' z * C.sig i i'| ≤ cBracket C c z := by
  rw [cBracket_form C hc hz]
  have h1 : -(∑ i, |C.f i z|) ≤ ∑ i, c i * z i / Sf c z * C.f i z := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨h0, h1⟩ := a_mem hc hz i
    have : |c i * z i / Sf c z * C.f i z| ≤ |C.f i z| := by
      rw [abs_mul, abs_of_nonneg h0]; exact mul_le_of_le_one_left (abs_nonneg _) h1
    linarith [neg_abs_le (c i * z i / Sf c z * C.f i z)]
  have h2 : ∑ i, ∑ i', (c i * z i / Sf c z * C.g i z) * (c i' * z i' / Sf c z * C.g i' z) *
      C.sig i i' ≤ ∑ i, ∑ i', |C.g i z * C.g i' z * C.sig i i'| := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun i' _ => ?_
    obtain ⟨a0, a1⟩ := a_mem hc hz i
    obtain ⟨b0, b1⟩ := a_mem hc hz i'
    have e : (c i * z i / Sf c z * C.g i z) * (c i' * z i' / Sf c z * C.g i' z) * C.sig i i' =
        (c i * z i / Sf c z * (c i' * z i' / Sf c z)) * (C.g i z * C.g i' z * C.sig i i') := by ring
    rw [e]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_of_nonneg (mul_nonneg a0 b0)]
    exact mul_le_of_le_one_left (abs_nonneg _) (mul_le_one₀ a1 b0 b1)
  linarith

/-- `δ₀ < 1`, from Assumption 1.1 at a far point and (3.2). -/
theorem delta0_lt_one (hn : 0 < n) {C : Coeffs n} {c : SDEState n} {γb δ₀ : ℝ}
    (hA : Assumption11 C c γb) (hδ : IsDelta0 C γb δ₀) : δ₀ < 1 := by
  obtain ⟨-, -, hc, hγ, ε, hε, R, hR⟩ := hA
  obtain ⟨hδ0, hδγ, hδg⟩ := hδ
  by_contra h1
  push_neg at h1
  set i0 : Fin n := ⟨0, hn⟩
  set x : SDEState n := EuclideanSpace.single i0 (|R| + 1) with hx
  have hxo : x ∈ orthant n := fun j => by
    rw [hx, EuclideanSpace.single_apply]; split_ifs <;> positivity
  have hl : R ≤ l1 x := by
    unfold l1
    rw [Finset.sum_eq_single i0 (fun j _ hj => by simp [hx, EuclideanSpace.single_apply, hj])
      (by simp)]
    rw [show x i0 = |R| + 1 by simp [hx], abs_of_pos (by positivity)]
    linarith [le_abs_self R]
  have hA1 := hR x hxo hl
  have hD := hδg x hxo
  have hcb := cBracket_ge C hc hxo
  set F := ∑ i, |C.f i x|
  set T := ∑ i, ∑ i', |C.g i x * C.g i' x * C.sig i i'|
  set Gs := ∑ i, C.g i x ^ 2
  have hF : 0 ≤ F := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hT : 0 ≤ T := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun i' _ => abs_nonneg _
  have hG : 0 ≤ Gs := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hsplit : ∑ i, (|C.f i x| + C.g i x ^ 2) = F + Gs := Finset.sum_add_distrib
  have hT' : 3 * δ₀ * T = 3 * δ₀ * ∑ i, ∑ j, |C.g i x * C.g j x * C.sig i j| := rfl
  rw [hsplit] at hA1
  have hγ1 : 1 ≤ γb := by linarith
  have p1 : F ≤ γb * F := le_mul_of_one_le_left hF hγ1
  have p2 : T ≤ δ₀ * T := le_mul_of_one_le_left hT h1
  have p3 : 0 ≤ δ₀ * Gs := mul_nonneg hδ0.le hG
  have p4 : 0 ≤ δ₀ * T := mul_nonneg hδ0.le hT
  linarith

theorem p_le_l1 {p : SDEState n} (hp : p ∈ openOrthant n) (i : Fin n) : p i ≤ l1 p := by
  unfold l1
  have := Finset.single_le_sum (f := fun j => |p j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  simp only at this
  rwa [abs_of_pos (hp i)] at this

theorem sum_p_eq {p : SDEState n} (hp : p ∈ openOrthant n) : ∑ i, p i = l1 p := by
  unfold l1; exact Finset.sum_congr rfl fun i _ => (abs_of_pos (hp i)).symm

/-- The generator inequality for `V^δ₀` (3.5): `ℓ₁(b) + ½ Σⱼ (δ₀ ℓ₁(σⱼ)² + ℓ₂(σⱼ)) ≤ bracket35`. -/
theorem Q_le (C : Coeffs n) {c p z : SDEState n} {γb δ₀ : ℝ} (hc : c ∈ openOrthant n)
    (hz : z ∈ openOrthant n) (hp : p ∈ openOrthant n) (hpl : l1 p ≤ δ₀) (hδ1 : δ₀ < 1)
    (hδ0 : 0 < δ₀) (hγ : 0 < γb) :
    ell1 c p z (drift C (0, z)) + (1 / 2) * ∑ j, (δ₀ * ell1 c p z (scol (diffusion C (0, z)) j) ^ 2
      + ell2 c p z (scol (diffusion C (0, z)) j)) ≤ bracket35 C c γb δ₀ z := by
  have hzo := openOrthant_sub hz
  have hpp : posPart z = z := posPart_self hzo
  have hS : Sf c z ≠ 0 := by linarith [one_le_Sf hc hzo]
  have hb : ∀ i, (drift C (0, z)) i = z i * C.f i z := fun i => by
    simp only [StochKolmogorov.Persist.drift, PiLp.toLp_apply, hpp]
  have hs : ∀ j i, (scol (diffusion C (0, z)) j) i = z i * C.g i z * C.Γ j i := fun j i => by
    simp only [scol, StochKolmogorov.Persist.diffusion, PiLp.toLp_apply, hpp]
  set a : Fin n → ℝ := fun i => c i * z i / Sf c z with ha
  have Q1 : ell1 c p z (drift C (0, z)) = ∑ i, a i * C.f i z - ∑ i, p i * C.f i z := by
    unfold ell1; simp only [hb]
    congr 1
    · rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by simp only [ha]; ring
    · exact Finset.sum_congr rfl fun i _ => by rw [mul_div_cancel_left₀ _ (hz i).ne']
  have Q2 : ∀ j, ell1 c p z (scol (diffusion C (0, z)) j) =
      ∑ i, ((a i - p i) * C.g i z) * C.Γ j i := fun j => by
    unfold ell1; simp only [hs]
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hzi := (hz i).ne'
    simp only [ha]; field_simp
    try ring
  have Q3 : ∀ j, ell2 c p z (scol (diffusion C (0, z)) j) =
      -(∑ i, (a i * C.g i z) * C.Γ j i) ^ 2 + ∑ i, (p i * C.g i z ^ 2) * C.Γ j i ^ 2 := fun j => by
    unfold ell2; simp only [hs]
    congr 1
    · rw [← div_pow, Finset.sum_div]
      congr 2
      exact Finset.sum_congr rfl fun i _ => by simp only [ha]; ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hzi := (hz i).ne'
      field_simp
  have hsum : ∑ j, (δ₀ * ell1 c p z (scol (diffusion C (0, z)) j) ^ 2
      + ell2 c p z (scol (diffusion C (0, z)) j)) =
      δ₀ * ∑ i, ∑ i', ((a i - p i) * C.g i z) * ((a i' - p i') * C.g i' z) * C.sig i i' +
      (-(∑ i, ∑ i', (a i * C.g i z) * (a i' * C.g i' z) * C.sig i i') +
        ∑ i, (p i * C.g i z ^ 2) * C.sig i i) := by
    simp only [Q2, Q3]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      quad_sig, quad_sig, diag_sig]
    rfl
  rw [Q1, hsum]
  have hcb := cBracket_form C hc hzo
  have hamem : ∀ i, 0 ≤ a i ∧ a i ≤ 1 := fun i => a_mem hc hzo i
  have hpd : ∀ i, p i ≤ δ₀ := fun i => (p_le_l1 hp i).trans hpl
  -- (i) the `-Σ pF` term
  have t1 : -(∑ i, p i * C.f i z) ≤ δ₀ * ∑ i, |C.f i z| := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : -(p i * C.f i z) ≤ p i * |C.f i z| := by
      rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_le_abs _) (hp i).le
    exact h1.trans (mul_le_mul_of_nonneg_right (hpd i) (abs_nonneg _))
  set T := ∑ i, ∑ i', |C.g i z * C.g i' z * C.sig i i'| with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun i' _ => abs_nonneg _
  -- (ii) the diagonal term
  have t2 : ∑ i, (p i * C.g i z ^ 2) * C.sig i i ≤ δ₀ * T := by
    rw [hT, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : (p i * C.g i z ^ 2) * C.sig i i ≤ δ₀ * |C.g i z * C.g i z * C.sig i i| := by
      have e : (p i * C.g i z ^ 2) * C.sig i i = p i * (C.g i z * C.g i z * C.sig i i) := by ring
      rw [e]
      exact (le_abs_self _).trans (by
        rw [abs_mul, abs_of_pos (hp i)]
        exact mul_le_mul_of_nonneg_right (hpd i) (abs_nonneg _))
    exact h1.trans (mul_le_mul_of_nonneg_left (dsum_le (fun i => C.g i z) C.sig i) hδ0.le)
  -- (iii) the cross term
  have t3 : ∑ i, ∑ i', ((a i - p i) * C.g i z) * ((a i' - p i') * C.g i' z) * C.sig i i' ≤ T := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun i' _ => ?_
    have hai : |a i - p i| ≤ 1 := abs_le.2 ⟨by linarith [(hamem i).1, hpd i], by
      linarith [(hamem i).2, (hp i).le]⟩
    have hai' : |a i' - p i'| ≤ 1 := abs_le.2 ⟨by linarith [(hamem i').1, hpd i'], by
      linarith [(hamem i').2, (hp i').le]⟩
    have e : ((a i - p i) * C.g i z) * ((a i' - p i') * C.g i' z) * C.sig i i' =
        ((a i - p i) * (a i' - p i')) * (C.g i z * C.g i' z * C.sig i i') := by ring
    rw [e]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (mul_le_one₀ hai (abs_nonneg _) hai')
  have hF0 : 0 ≤ ∑ i, |C.f i z| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hb35 : bracket35 C c γb δ₀ z = cBracket C c z + γb +
      δ₀ * ∑ i, (2 * |C.f i z| + C.g i z ^ 2) + 3 * δ₀ * T := rfl
  have hF2 : ∑ i, |C.f i z| ≤ ∑ i, (2 * |C.f i z| + C.g i z ^ 2) :=
    Finset.sum_le_sum fun i _ => by linarith only [abs_nonneg (C.f i z), sq_nonneg (C.g i z)]
  rw [hb35, hcb]
  have h6 := mul_le_mul_of_nonneg_left hF2 hδ0.le
  have h7 := mul_le_mul_of_nonneg_left t3 hδ0.le
  linarith only [t1, t2, h6, h7, hγ, mul_nonneg hδ0.le hT0]

theorem bracket35_zero (C : Coeffs n) (c : SDEState n) {γb δ₀ : ℝ} (hγ : 0 < γb) (hδ0 : 0 < δ₀) :
    0 ≤ bracket35 C c γb δ₀ 0 := by
  have h0 : cBracket C c 0 = 0 := by simp [cBracket]
  unfold bracket35
  rw [h0]
  have h1 : 0 ≤ ∑ i, (2 * |C.f i 0| + C.g i 0 ^ 2) :=
    Finset.sum_nonneg fun i _ => by linarith [abs_nonneg (C.f i 0), sq_nonneg (C.g i 0)]
  have h2 : 0 ≤ ∑ i, ∑ j, |C.g i 0 * C.g j 0 * C.sig i j| :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  have := mul_nonneg hδ0.le h1
  have := mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * δ₀) h2
  linarith

end QFalg

section QFgenL
variable {n : ℕ}
open StochKolmogorov.Persist

theorem Hconst_nonneg {C : Coeffs n} {c : SDEState n} {γb δ₀ : ℝ} (hA : Assumption11 C c γb)
    (hδ : IsDelta0 C γb δ₀) : 0 ≤ Hconst C c γb δ₀ :=
  (bracket35_zero C c hA.2.2.2.1 hδ.1).trans
    (le_csSup (bracket35_bddAbove C c γb δ₀ hA hδ) ⟨0, fun i => by simp, rfl⟩)


end QFgenL

end ItoLib

end FlatM_QF
section FlatA_extra
open MeasureTheory
namespace ItoLib
open EthierKurtz
variable {d : ℕ}
theorem pack_ext {u w : SDEState (d + d + 1)} (hx : ∀ k, u (ixc k) = w (ixc k))
    (hy : ∀ k, u (iyc k) = w (iyc k)) (ha : u iac = w iac) : u = w := by
  refine PiLp.ext fun i => ?_
  induction i using Fin.lastCases with
  | last => exact ha
  | cast j =>
    induction j using Fin.addCases with
    | left k => exact hx k
    | right k => exact hy k
end ItoLib
end FlatA_extra
-- ===== A1 =====
section FlatA_A1
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false

/-! ef9e0740 child A (weighted Dynkin), part A1: generator bound for `Uf θ c q` with a
MIXED-sign exponent vector `q` (`|q k| ≤ δ₀`), the analogue of `ItoLib.Q_le`. -/

namespace OSEA
open ItoLib EthierKurtz StochKolmogorov.Persist

variable {n : ℕ}

/-- `ℓ₁(b) + ½ Σⱼ (θ ℓ₁(σⱼ)² + ℓ₂(σⱼ)) ≤ cBracket + δ₀ Σ|f| + (5/2) δ₀ Σ Σ |g g σ|`. -/
theorem Q_mixed (C : Coeffs n) {c q z : SDEState n} {δ₀ θ : ℝ} (hc : c ∈ openOrthant n)
    (hz : z ∈ openOrthant n) (hq : ∀ k, |q k| ≤ δ₀) (hδ1 : δ₀ < 1)
    (hθ0 : 0 < θ) (hθ : θ ≤ δ₀) :
    ell1 c q z (drift C (0, z)) + (1 / 2) * ∑ j, (θ * ell1 c q z (scol (diffusion C (0, z)) j) ^ 2
      + ell2 c q z (scol (diffusion C (0, z)) j)) ≤
      cBracket C c z + δ₀ * ∑ i, |C.f i z| +
        (5 / 2) * δ₀ * ∑ i, ∑ i', |C.g i z * C.g i' z * C.sig i i'| := by
  have hzo := openOrthant_sub hz
  have hpp : posPart z = z := posPart_self hzo
  have hS : Sf c z ≠ 0 := by linarith [one_le_Sf hc hzo]
  have hb : ∀ i, (drift C (0, z)) i = z i * C.f i z := fun i => by
    simp only [StochKolmogorov.Persist.drift, PiLp.toLp_apply, hpp]
  have hs : ∀ j i, (scol (diffusion C (0, z)) j) i = z i * C.g i z * C.Γ j i := fun j i => by
    simp only [scol, StochKolmogorov.Persist.diffusion, PiLp.toLp_apply, hpp]
  set a : Fin n → ℝ := fun i => c i * z i / Sf c z with ha
  have Q1 : ell1 c q z (drift C (0, z)) = ∑ i, a i * C.f i z - ∑ i, q i * C.f i z := by
    unfold ell1; simp only [hb]
    congr 1
    · rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by simp only [ha]; ring
    · exact Finset.sum_congr rfl fun i _ => by rw [mul_div_cancel_left₀ _ (hz i).ne']
  have Q2 : ∀ j, ell1 c q z (scol (diffusion C (0, z)) j) =
      ∑ i, ((a i - q i) * C.g i z) * C.Γ j i := fun j => by
    unfold ell1; simp only [hs]
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hzi := (hz i).ne'
    simp only [ha]; field_simp
    try ring
  have Q3 : ∀ j, ell2 c q z (scol (diffusion C (0, z)) j) =
      -(∑ i, (a i * C.g i z) * C.Γ j i) ^ 2 + ∑ i, (q i * C.g i z ^ 2) * C.Γ j i ^ 2 := fun j => by
    unfold ell2; simp only [hs]
    congr 1
    · rw [← div_pow, Finset.sum_div]
      congr 2
      exact Finset.sum_congr rfl fun i _ => by simp only [ha]; ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hzi := (hz i).ne'
      field_simp
  have hsum : ∑ j, (θ * ell1 c q z (scol (diffusion C (0, z)) j) ^ 2
      + ell2 c q z (scol (diffusion C (0, z)) j)) =
      θ * ∑ i, ∑ i', ((a i - q i) * C.g i z) * ((a i' - q i') * C.g i' z) * C.sig i i' +
      (-(∑ i, ∑ i', (a i * C.g i z) * (a i' * C.g i' z) * C.sig i i') +
        ∑ i, (q i * C.g i z ^ 2) * C.sig i i) := by
    simp only [Q2, Q3]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      quad_sig, quad_sig, diag_sig]
    rfl
  rw [Q1, hsum]
  have hcb := cBracket_form C hc hzo
  have hamem : ∀ i, 0 ≤ a i ∧ a i ≤ 1 := fun i => a_mem hc hzo i
  have hqa : ∀ i, -δ₀ ≤ q i ∧ q i ≤ δ₀ := fun i => abs_le.1 (hq i)
  have hδ0 : 0 ≤ δ₀ := by linarith
  -- (i) the `-Σ qF` term
  have t1 : -(∑ i, q i * C.f i z) ≤ δ₀ * ∑ i, |C.f i z| := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : -(q i * C.f i z) ≤ |q i| * |C.f i z| := by
      rw [← abs_mul]; exact neg_le_abs _
    exact h1.trans (mul_le_mul_of_nonneg_right (hq i) (abs_nonneg _))
  set T := ∑ i, ∑ i', |C.g i z * C.g i' z * C.sig i i'| with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun i' _ => abs_nonneg _
  -- (ii) the diagonal term
  have t2 : ∑ i, (q i * C.g i z ^ 2) * C.sig i i ≤ δ₀ * T := by
    rw [hT, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : (q i * C.g i z ^ 2) * C.sig i i ≤ δ₀ * |C.g i z * C.g i z * C.sig i i| := by
      have e : (q i * C.g i z ^ 2) * C.sig i i = q i * (C.g i z * C.g i z * C.sig i i) := by ring
      rw [e]
      exact (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hq i) (abs_nonneg _))
    exact h1.trans (mul_le_mul_of_nonneg_left (dsum_le (fun i => C.g i z) C.sig i) hδ0)
  -- (iii) the cross term
  have t3 : ∑ i, ∑ i', ((a i - q i) * C.g i z) * ((a i' - q i') * C.g i' z) * C.sig i i' ≤
      4 * T := by
    rw [hT, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i' _ => ?_
    have hai : |a i - q i| ≤ 2 := abs_le.2 ⟨by linarith [(hamem i).1, (hqa i).2], by
      linarith [(hamem i).2, (hqa i).1]⟩
    have hai' : |a i' - q i'| ≤ 2 := abs_le.2 ⟨by linarith [(hamem i').1, (hqa i').2], by
      linarith [(hamem i').2, (hqa i').1]⟩
    have e : ((a i - q i) * C.g i z) * ((a i' - q i') * C.g i' z) * C.sig i i' =
        ((a i - q i) * (a i' - q i')) * (C.g i z * C.g i' z * C.sig i i') := by ring
    rw [e]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul]
    have h4 : |a i - q i| * |a i' - q i'| ≤ 4 := by
      have := mul_le_mul hai hai' (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
      linarith
    exact mul_le_mul_of_nonneg_right h4 (abs_nonneg _)
  rw [hcb]
  have k3 := mul_le_mul_of_nonneg_left t3 hθ0.le
  have k4 : θ * (4 * T) ≤ δ₀ * (4 * T) := mul_le_mul_of_nonneg_right hθ (by linarith)
  linarith

/-- The two bounds needed for child A: `β ≤ H - γb` and `β ≤ cBracket + γb Σ(|f| + g²)`. -/
theorem Q_mixed_le (C : Coeffs n) {c q z : SDEState n} {γb δ₀ θ : ℝ}
    (hA : Assumption11 C c γb) (hδ : IsDelta0 C γb δ₀) (hδ1 : δ₀ < 1)
    (hz : z ∈ openOrthant n) (hq : ∀ k, |q k| ≤ δ₀) (hθ0 : 0 < θ) (hθ : θ ≤ δ₀) :
    ell1 c q z (drift C (0, z)) + (1 / 2) * ∑ j, (θ * ell1 c q z (scol (diffusion C (0, z)) j) ^ 2
      + ell2 c q z (scol (diffusion C (0, z)) j)) ≤
      min (Hconst C c γb δ₀ - γb) (cBracket C c z + γb * ∑ i, (|C.f i z| + C.g i z ^ 2)) := by
  have hc : c ∈ openOrthant n := hA.2.2.1
  have hzo := openOrthant_sub hz
  have hQ := Q_mixed C hc hz hq hδ1 hθ0 hθ
  set F := ∑ i, |C.f i z| with hF
  set T := ∑ i, ∑ i', |C.g i z * C.g i' z * C.sig i i'| with hT
  set Gs := ∑ i, C.g i z ^ 2 with hGs
  have hF0 : 0 ≤ F := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun i' _ => abs_nonneg _
  have hG0 : 0 ≤ Gs := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hδ0 : 0 < δ₀ := hδ.1
  have hδγ : δ₀ < γb / 2 := hδ.2.1
  refine le_min ?_ ?_
  · have hH : bracket35 C c γb δ₀ z ≤ Hconst C c γb δ₀ :=
      le_csSup (bracket35_bddAbove C c γb δ₀ hA hδ) ⟨z, hzo, rfl⟩
    have hb35 : bracket35 C c γb δ₀ z = cBracket C c z + γb +
        δ₀ * ∑ i, (2 * |C.f i z| + C.g i z ^ 2) + 3 * δ₀ * T := rfl
    have hs : ∑ i, (2 * |C.f i z| + C.g i z ^ 2) = 2 * F + Gs := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hs] at hb35
    have := mul_nonneg hδ0.le hF0
    have := mul_nonneg hδ0.le hG0
    have := mul_nonneg hδ0.le hT0
    linarith
  · have hD := hδ.2.2 z hzo
    have hs : ∑ i, (|C.f i z| + C.g i z ^ 2) = F + Gs := Finset.sum_add_distrib
    rw [hs]
    have k1 : δ₀ * F ≤ γb * F := mul_le_mul_of_nonneg_right (by linarith) hF0
    have k2 : 0 ≤ δ₀ * Gs := mul_nonneg hδ0.le hG0
    have k3 : 0 ≤ δ₀ * T := mul_nonneg hδ0.le hT0
    have hD' : 3 * δ₀ * T + δ₀ * Gs ≤ γb * Gs := hD
    linarith

end OSEA

end FlatA_A1
-- ===== A2 =====
section FlatA_A2
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false

/-! ef9e0740 child A (weighted Dynkin), part A2: the test function
`Fm(x,y,a) = hsat_m(e^{a - K ψ(x_{i0})} U_θ^q(y) + ε e^{-λ ψ(x_{i0})} V^δ(y))`, `ψ = hsat t`,
its `C²` regularity, its vanishing derivatives off a compact box, and its first/second
directional derivatives. -/

namespace OSEA
open ItoLib EthierKurtz StochKolmogorov.Persist

variable {n : ℕ}

theorem hsat_mono (m : ℝ) : Monotone (hsat m) :=
  monotone_of_deriv_nonneg (fun u => (hsat_hasDerivAt m u).differentiableAt)
    (fun u => by rw [(hsat_hasDerivAt m u).deriv]; exact (hsat_d1_mem m u).1)

theorem hsat_le_succ {m : ℝ} (hm : 0 ≤ m) (u : ℝ) : hsat m u ≤ m + 1 := by
  rcases le_or_gt u m with h | h
  · rw [hsat_eq_self hm h]; linarith
  · rcases le_or_gt (m + 1) u with h2 | h2
    · rw [hsat_const h2]; linarith [hsat_le_self m (by linarith : (0 : ℝ) ≤ m + 1)]
    · linarith [hsat_le_self m (by linarith : (0 : ℝ) ≤ u)]

theorem pack_line (x y u w : SDEState n) (a k s : ℝ) :
    pack x y a + s • pack u w k = pack (x + s • u) (y + s • w) (a + s * k) :=
  pack_ext (fun j => by simp) (fun j => by simp) (by simp)

/-- The weight `W`. -/
noncomputable def Wf (θ δ ε K lam t : ℝ) (c q p : SDEState n) (i0 : Fin n)
    (v : SDEState (n + n + 1)) : ℝ :=
  Real.exp (v iac - K * hsat t (v (ixc i0))) * Uf θ c q (yOfL v) +
    ε * Real.exp (-(lam * hsat t (v (ixc i0)))) * Uf δ c p (yOfL v)

theorem Wf_pack (θ δ ε K lam t : ℝ) (c q p : SDEState n) (i0 : Fin n) (x y : SDEState n)
    (a : ℝ) : Wf θ δ ε K lam t c q p i0 (pack x y a) =
      Real.exp (a - K * hsat t (x i0)) * Uf θ c q y +
        ε * Real.exp (-(lam * hsat t (x i0))) * Uf δ c p y := by
  simp only [Wf, pack_iac, pack_ixc, yOfL_pack]

/-- The box level for `V^δ` that forces `W ≥ m + 1`. -/
noncomputable def mbig (ε lam t m : ℝ) : ℝ := (m + 1) * Real.exp (lam * (t + 1)) / ε

open scoped Classical in
noncomputable def Fm (θ δ ε K lam t m : ℝ) (c q p : SDEState n) (i0 : Fin n)
    (v : SDEState (n + n + 1)) : ℝ :=
  if yOfL v ∈ openOrthant n then hsat m (Wf θ δ ε K lam t c q p i0 v) else hsat m (m + 1)

theorem mbig_nonneg {ε lam t m : ℝ} (hm : 0 ≤ m) (hε : 0 < ε) : 0 ≤ mbig ε lam t m :=
  div_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le) hε.le

theorem Wf_big {θ δ ε K lam t m : ℝ} {c q p : SDEState n} {i0 : Fin n} (hδ : 0 < δ)
    (hm : 0 ≤ m) (hc : c ∈ openOrthant n) (hp : ∀ i, 0 < p i) (hp1 : ∑ i, p i < 1)
    (hε : 0 < ε) (hlam : 0 ≤ lam) (ht : 0 ≤ t) {v : SDEState (n + n + 1)}
    (hy : yOfL v ∈ openOrthant n) (hout : yOfL v ∉ boxK δ (mbig ε lam t m) c p) :
    m + 1 ≤ Wf θ δ ε K lam t c q p i0 v := by
  have hU := U_big_of_out hδ (mbig_nonneg hm hε) hc hp hp1 hy hout
  have hψ := hsat_le_succ ht (v (ixc i0))
  have h1 : 0 ≤ Real.exp (v iac - K * hsat t (v (ixc i0))) * Uf θ c q (yOfL v) :=
    mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have h2 : Real.exp (-(lam * (t + 1))) ≤ Real.exp (-(lam * hsat t (v (ixc i0)))) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hψ hlam))
  have hE : Real.exp (-(lam * (t + 1))) * Real.exp (lam * (t + 1)) = 1 := by
    rw [← Real.exp_add]; simp
  have h3 : ε * Real.exp (-(lam * (t + 1))) * mbig ε lam t m = m + 1 := by
    unfold mbig
    have e : ε * Real.exp (-(lam * (t + 1))) * ((m + 1) * Real.exp (lam * (t + 1)) / ε) =
        (m + 1) * (Real.exp (-(lam * (t + 1))) * Real.exp (lam * (t + 1))) * (ε / ε) := by ring
    rw [e, hE, div_self hε.ne']; ring
  have h5 : 0 ≤ ε * Real.exp (-(lam * (t + 1))) := mul_nonneg hε.le (Real.exp_pos _).le
  have h4 : ε * Real.exp (-(lam * (t + 1))) * (mbig ε lam t m + 1) ≤
      ε * Real.exp (-(lam * hsat t (v (ixc i0)))) * Uf δ c p (yOfL v) :=
    mul_le_mul (mul_le_mul_of_nonneg_left h2 hε.le) hU (by linarith [mbig_nonneg (lam := lam) (t := t) hm hε])
      (mul_nonneg hε.le (Real.exp_pos _).le)
  have h6 : ε * Real.exp (-(lam * (t + 1))) * (mbig ε lam t m + 1) =
      m + 1 + ε * Real.exp (-(lam * (t + 1))) := by rw [mul_add, h3, mul_one]
  unfold Wf
  linarith

theorem Fm_out {θ δ ε K lam t m : ℝ} {c q p : SDEState n} {i0 : Fin n} (hδ : 0 < δ)
    (hm : 0 ≤ m) (hc : c ∈ openOrthant n) (hp : ∀ i, 0 < p i) (hp1 : ∑ i, p i < 1)
    (hε : 0 < ε) (hlam : 0 ≤ lam) (ht : 0 ≤ t) {v : SDEState (n + n + 1)}
    (hout : yOfL v ∉ boxK δ (mbig ε lam t m) c p) :
    Fm θ δ ε K lam t m c q p i0 v = hsat m (m + 1) := by
  by_cases hy : yOfL v ∈ openOrthant n
  · rw [Fm, if_pos hy]; exact hsat_const (Wf_big hδ hm hc hp hp1 hε hlam ht hy hout)
  · rw [Fm, if_neg hy]

theorem Fm_nonneg {θ δ ε K lam t m : ℝ} {c q p : SDEState n} {i0 : Fin n} (hm : 0 ≤ m)
    (hε : 0 < ε) (v : SDEState (n + n + 1)) : 0 ≤ Fm θ δ ε K lam t m c q p i0 v := by
  unfold Fm; split_ifs
  · refine hsat_nonneg m ?_
    unfold Wf
    exact add_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      (mul_nonneg (mul_nonneg hε.le (Real.exp_pos _).le) (Real.exp_pos _).le)
  · exact hsat_nonneg m (by linarith)

theorem Wf_contDiffAt {θ δ ε K lam t : ℝ} {c q p : SDEState n} {i0 : Fin n}
    (hc : c ∈ openOrthant n) {v : SDEState (n + n + 1)} (hy : yOfL v ∈ openOrthant n) :
    ContDiffAt ℝ 2 (Wf θ δ ε K lam t c q p i0) v := by
  have hψ : ContDiff ℝ 2 (fun v : SDEState (n + n + 1) => hsat t (v (ixc i0))) :=
    (hsat_contDiff t).comp (coord_contDiff (ixc i0))
  have e1 : ContDiff ℝ 2
      (fun v : SDEState (n + n + 1) => Real.exp (v iac - K * hsat t (v (ixc i0)))) :=
    Real.contDiff_exp.comp ((coord_contDiff iac).sub (contDiff_const.mul hψ))
  have e2 : ContDiff ℝ 2
      (fun v : SDEState (n + n + 1) => Real.exp (-(lam * hsat t (v (ixc i0))))) :=
    Real.contDiff_exp.comp ((contDiff_const.mul hψ).neg)
  have u1 : ContDiffAt ℝ 2 (fun v : SDEState (n + n + 1) => Uf θ c q (yOfL v)) v :=
    (Uf_contDiffAt hc hy).comp v yOfL.contDiff.contDiffAt
  have u2 : ContDiffAt ℝ 2 (fun v : SDEState (n + n + 1) => Uf δ c p (yOfL v)) v :=
    (Uf_contDiffAt hc hy).comp v yOfL.contDiff.contDiffAt
  unfold Wf
  exact (e1.contDiffAt.mul u1).add ((contDiffAt_const.mul e2.contDiffAt).mul u2)

theorem Fm_eq_nhds {θ δ ε K lam t m : ℝ} {c q p : SDEState n} {i0 : Fin n}
    {v : SDEState (n + n + 1)} (hy : yOfL v ∈ openOrthant n) :
    Fm θ δ ε K lam t m c q p i0 =ᶠ[𝓝 v] fun w => hsat m (Wf θ δ ε K lam t c q p i0 w) :=
  Filter.eventually_of_mem ((openOrthant_isOpen.preimage yOfL.continuous).mem_nhds hy)
    fun w hw => by
      show Fm θ δ ε K lam t m c q p i0 w = hsat m (Wf θ δ ε K lam t c q p i0 w)
      rw [Fm, if_pos (show yOfL w ∈ openOrthant n from hw)]

theorem Fm_const_nhds {θ δ ε K lam t m : ℝ} {c q p : SDEState n} {i0 : Fin n} (hδ : 0 < δ)
    (hm : 0 ≤ m) (hc : c ∈ openOrthant n) (hp : ∀ i, 0 < p i) (hp1 : ∑ i, p i < 1)
    (hε : 0 < ε) (hlam : 0 ≤ lam) (ht : 0 ≤ t) {v : SDEState (n + n + 1)}
    (hout : yOfL v ∉ boxK δ (mbig ε lam t m) c p) :
    Fm θ δ ε K lam t m c q p i0 =ᶠ[𝓝 v] fun _ => hsat m (m + 1) :=
  Filter.eventually_of_mem
    (((boxK_isClosed δ (mbig ε lam t m) c p).isOpen_compl.preimage yOfL.continuous).mem_nhds hout)
    fun w hw => Fm_out hδ hm hc hp hp1 hε hlam ht hw

theorem Fm_contDiff {θ δ ε K lam t m : ℝ} {c q p : SDEState n} {i0 : Fin n} (hδ : 0 < δ)
    (hm : 0 ≤ m) (hc : c ∈ openOrthant n) (hp : ∀ i, 0 < p i) (hp1 : ∑ i, p i < 1)
    (hε : 0 < ε) (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    ContDiff ℝ 2 (Fm θ δ ε K lam t m c q p i0) := by
  refine contDiff_iff_contDiffAt.2 fun v => ?_
  by_cases hy : yOfL v ∈ openOrthant n
  · exact ((hsat_contDiff m).contDiffAt.comp v (Wf_contDiffAt hc hy)).congr_of_eventuallyEq
      (Fm_eq_nhds hy)
  · exact contDiffAt_const.congr_of_eventuallyEq
      (Fm_const_nhds hδ hm hc hp hp1 hε hlam ht fun h => hy (boxK_sub _ _ _ _ h))

theorem Fm_fderiv_out {θ δ ε K lam t m : ℝ} {c q p : SDEState n} {i0 : Fin n} (hδ : 0 < δ)
    (hm : 0 ≤ m) (hc : c ∈ openOrthant n) (hp : ∀ i, 0 < p i) (hp1 : ∑ i, p i < 1)
    (hε : 0 < ε) (hlam : 0 ≤ lam) (ht : 0 ≤ t) {v : SDEState (n + n + 1)}
    (hout : yOfL v ∉ boxK δ (mbig ε lam t m) c p) :
    fderiv ℝ (Fm θ δ ε K lam t m c q p i0) v = 0 ∧
      fderiv ℝ (fderiv ℝ (Fm θ δ ε K lam t m c q p i0)) v = 0 := by
  have h1 : fderiv ℝ (Fm θ δ ε K lam t m c q p i0) =ᶠ[𝓝 v] fun _ => 0 := by
    have hU : ∀ᶠ w in 𝓝 v, yOfL w ∉ boxK δ (mbig ε lam t m) c p :=
      ((boxK_isClosed δ (mbig ε lam t m) c p).isOpen_compl.preimage yOfL.continuous).mem_nhds hout
    refine hU.mono fun w hw => ?_
    rw [(Fm_const_nhds hδ hm hc hp hp1 hε hlam ht hw).fderiv_eq]
    exact fderiv_const_apply _
  refine ⟨h1.eq_of_nhds, ?_⟩
  rw [h1.fderiv_eq]
  exact fderiv_const_apply _

/-- First directional derivative of `Fm` at `pack x y a` along `pack u w k`. -/
noncomputable def D1F (θ δ ε K lam t m : ℝ) (c q p : SDEState n) (i0 : Fin n)
    (x y : SDEState n) (a : ℝ) (u w : SDEState n) (k : ℝ) : ℝ :=
  (1 - Real.smoothTransition (Wf θ δ ε K lam t c q p i0 (pack x y a) - m)) *
    (Real.exp (a - K * hsat t (x i0)) *
        ((k - K * ((1 - Real.smoothTransition (x i0 - t)) * u i0)) * Uf θ c q y +
          Uf θ c q y * (θ * ell1 c q y w)) +
      ε * Real.exp (-(lam * hsat t (x i0))) *
        (-(lam * ((1 - Real.smoothTransition (x i0 - t)) * u i0)) * Uf δ c p y +
          Uf δ c p y * (δ * ell1 c p y w)))

theorem Fm_fderiv {θ δ ε K lam t m : ℝ} {c q p : SDEState n} {i0 : Fin n} (hδ : 0 < δ)
    (hm : 0 ≤ m) (hc : c ∈ openOrthant n) (hp : ∀ i, 0 < p i) (hp1 : ∑ i, p i < 1)
    (hε : 0 < ε) (hlam : 0 ≤ lam) (ht : 0 ≤ t) {x y : SDEState n} (a : ℝ)
    (hy : y ∈ openOrthant n) (u w : SDEState n) (k : ℝ) :
    fderiv ℝ (Fm θ δ ε K lam t m c q p i0) (pack x y a) (pack u w k) =
      D1F θ δ ε K lam t m c q p i0 x y a u w k := by
  have hFd := (Fm_contDiff (θ := θ) (K := K) (q := q) (i0 := i0) hδ hm hc hp hp1 hε hlam
    ht).differentiable two_ne_zero
  refine fderiv_eq_of_line hFd _ _ ?_
  have hy0 : ∀ i, 0 < (y + (0 : ℝ) • w) i := fun i => by simpa using hy i
  have hS0 : 0 < Sf c (y + (0 : ℝ) • w) := by
    have := one_le_Sf hc (openOrthant_sub (show y + (0 : ℝ) • w ∈ openOrthant n from hy0))
    linarith
  have hψ := (hsat_hasDerivAt t (x i0 + 0 * u i0)).comp (0 : ℝ)
    ((hasDerivAt_mul_const (u i0)).const_add (x i0))
  have e1 := (((hasDerivAt_mul_const k).const_add a).sub (hψ.const_mul K)).exp
  have e2 := ((hψ.const_mul lam).neg).exp
  have u1 := ((ell_hasDerivAt (p := q) hS0 hy0).const_mul θ).exp
  have u2 := ((ell_hasDerivAt (p := p) hS0 hy0).const_mul δ).exp
  have hW := (e1.mul u1).add ((e2.const_mul ε).mul u2)
  have hF := (hsat_hasDerivAt m _).comp (0 : ℝ) hW
  have hev : ∀ᶠ r in 𝓝 (0 : ℝ), y + r • w ∈ openOrthant n := (line_eventually hy).self_of_nhds
  refine (hF.congr_of_eventuallyEq (hev.mono fun r hr => ?_)).congr_deriv ?_
  · rw [pack_line, Fm, if_pos (by rw [yOfL_pack]; exact hr), Wf_pack]
    simp only [Function.comp_apply, line_apply]
    rfl
  · unfold D1F
    rw [Wf_pack]
    simp only [Uf, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.neg_apply, Function.comp_apply,
      zero_mul, add_zero, zero_smul, mul_zero, sub_zero]
    ring

/-- The weight in the `y`-direction, with the `x, a` factors frozen. -/
noncomputable def W2 (θ δ A B : ℝ) (c q p z : SDEState n) : ℝ :=
  A * Uf θ c q z + B * Uf δ c p z

noncomputable def L1 (θ δ A B m : ℝ) (c q p z w : SDEState n) : ℝ :=
  (1 - Real.smoothTransition (W2 θ δ A B c q p z - m)) *
    (A * (Uf θ c q z * (θ * ell1 c q z w)) + B * (Uf δ c p z * (δ * ell1 c p z w)))

noncomputable def L2 (θ δ A B m : ℝ) (c q p z w : SDEState n) : ℝ :=
  -(deriv Real.smoothTransition (W2 θ δ A B c q p z - m)) *
      (A * (Uf θ c q z * (θ * ell1 c q z w)) + B * (Uf δ c p z * (δ * ell1 c p z w))) ^ 2 +
    (1 - Real.smoothTransition (W2 θ δ A B c q p z - m)) *
      (A * (Uf θ c q z * (θ * ell1 c q z w) * (θ * ell1 c q z w) + Uf θ c q z * (θ * ell2 c q z w)) +
        B * (Uf δ c p z * (δ * ell1 c p z w) * (δ * ell1 c p z w) + Uf δ c p z * (δ * ell2 c p z w)))

theorem W2_line {θ δ A B m : ℝ} {c q p z w : SDEState n} (hc : c ∈ openOrthant n) {s : ℝ}
    (hs : z + s • w ∈ openOrthant n) :
    HasDerivAt (fun r : ℝ => hsat m (W2 θ δ A B c q p (z + r • w)))
      (L1 θ δ A B m c q p (z + s • w) w) s := by
  have hS : 0 < Sf c (z + s • w) := by linarith [one_le_Sf hc (openOrthant_sub hs)]
  have u1 := ((ell_hasDerivAt (p := q) hS hs).const_mul θ).exp
  have u2 := ((ell_hasDerivAt (p := p) hS hs).const_mul δ).exp
  have h := (hsat_hasDerivAt m (W2 θ δ A B c q p (z + s • w))).comp s
    ((u1.const_mul A).add (u2.const_mul B))
  exact h

theorem L1_line {θ δ A B m : ℝ} {c q p z w : SDEState n} (hc : c ∈ openOrthant n)
    (hz : z ∈ openOrthant n) :
    HasDerivAt (fun s : ℝ => L1 θ δ A B m c q p (z + s • w) w) (L2 θ δ A B m c q p z w) 0 := by
  have hy : z + (0 : ℝ) • w ∈ openOrthant n := by simpa using hz
  have hS : 0 < Sf c (z + (0 : ℝ) • w) := by linarith [one_le_Sf hc (openOrthant_sub hy)]
  have u1 := ((ell_hasDerivAt (p := q) hS hy).const_mul θ).exp
  have u2 := ((ell_hasDerivAt (p := p) hS hy).const_mul δ).exp
  have l1 := ell1_hasDerivAt (p := q) hS hy
  have l2 := ell1_hasDerivAt (p := p) hS hy
  have hW := (u1.const_mul A).add (u2.const_mul B)
  have hA := (hsat_d2 m (W2 θ δ A B c q p (z + (0 : ℝ) • w))).comp 0 hW
  have hB := ((u1.fun_mul (l1.const_mul θ)).const_mul A).add ((u2.fun_mul (l2.const_mul δ)).const_mul B)
  have h := hA.fun_mul hB
  simp only [zero_smul, add_zero] at h
  refine h.congr_deriv ?_
  unfold L2 W2 Uf; simp only [Function.comp_apply, Pi.add_apply, Pi.mul_apply, zero_smul, add_zero]
  ring

/-- Second derivative of `Fm` in a pure `y`-direction. -/
theorem Fm_fderiv2 {θ δ ε K lam t m : ℝ} {c q p : SDEState n} {i0 : Fin n} (hδ : 0 < δ)
    (hm : 0 ≤ m) (hc : c ∈ openOrthant n) (hp : ∀ i, 0 < p i) (hp1 : ∑ i, p i < 1)
    (hε : 0 < ε) (hlam : 0 ≤ lam) (ht : 0 ≤ t) (x : SDEState n) {y : SDEState n} (a : ℝ)
    (hy : y ∈ openOrthant n) (w : SDEState n) :
    fderiv ℝ (fderiv ℝ (Fm θ δ ε K lam t m c q p i0)) (pack x y a) (pack 0 w 0) (pack 0 w 0) =
      L2 θ δ (Real.exp (a - K * hsat t (x i0))) (ε * Real.exp (-(lam * hsat t (x i0)))) m
        c q p y w := by
  have hFc := Fm_contDiff (θ := θ) (K := K) (q := q) (i0 := i0) hδ hm hc hp hp1 hε hlam ht
  refine fderiv2_eq_of_line_loc hFc _ _ ((line_eventually (w := w) hy).mono fun s hs => ?_) (L1_line hc hy)
  refine (W2_line hc hs.self_of_nhds).congr_of_eventuallyEq (hs.mono fun r hr => ?_)
  beta_reduce
  rw [pack_line, Fm, if_pos (by rw [yOfL_pack]; exact hr)]
  simp only [smul_zero, add_zero, mul_zero, Wf_pack, W2]

end OSEA

end FlatA_A2
-- ===== A3 =====
section FlatA_A3
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false

/-! ef9e0740 child A, part A3: the drift of `Fm` along (time, solution, clock `r + K`) is `≤ 0`
at times `x_{i0} ≤ t`. -/

namespace OSEA
open ItoLib EthierKurtz StochKolmogorov.Persist

variable {n : ℕ}

theorem L2_le (θ δ A B m : ℝ) (c q p z w : SDEState n) :
    L2 θ δ A B m c q p z w ≤
      (1 - Real.smoothTransition (W2 θ δ A B c q p z - m)) * (A * Uf θ c q z) * θ *
          (θ * ell1 c q z w ^ 2 + ell2 c q z w) +
        (1 - Real.smoothTransition (W2 θ δ A B c q p z - m)) * (B * Uf δ c p z) * δ *
          (δ * ell1 c p z w ^ 2 + ell2 c p z w) := by
  have hD := hsat_d2_nonpos m (W2 θ δ A B c q p z)
  have h1 := mul_nonpos_iff.2 (Or.inr ⟨hD, sq_nonneg
    (A * (Uf θ c q z * (θ * ell1 c q z w)) + B * (Uf δ c p z * (δ * ell1 c p z w)))⟩)
  unfold L2
  linear_combination h1

theorem D1F_time {θ δ ε K lam t m : ℝ} {c q p : SDEState n} {i0 : Fin n} {x : SDEState n}
    (hx : x i0 ≤ t) (y : SDEState n) (a : ℝ) (w : SDEState n) (ρ : ℝ) :
    D1F θ δ ε K lam t m c q p i0 x y a (EuclideanSpace.single i0 1) w (ρ + K) =
      (1 - Real.smoothTransition (Wf θ δ ε K lam t c q p i0 (pack x y a) - m)) *
        (Real.exp (a - K * hsat t (x i0)) * (Uf θ c q y * (ρ + θ * ell1 c q y w)) +
          ε * Real.exp (-(lam * hsat t (x i0))) * (Uf δ c p y * (δ * ell1 c p y w - lam))) := by
  unfold D1F
  rw [Real.smoothTransition.zero_of_nonpos (by linarith : x i0 - t ≤ 0)]
  simp only [EuclideanSpace.single_apply, eq_self_iff_true, if_true, sub_zero, mul_one]
  ring

theorem max_neg_form (u v : ℝ) : max (-u) (-v) = -(min u v) := by
  rcases le_total u v with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]
  · rw [min_eq_right h, max_eq_right (by linarith)]

/-- The drift of the test function is `≤ 0` while `x_{i0} ≤ t`. -/
theorem driftGen_Fm_le (hn : 0 < n) {C : Coeffs n} {c p q : SDEState n} {γb δ₀ θ K ε t m : ℝ}
    (hA : Assumption11 C c γb) (hδ : IsDelta0 C γb δ₀) (hp : p ∈ openOrthant n)
    (hpl : l1 p ≤ δ₀) (hq : ∀ k, |q k| ≤ δ₀) (hθ0 : 0 < θ) (hθ : θ ≤ δ₀)
    {r : SDEState n → ℝ}
    (hr : ∀ z ∈ openOrthant n, r z ≤ θ * max (γb - Hconst C c γb δ₀)
      (-(cBracket C c z + γb * ∑ i, (|C.f i z| + C.g i z ^ 2))))
    (hε : 0 < ε) (ht : 0 ≤ t) (hm : 0 ≤ m) (i0 : Fin n) {x : SDEState n} (hx : x i0 ≤ t)
    (y : SDEState n) (a : ℝ) :
    driftGen (Fm θ δ₀ ε K (δ₀ * Hconst C c γb δ₀) t m c q p i0) (r y + K) 0
      (EuclideanSpace.single i0 1) (diffusion C (0, y)) (drift C (0, y)) x y a ≤ 0 := by
  have hc : c ∈ openOrthant n := hA.2.2.1
  have hγ : 0 < γb := hA.2.2.2.1
  have hδ0 : 0 < δ₀ := hδ.1
  have hδ1 : δ₀ < 1 := delta0_lt_one hn hA hδ
  have hp1 : ∑ i, p i < 1 := by rw [sum_p_eq hp]; linarith
  have hpos : ∀ i, 0 < p i := hp
  have hH0 := Hconst_nonneg hA hδ
  have hlam : 0 ≤ δ₀ * Hconst C c γb δ₀ := mul_nonneg hδ0.le hH0
  have hs0 : ∀ j, scol (0 : SDEDiffusion n) j = 0 := fun j => by ext k; simp [scol]
  unfold driftGen
  simp only [hs0]
  by_cases hy : y ∈ openOrthant n
  · rw [Fm_fderiv hδ0 hm hc hpos hp1 hε hlam ht a hy, D1F_time hx]
    simp only [Fm_fderiv2 hδ0 hm hc hpos hp1 hε hlam ht x a hy]
    set A := Real.exp (a - K * hsat t (x i0)) with hAdef
    set B := ε * Real.exp (-(δ₀ * Hconst C c γb δ₀ * hsat t (x i0))) with hBdef
    have hW : W2 θ δ₀ A B c q p y =
        Wf θ δ₀ ε K (δ₀ * Hconst C c γb δ₀) t c q p i0 (pack x y a) := by
      rw [Wf_pack]; simp only [W2]; try rw [hAdef, hBdef]; try ring
    set h' := 1 - Real.smoothTransition
      (Wf θ δ₀ ε K (δ₀ * Hconst C c γb δ₀) t c q p i0 (pack x y a) - m) with hh'
    set U1 := Uf θ c q y with hU1
    set U2 := Uf δ₀ c p y with hU2
    set b := drift C (0, y) with hb
    set w : Fin n → SDEState n := fun j => scol (diffusion C (0, y)) j with hw
    have hsum : ∑ j, L2 θ δ₀ A B m c q p y (w j) ≤
        h' * (A * U1) * θ * ∑ j, (θ * ell1 c q y (w j) ^ 2 + ell2 c q y (w j)) +
          h' * (B * U2) * δ₀ * ∑ j, (δ₀ * ell1 c p y (w j) ^ 2 + ell2 c p y (w j)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have := L2_le θ δ₀ A B m c q p y (w j)
      rw [hW] at this
      exact this
    have hsum' : ∑ j, L2 θ δ₀ A B m c q p y (scol (diffusion C (0, y)) j) ≤
        h' * (A * U1) * θ * ∑ j, (θ * ell1 c q y (w j) ^ 2 + ell2 c q y (w j)) +
          h' * (B * U2) * δ₀ * ∑ j, (δ₀ * ell1 c p y (w j) ^ 2 + ell2 c p y (w j)) := hsum
    have hhn : 0 ≤ h' := (hsat_d1_mem m _).1
    have P1 : 0 ≤ h' * (A * U1) := mul_nonneg hhn (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    have P2 : 0 ≤ h' * (B * U2) := mul_nonneg hhn
      (mul_nonneg (mul_nonneg hε.le (Real.exp_pos _).le) (Real.exp_pos _).le)
    have hQ1 := Q_mixed_le C hA hδ hδ1 hy hq hθ0 hθ
    have hQ2 := (Q_le C hc hy hp hpl hδ1 hδ0 hγ).trans
      (le_csSup (bracket35_bddAbove C c γb δ₀ hA hδ) ⟨y, openOrthant_sub hy, rfl⟩)
    have hQ2' : ell1 c p y b + (1 / 2) * ∑ j, (δ₀ * ell1 c p y (w j) ^ 2 + ell2 c p y (w j)) ≤
        Hconst C c γb δ₀ := hQ2
    have hry := hr y hy
    rw [show γb - Hconst C c γb δ₀ = -(Hconst C c γb δ₀ - γb) by ring, max_neg_form] at hry
    have k1 : r y + θ * (ell1 c q y b + (1 / 2) *
        ∑ j, (θ * ell1 c q y (w j) ^ 2 + ell2 c q y (w j))) ≤ 0 := by
      have := mul_le_mul_of_nonneg_left hQ1 hθ0.le
      linarith
    have k2 : δ₀ * (ell1 c p y b + (1 / 2) *
        ∑ j, (δ₀ * ell1 c p y (w j) ^ 2 + ell2 c p y (w j))) - δ₀ * Hconst C c γb δ₀ ≤ 0 := by
      have := mul_le_mul_of_nonneg_left hQ2' hδ0.le
      linarith
    have m1 := mul_nonpos_iff.2 (Or.inl ⟨P1, k1⟩)
    have m2 := mul_nonpos_iff.2 (Or.inl ⟨P2, k2⟩)
    linear_combination (1 / 2 : ℝ) * hsum' + m1 + m2
  · have hyb : yOfL (pack x y a) ∉ boxK δ₀ (mbig ε (δ₀ * Hconst C c γb δ₀) t m) c p := by
      rw [yOfL_pack]; exact fun h => hy (boxK_sub _ _ _ _ h)
    obtain ⟨h0, h2⟩ := Fm_fderiv_out (θ := θ) (K := K) (q := q) (i0 := i0) hδ0 hm hc hpos hp1
      hε hlam ht hyb
    simp only [h0, h2, ContinuousLinearMap.zero_apply, Finset.sum_const_zero, mul_zero, add_zero,
      le_refl]

end OSEA

end FlatA_A3
-- ===== A4 =====
section FlatA_A4
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false

/-! ef9e0740 child A, part A4: the martingale integrand of `Fm` is bounded (uniformly in
`x, y, a`), for `y`-noise only. -/

namespace OSEA
open ItoLib EthierKurtz StochKolmogorov.Persist

variable {n : ℕ}

theorem abs_sub_le_add (u v : ℝ) : |u - v| ≤ |u| + |v| :=
  abs_le.2 ⟨by linarith [neg_abs_le u, le_abs_self v], by linarith [le_abs_self u, neg_abs_le v]⟩

theorem ell1_abs_le {c q p y : SDEState n} {δ m : ℝ} (hc : c ∈ openOrthant n)
    (hy : y ∈ boxK δ m c p) (w : SDEState n) :
    |ell1 c q y w| ≤ ∑ k, (|c k| + |q k| / etaK δ m c p k) * |w k| := by
  have hyo := boxK_sub δ m c p hy
  have hS := one_le_Sf hc (openOrthant_sub hyo)
  unfold ell1
  have h1 : |(∑ i, c i * w i) / Sf c y| ≤ ∑ k, |c k| * |w k| := by
    rw [abs_div, abs_of_pos (by linarith : 0 < Sf c y)]
    calc |∑ i, c i * w i| / Sf c y ≤ |∑ i, c i * w i| := div_le_self (abs_nonneg _) hS
      _ ≤ ∑ i, |c i * w i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k, |c k| * |w k| := by simp_rw [abs_mul]
  have h2 : |∑ i, q i * (w i / y i)| ≤ ∑ k, |q k| / etaK δ m c p k * |w k| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    have hyk : etaK δ m c p k ≤ y k := (hy k).1
    have he : 0 < etaK δ m c p k := Real.exp_pos _
    rw [abs_mul, abs_div, abs_of_pos (hyo k)]
    calc |q k| * (|w k| / y k) ≤ |q k| * (|w k| / etaK δ m c p k) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (abs_nonneg _) he hyk) (abs_nonneg _)
      _ = |q k| / etaK δ m c p k * |w k| := by ring
  have e : ∑ k, (|c k| + |q k| / etaK δ m c p k) * |w k| =
      ∑ k, |c k| * |w k| + ∑ k, |q k| / etaK δ m c p k * |w k| := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [e]
  linarith [abs_sub_le_add ((∑ i, c i * w i) / Sf c y) (∑ i, q i * (w i / y i))]

theorem single_pack_eq (i : Fin (n + n + 1)) (w : SDEState n) :
    ∃ w' : SDEState n, (∀ k, |w' k| ≤ |w k|) ∧
      (EuclideanSpace.single i (pack 0 w 0 i) : SDEState (n + n + 1)) = pack 0 w' 0 := by
  refine ⟨WithLp.toLp 2 (fun k => if iyc k = i then w k else 0), fun k => ?_, ?_⟩
  · simp only [PiLp.toLp_apply]; split_ifs <;> simp
  · refine pack_ext (fun k => ?_) (fun k => ?_) ?_
    · by_cases h : ixc k = i
      · subst h; simp [EuclideanSpace.single_apply]
      · simp [EuclideanSpace.single_apply, h]
    · by_cases h : iyc k = i
      · subst h; simp [EuclideanSpace.single_apply]
      · simp [EuclideanSpace.single_apply, h]
    · by_cases h : iac = i
      · subst h; simp [EuclideanSpace.single_apply]
      · simp [EuclideanSpace.single_apply, h]

theorem D1F_zero (θ δ ε K lam t m : ℝ) (c q p : SDEState n) (i0 : Fin n) (x y : SDEState n)
    (a : ℝ) (w : SDEState n) :
    D1F θ δ ε K lam t m c q p i0 x y a 0 w 0 =
      (1 - Real.smoothTransition (Wf θ δ ε K lam t c q p i0 (pack x y a) - m)) *
        (Real.exp (a - K * hsat t (x i0)) * Uf θ c q y * (θ * ell1 c q y w) +
          ε * Real.exp (-(lam * hsat t (x i0))) * Uf δ c p y * (δ * ell1 c p y w)) := by
  unfold D1F
  simp only [PiLp.zero_apply, mul_zero, sub_zero, neg_zero, zero_mul]
  ring

theorem Fm_integrand_bound {θ δ ε K lam t m : ℝ} {c q p : SDEState n} {i0 : Fin n}
    (hδ : 0 < δ) (hm : 0 ≤ m) (hc : c ∈ openOrthant n) (hp : ∀ i, 0 < p i)
    (hp1 : ∑ i, p i < 1) (hε : 0 < ε) (hlam : 0 ≤ lam) (ht : 0 ≤ t) (hθ : 0 ≤ θ)
    {σ : SDEState n → SDEDiffusion n} (hσ : Continuous σ) (i : Fin (n + n + 1)) (j : Fin n) :
    ∃ C0, ∀ (x y : SDEState n) (a : ℝ),
      |fderiv ℝ (Fm θ δ ε K lam t m c q p i0) (pack x y a) (EuclideanSpace.single i 1) *
        pack 0 (scol (σ y) j) 0 i| ≤ C0 := by
  set mb := mbig ε lam t m with hmb
  obtain ⟨M, hM⟩ := (boxK_isCompact δ mb c p).exists_bound_of_continuousOn
    (scol_continuous hσ j).continuousOn
  set M' := max M 0 with hM'
  have hM'0 : 0 ≤ M' := le_max_right _ _
  set Cq := ∑ k, (|c k| + |q k| / etaK δ mb c p k) * M' with hCq
  set Cp := ∑ k, (|c k| + |p k| / etaK δ mb c p k) * M' with hCp
  have hCq0 : 0 ≤ Cq := Finset.sum_nonneg fun k _ =>
    mul_nonneg (add_nonneg (abs_nonneg _) (div_nonneg (abs_nonneg _) (Real.exp_pos _).le)) hM'0
  have hCp0 : 0 ≤ Cp := Finset.sum_nonneg fun k _ =>
    mul_nonneg (add_nonneg (abs_nonneg _) (div_nonneg (abs_nonneg _) (Real.exp_pos _).le)) hM'0
  have hC0 : 0 ≤ (m + 1) * (θ * Cq + δ * Cp) :=
    mul_nonneg (by linarith) (add_nonneg (mul_nonneg hθ hCq0) (mul_nonneg hδ.le hCp0))
  refine ⟨(m + 1) * (θ * Cq + δ * Cp), fun x y a => ?_⟩
  set F := Fm θ δ ε K lam t m c q p i0 with hF
  have hs : fderiv ℝ F (pack x y a) (EuclideanSpace.single i 1) * pack 0 (scol (σ y) j) 0 i =
      fderiv ℝ F (pack x y a) (EuclideanSpace.single i (pack 0 (scol (σ y) j) 0 i)) := by
    rw [mul_comm, ← smul_eq_mul, ← map_smul]
    congr 1; ext k; simp [EuclideanSpace.single_apply]
  obtain ⟨w', hw', he⟩ := single_pack_eq i (scol (σ y) j)
  rw [hs, he]
  by_cases hyb : y ∈ boxK δ mb c p
  · have hyo := boxK_sub _ _ _ _ hyb
    rw [hF, Fm_fderiv hδ hm hc hp hp1 hε hlam ht a hyo, D1F_zero]
    set W := Wf θ δ ε K lam t c q p i0 (pack x y a) with hW
    set A := Real.exp (a - K * hsat t (x i0)) * Uf θ c q y with hA
    set B := ε * Real.exp (-(lam * hsat t (x i0))) * Uf δ c p y with hB
    have hA0 : 0 ≤ A := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    have hB0 : 0 ≤ B := mul_nonneg (mul_nonneg hε.le (Real.exp_pos _).le) (Real.exp_pos _).le
    have hWe : W = A + B := by rw [hW, Wf_pack]
    have hwk : ∀ k, |w' k| ≤ M' := fun k => by
      have h1 : |scol (σ y) j k| ≤ ‖scol (σ y) j‖ := by
        rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ k
      have h2 : ‖scol (σ y) j‖ ≤ M := by simpa using hM y hyb
      exact (hw' k).trans (h1.trans (h2.trans (le_max_left _ _)))
    have hq1 : |ell1 c q y w'| ≤ Cq := (ell1_abs_le hc hyb w').trans
      (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hwk k)
        (add_nonneg (abs_nonneg _) (div_nonneg (abs_nonneg _) (Real.exp_pos _).le)))
    have hp1' : |ell1 c p y w'| ≤ Cp := (ell1_abs_le hc hyb w').trans
      (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hwk k)
        (add_nonneg (abs_nonneg _) (div_nonneg (abs_nonneg _) (Real.exp_pos _).le)))
    rcases le_or_gt (m + 1) W with hbig | hsmall
    · rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ W - m)]
      simpa using hC0
    · have hAm : A ≤ m + 1 := by linarith
      have hBm : B ≤ m + 1 := by linarith
      obtain ⟨hh0, hh1⟩ := hsat_d1_mem m W
      set h' := 1 - Real.smoothTransition (W - m)
      have k1 : |A * (θ * ell1 c q y w')| ≤ (m + 1) * (θ * Cq) := by
        rw [abs_mul A, abs_mul θ, abs_of_nonneg hA0, abs_of_nonneg hθ]
        exact mul_le_mul hAm (mul_le_mul_of_nonneg_left hq1 hθ) (mul_nonneg hθ (abs_nonneg _))
          (by linarith)
      have k2 : |B * (δ * ell1 c p y w')| ≤ (m + 1) * (δ * Cp) := by
        rw [abs_mul B, abs_mul δ, abs_of_nonneg hB0, abs_of_nonneg hδ.le]
        exact mul_le_mul hBm (mul_le_mul_of_nonneg_left hp1' hδ.le)
          (mul_nonneg hδ.le (abs_nonneg _)) (by linarith)
      have k3 := abs_add_le (A * (θ * ell1 c q y w')) (B * (δ * ell1 c p y w'))
      rw [abs_mul h', abs_of_nonneg hh0]
      calc h' * |A * (θ * ell1 c q y w') + B * (δ * ell1 c p y w')|
          ≤ 1 * |A * (θ * ell1 c q y w') + B * (δ * ell1 c p y w')| :=
            mul_le_mul_of_nonneg_right hh1 (abs_nonneg _)
        _ ≤ (m + 1) * (θ * Cq + δ * Cp) := by linarith
  · have hyb' : yOfL (pack x y a) ∉ boxK δ (mbig ε lam t m) c p := by rwa [yOfL_pack]
    rw [(Fm_fderiv_out (θ := θ) (K := K) (q := q) (i0 := i0) hδ hm hc hp hp1 hε hlam ht
      hyb').1]
    simpa using hC0

end OSEA

end FlatA_A4
-- ===== A5 =====
section FlatA_A5
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false

/-! ef9e0740 child A, part A5: assembly. Ito along (time, solution, clock `r + K`) for `Fm`,
then Fatou in the cap `m`, then `ε → 0`. -/

namespace OSEA
open ItoLib EthierKurtz StochKolmogorov.Persist

variable {n : ℕ}

theorem Uf_measurable (δ : ℝ) (c p : SDEState n) : Measurable (Uf δ c p) := by
  unfold Uf ellf Sf
  fun_prop

theorem exists_small_p (hn : 0 < n) {δ₀ : ℝ} (hδ : 0 < δ₀) :
    ∃ p : SDEState n, p ∈ openOrthant n ∧ l1 p ≤ δ₀ := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  refine ⟨WithLp.toLp 2 (fun _ => δ₀ / (2 * n)), fun i => ?_, ?_⟩
  · simp only [PiLp.toLp_apply]; positivity
  · unfold l1
    simp only [PiLp.toLp_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [abs_of_pos (by positivity)]
    rw [show (n : ℝ) * (δ₀ / (2 * n)) = δ₀ / 2 by field_simp]
    linarith

set_option maxHeartbeats 1000000 in
/-- Ito step for fixed cap `m` and fixed `ε`. -/
theorem lintegral_Fm_le (hn : 0 < n) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {C : Coeffs n} {B : ℝ≥0 → Ω → SDEState n}
    (hB : IsStandardBrownian P B) {c p q : SDEState n} {γb δ₀ θ K ε m : ℝ}
    (hA : Assumption11 C c γb) (hδ : IsDelta0 C γb δ₀) (hp : p ∈ openOrthant n)
    (hpl : l1 p ≤ δ₀) (hq : ∀ k, |q k| ≤ δ₀) (hθ0 : 0 < θ) (hθ : θ ≤ δ₀)
    {r : SDEState n → ℝ} (hrc : Continuous r) (hK : ∀ z, -K ≤ r z)
    (hr : ∀ z ∈ openOrthant n, r z ≤ θ * max (γb - Hconst C c γb δ₀)
      (-(cBracket C c z + γb * ∑ i, (|C.f i z| + C.g i z ^ 2))))
    (hε : 0 < ε) (hm : 0 ≤ m) {x : SDEState n} (hx : x ∈ openOrthant n)
    {Y : ℝ≥0 → Ω → SDEState n}
    (hY : SolvesBrownianSDE P (diffusion C) (drift C) B (fun _ => x) Y)
    (hinvY : ∀ᵐ ω ∂P, ∀ t, Y t ω ∈ openOrthant n) (t : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal (hsat m (Real.exp (∫ s in (0 : ℝ)..(t : ℝ), r (Y s.toNNReal ω)) *
        Uf θ c q (Y t ω))) ∂P ≤
      ENNReal.ofReal (Uf θ c q x + ε * Uf δ₀ c p x) := by
  have hc : c ∈ openOrthant n := hA.2.2.1
  have hδ0 : 0 < δ₀ := hδ.1
  have hδ1 : δ₀ < 1 := delta0_lt_one hn hA hδ
  have hp1 : ∑ i, p i < 1 := by rw [sum_p_eq hp]; linarith
  have hpos : ∀ i, 0 < p i := hp
  have hH0 := Hconst_nonneg hA hδ
  have hlam : 0 ≤ δ₀ * Hconst C c γb δ₀ := mul_nonneg hδ0.le hH0
  have ht : (0 : ℝ) ≤ t := t.2
  set i0 : Fin n := ⟨0, hn⟩ with hi0
  set F := Fm θ δ₀ ε K (δ₀ * Hconst C c γb δ₀) (t : ℝ) m c q p i0 with hFdef
  have hFc : ContDiff ℝ 2 F := Fm_contDiff hδ0 hm hc hpos hp1 hε hlam ht
  obtain ⟨hσ, hb, -⟩ := kolm_trunc C hA.2.1
  have hY' : SolvesBrownianSDE P (fun q => (fun z => diffusion C (0, z)) q.2)
      (fun q => (fun z => drift C (0, z)) q.2) B (fun _ => x) Y := hY
  obtain ⟨hYm, hYc, hYa, hY0, JY, -, -, hJY, -, hYeq⟩ := hY'
  have hY0' : ∀ᵐ ω ∂P, Y 0 ω = x := by filter_upwards [hY0] with ω h using h
  set e0 : SDEState n := EuclideanSpace.single i0 1 with he0
  set Xt : ℝ≥0 → Ω → SDEState n := fun s _ => (s : ℝ) • e0 with hXt
  have hXc : ∀ ω, Continuous fun s => Xt s ω := fun ω =>
    NNReal.continuous_coe.smul continuous_const
  have hJX : ∀ i j, HasBrownianItoIntegral P (completedBrownianPast P B (fun _ => x))
      (fun s ω => B s ω j) (fun s ω => (fun _ _ => (0 : SDEDiffusion n)) s ω (i, j))
      (fun s ω => (fun _ _ => (0 : SDEDiffusion n)) s ω (i, j)) := fun i j => by
    simpa using hasBrownianItoIntegral_zero P (completedBrownianPast P B (fun _ => x))
      (fun s ω => B s ω j)
  have hXeq : ∀ᵐ ω ∂P, ∀ (s : ℝ≥0) i, Xt s ω i = Xt 0 ω i +
      (∑ j, (fun _ _ => (0 : SDEDiffusion n)) s ω (i, j)) +
      ∫ u in (0 : ℝ)..s.val, (fun _ _ => e0) u.toNNReal ω i := ae_of_all _ fun ω s i => by
    simp [hXt]
  have hX0 : ∀ᵐ ω ∂P, Xt 0 ω = 0 := ae_of_all _ fun ω => by simp [hXt]
  have hs0 : ∀ j, scol (0 : SDEDiffusion n) j = 0 := fun j => by ext k; simp [scol]
  have hFb : ∀ (i : Fin (n + n + 1)) (j : Fin n), ∃ C0, ∀ s ω (a : ℝ), 0 ≤ a →
      |fderiv ℝ F (pack (Xt s ω) (Y s ω) a) (EuclideanSpace.single i 1) *
        pack (scol ((fun _ _ => (0 : SDEDiffusion n)) s ω) j)
          (scol (diffusion C (0, Y s ω)) j) 0 i| ≤ C0 := by
    intro i j
    obtain ⟨C0, hC0⟩ := Fm_integrand_bound (θ := θ) (K := K) (q := q) (i0 := i0)
      hδ0 hm hc hpos hp1 hε hlam ht hθ0.le hσ i j
    exact ⟨C0, fun s ω a _ => by simp only [hs0]; exact hC0 _ _ _⟩
  obtain ⟨Z, hZi, hZ0, hZeq⟩ := ito_coupled_F hB x (X := Xt) (Y := Y)
    (HX := fun _ _ => (0 : SDEDiffusion n)) (HY := fun s ω => diffusion C (0, Y s ω))
    (JX := fun _ _ => (0 : SDEDiffusion n)) (JY := JY)
    (bX := fun _ _ => e0) (bY := fun s ω => drift C (0, Y s ω))
    (fun s => measurable_const) hYm hXc hYc (fun s => measurable_const) hYa
    (fun s => measurable_const) (fun s => hσ.measurable.comp (hYa s))
    (fun ω => continuous_const) (fun ω => hσ.comp (hYc ω))
    (fun s => measurable_const) (fun s => hb.measurable.comp (hYa s))
    (fun ω => continuous_const) (fun ω => hb.comp (hYc ω)) hJX hJY hXeq hYeq
    hX0 hY0' (κ := fun _ y => r y + K) ((hrc.comp continuous_snd).add continuous_const)
    (fun _ y => by linarith [hK y]) hFc hFb t
  beta_reduce at hZeq
  have h := lintegral_le_of_ito (E := fun _ => (0 : ℝ)) (β := 0)
    (ae_of_all _ fun ω => Fm_nonneg hm hε _) hZi hZ0 hZeq (ae_of_all _ fun ω => ?_)
    (integrable_const _)
  · -- start and end values
    have hstart : F (pack 0 x 0) ≤ Uf θ c q x + ε * Uf δ₀ c p x := by
      have h00 : hsat (t : ℝ) 0 = 0 := hsat_eq_self ht ht
      rw [hFdef, Fm, if_pos (by rw [yOfL_pack]; exact hx), Wf_pack]
      simp only [PiLp.zero_apply, h00, mul_zero, sub_zero, neg_zero, Real.exp_zero, one_mul,
        mul_one]
      exact hsat_le_self m (add_nonneg (Real.exp_pos _).le
        (mul_nonneg hε.le (Real.exp_pos _).le))
    have hinv := hinvY
    have hend : ∀ᵐ ω ∂P, ENNReal.ofReal (hsat m (Real.exp (∫ s in (0 : ℝ)..(t : ℝ),
        r (Y s.toNNReal ω)) * Uf θ c q (Y t ω))) ≤ ENNReal.ofReal (F (pack (Xt t ω) (Y t ω)
          (∫ u in (0 : ℝ)..t.val, r (Y u.toNNReal ω) + K))) := by
      filter_upwards [hinv] with ω hω
      have hYt : Y t ω ∈ openOrthant n := hω t
      apply ENNReal.ofReal_le_ofReal
      have hXi : Xt t ω i0 = t := by simp [hXt, he0]
      have htt : hsat (t : ℝ) (t : ℝ) = t := hsat_eq_self ht le_rfl
      have hii : IntervalIntegrable (fun u : ℝ => r (Y u.toNNReal ω)) volume 0 t :=
        ((hrc.comp (hYc ω)).comp continuous_real_toNNReal).intervalIntegrable _ _
      have hint : (∫ u in (0 : ℝ)..t.val, r (Y u.toNNReal ω) + K) - K * t =
          ∫ u in (0 : ℝ)..(t : ℝ), r (Y u.toNNReal ω) := by
        change (∫ u in (0 : ℝ)..(t : ℝ), (r (Y u.toNNReal ω) + K)) - K * (t : ℝ) = _
        rw [intervalIntegral.integral_add hii intervalIntegrable_const,
          intervalIntegral.integral_const, smul_eq_mul, sub_zero]
        ring
      rw [hFdef, Fm, if_pos (by rw [yOfL_pack]; exact hYt), Wf_pack, hXi, htt, hint]
      exact hsat_mono m (le_add_of_nonneg_right
        (mul_nonneg (mul_nonneg hε.le (Real.exp_pos _).le) (Real.exp_pos _).le))
    simp only [add_zero, integral_const, smul_zero] at h
    exact (lintegral_mono_ae hend).trans (h.trans (ENNReal.ofReal_le_ofReal hstart))
  · rw [zero_add]
    have hd : ∀ u ∈ Set.Icc (0 : ℝ) t, 0 ≤ -driftGen F (r (Y u.toNNReal ω) + K) 0 e0
        (diffusion C (0, Y u.toNNReal ω)) (drift C (0, Y u.toNNReal ω)) (Xt u.toNNReal ω)
        (Y u.toNNReal ω)
        (∫ v in (0 : ℝ)..((u.toNNReal : ℝ≥0) : ℝ), r (Y v.toNNReal ω) + K) := by
      intro u hu
      have hxu : Xt u.toNNReal ω i0 ≤ t := by
        simp only [hXt, he0, PiLp.smul_apply, EuclideanSpace.single_apply, if_true, smul_eq_mul,
          mul_one, Real.coe_toNNReal']
        exact max_le hu.2 ht
      exact neg_nonneg.2 (driftGen_Fm_le hn hA hδ hp hpl hq hθ0 hθ hr hε ht hm i0 hxu _ _)
    have h2 := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) ht hd
    rw [intervalIntegral.integral_neg] at h2
    exact neg_nonneg.1 h2

set_option maxHeartbeats 1000000 in
/-- Child A at the Persist level: `E[exp(∫₀ᵗ r(Y)) U_θ^q(Y_t)] ≤ U_θ^q(x)`. -/
theorem lintegral_weighted_le (hn : 0 < n) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {C : Coeffs n} {B : ℝ≥0 → Ω → SDEState n}
    (hB : IsStandardBrownian P B) {c q : SDEState n} {γb δ₀ θ K : ℝ}
    (hA : Assumption11 C c γb) (hδ : IsDelta0 C γb δ₀)
    (hq : ∀ k, |q k| ≤ δ₀) (hθ0 : 0 < θ) (hθ : θ ≤ δ₀)
    {r : SDEState n → ℝ} (hrc : Continuous r) (hK : ∀ z, -K ≤ r z)
    (hr : ∀ z ∈ openOrthant n, r z ≤ θ * max (γb - Hconst C c γb δ₀)
      (-(cBracket C c z + γb * ∑ i, (|C.f i z| + C.g i z ^ 2))))
    {x : SDEState n} (hx : x ∈ openOrthant n) {Y : ℝ≥0 → Ω → SDEState n}
    (hY : SolvesBrownianSDE P (diffusion C) (drift C) B (fun _ => x) Y)
    (hinvY : ∀ᵐ ω ∂P, ∀ t, Y t ω ∈ openOrthant n) (t : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (∫ s in (0 : ℝ)..(t : ℝ), r (Y s.toNNReal ω)) *
        Uf θ c q (Y t ω)) ∂P ≤ ENNReal.ofReal (Uf θ c q x) := by
  obtain ⟨p, hp, hpl⟩ := exists_small_p hn hδ.1
  have hYm : ∀ s, Measurable (Y s) := hY.1
  have hYc : ∀ ω, Continuous fun s => Y s ω := hY.2.1
  set G : Ω → ℝ := fun ω => Real.exp (∫ s in (0 : ℝ)..(t : ℝ), r (Y s.toNNReal ω)) *
    Uf θ c q (Y t ω) with hG
  have hG0 : ∀ ω, 0 ≤ G ω := fun ω => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hGm : Measurable G :=
    (Real.measurable_exp.comp (measurable_intervalIntegral_of_continuous _ t
      (fun s _ => hrc.measurable.comp (hYm s)) (fun ω => hrc.comp (hYc ω)))).mul
      ((Uf_measurable θ c q).comp (hYm t))
  have hε : ∀ ε : ℝ, 0 < ε → ∫⁻ ω, ENNReal.ofReal (G ω) ∂P ≤
      ENNReal.ofReal (Uf θ c q x + ε * Uf δ₀ c p x) := by
    intro ε hε
    set f : ℕ → Ω → ℝ≥0∞ := fun m ω => ENNReal.ofReal (hsat (m : ℝ) (G ω)) with hf
    have hfm : ∀ m : ℕ, Measurable (f m) := fun m =>
      ENNReal.measurable_ofReal.comp ((hsat_contDiff (m : ℝ)).continuous.measurable.comp hGm)
    have hlim : ∀ ω, liminf (fun m : ℕ => f m ω) atTop = ENNReal.ofReal (G ω) := by
      intro ω
      apply Tendsto.liminf_eq
      apply tendsto_atTop_of_eventually_const (i₀ := ⌈G ω⌉₊)
      intro m hm
      simp only [hf]
      rw [hsat_eq_self (Nat.cast_nonneg m) ((Nat.le_ceil _).trans (Nat.cast_le.2 hm))]
    have hbd : ∀ m : ℕ, ∫⁻ ω, f m ω ∂P ≤ ENNReal.ofReal (Uf θ c q x + ε * Uf δ₀ c p x) :=
      fun m => lintegral_Fm_le hn hB hA hδ hp hpl hq hθ0 hθ hrc hK hr hε (Nat.cast_nonneg m)
        hx hY hinvY t
    calc ∫⁻ ω, ENNReal.ofReal (G ω) ∂P = ∫⁻ ω, liminf (fun m : ℕ => f m ω) atTop ∂P := by
          simp only [hlim]
      _ ≤ _ := (lintegral_liminf_le hfm).trans
          (Filter.liminf_le_of_frequently_le' (Frequently.of_forall hbd))
  have hU2 : 0 < Uf δ₀ c p x := Real.exp_pos _
  refine ENNReal.le_of_forall_pos_le_add fun e he _ => ?_
  have he' : (0 : ℝ) < e := NNReal.coe_pos.2 he
  calc ∫⁻ ω, ENNReal.ofReal (G ω) ∂P ≤ ENNReal.ofReal (Uf θ c q x + (e / Uf δ₀ c p x) *
        Uf δ₀ c p x) := hε _ (div_pos he' hU2)
    _ = ENNReal.ofReal (Uf θ c q x + e) := by rw [div_mul_cancel₀ _ hU2.ne']
    _ ≤ ENNReal.ofReal (Uf θ c q x) + ENNReal.ofReal e := ENNReal.ofReal_add_le
    _ = ENNReal.ofReal (Uf θ c q x) + e := by rw [ENNReal.ofReal_coe_nnreal]

end OSEA

end FlatA_A5
-- ===== A6 =====
section FlatA_A6
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false

/-! ef9e0740 child A, part A6: glue from the Persist-level `OSEA.lintegral_weighted_le` to the
Extinct statement (`U_θ = Σ_{i ∉ supp} U_i^θ`, each `U_i^θ = Uf θ c q_i` on the open orthant). -/

namespace OSEA
open ItoLib EthierKurtz

variable {n : ℕ}

/-- The same coefficients, read in the `Persist` copy of the model. -/
def toPC (C : StochKolmogorov.Extinct.Coeffs n) : StochKolmogorov.Persist.Coeffs n :=
  ⟨C.f, C.g, C.Γ⟩

open scoped Classical in
/-- The exponent vector of `U_i`. -/
noncomputable def qv (mu : Measure (SDEState n)) (phat : Fin n → ℝ) (pcheck : ℝ) (i : Fin n) :
    SDEState n :=
  WithLp.toLp 2 (fun j => (if j ∈ StochKolmogorov.Extinct.supp mu then phat j else 0) -
    (if j = i then pcheck else 0))

theorem qv_abs_le {mu : Measure (SDEState n)} {phat : Fin n → ℝ} {pcheck δ₀ : ℝ} {i : Fin n}
    (hi : i ∉ StochKolmogorov.Extinct.supp mu) (hδ : 0 < δ₀)
    (hphat : ∀ j ∈ StochKolmogorov.Extinct.supp mu, 0 < phat j ∧ phat j < δ₀)
    (hpcheck : 0 < pcheck ∧ pcheck < δ₀) (j : Fin n) : |qv mu phat pcheck i j| ≤ δ₀ := by
  classical
  simp only [qv, PiLp.toLp_apply]
  split_ifs with h1 h2 h2
  · exact absurd (h2 ▸ h1) hi
  · rw [sub_zero, abs_of_pos (hphat j h1).1]; exact (hphat j h1).2.le
  · rw [zero_sub, abs_neg, abs_of_pos hpcheck.1]; exact hpcheck.2.le
  · rw [sub_zero, abs_zero]; exact hδ.le

theorem Ui_rpow_eq {c : SDEState n} {mu : Measure (SDEState n)} {phat : Fin n → ℝ}
    {pcheck θ : ℝ} {i : Fin n} {y : SDEState n}
    (hc : c ∈ StochKolmogorov.Persist.openOrthant n)
    (hy : y ∈ StochKolmogorov.Persist.openOrthant n) :
    StochKolmogorov.Extinct.Ui c mu phat pcheck i y ^ θ = Uf θ c (qv mu phat pcheck i) y := by
  classical
  have hS : 0 < 1 + ∑ j, c j * y j := by
    have : 0 ≤ ∑ j, c j * y j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hc j).le (hy j).le
    linarith
  have hP : 0 < ∏ j ∈ StochKolmogorov.Extinct.supp mu, y j ^ phat j :=
    Finset.prod_pos fun j _ => Real.rpow_pos_of_pos (hy j) _
  have hyi : 0 < y i ^ pcheck := Real.rpow_pos_of_pos (hy i) _
  have hU : 0 < StochKolmogorov.Extinct.Ui c mu phat pcheck i y :=
    div_pos (mul_pos hS hyi) hP
  rw [Real.rpow_def_of_pos hU, Uf]
  congr 1
  rw [StochKolmogorov.Extinct.Ui, Real.log_div (mul_pos hS hyi).ne' hP.ne',
    Real.log_mul hS.ne' hyi.ne',
    Real.log_prod (fun j _ => (Real.rpow_pos_of_pos (hy j) _).ne'), Real.log_rpow (hy i), ellf,
    Sf]
  simp only [Real.log_rpow (hy _)]
  have hsum : ∑ j, qv mu phat pcheck i j * Real.log (y j) =
      ∑ j ∈ StochKolmogorov.Extinct.supp mu, phat j * Real.log (y j) -
        pcheck * Real.log (y i) := by
    simp only [qv, PiLp.toLp_apply, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
      Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [hsum]
  ring

set_option maxHeartbeats 1000000 in
/-- Child A (Hening-Nguyen (5.6) + Dynkin): `E[exp(∫₀ᵗ r(X)) U_θ(X_t)] ≤ U_θ(x)`. -/
theorem weightedDynkin {n : ℕ} (hn : 0 < n) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (C : StochKolmogorov.Extinct.Coeffs n) (B : ℝ≥0 → Ω → SDEState n)
    (X : SDEState n → ℝ≥0 → Ω → SDEState n)
    (hX : StochKolmogorov.Extinct.IsSolutionFamily P C B X)
    (c : SDEState n) (γb : ℝ) (hA : StochKolmogorov.Extinct.Assumption11 C c γb)
    (δ₀ : ℝ) (hδ₀ : StochKolmogorov.Extinct.IsDelta0 C γb δ₀) (mu : Measure (SDEState n))
    (phat : Fin n → ℝ)
    (hphat : (∀ i ∈ StochKolmogorov.Extinct.supp mu, 0 < phat i ∧ phat i < δ₀) ∧
      (∑ i ∈ StochKolmogorov.Extinct.supp mu, phat i) ≤ δ₀)
    (pcheck : ℝ) (hpcheck : 0 < pcheck ∧ pcheck < δ₀) (θ : ℝ) (hθ : 0 < θ ∧ θ < δ₀)
    (r : SDEState n → ℝ) (hr : Continuous r) (K : ℝ) (hK : ∀ z, -K ≤ r z)
    (hrle : ∀ z ∈ StochKolmogorov.Extinct.orthant n, r z ≤
      θ * max (γb - StochKolmogorov.Extinct.Hconst C c γb δ₀)
        (-(StochKolmogorov.Extinct.cBracket C c z + γb * ∑ i, (|C.f i z| + C.g i z ^ 2))))
    (x : SDEState n) (hx : x ∈ StochKolmogorov.Extinct.openOrthant n) (t : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (∫ s in (0 : ℝ)..(t : ℝ), r (X x s.toNNReal ω)) *
        StochKolmogorov.Extinct.Utheta c mu phat pcheck θ (X x t ω)) ∂P ≤
      ENNReal.ofReal (StochKolmogorov.Extinct.Utheta c mu phat pcheck θ x) := by
  classical
  have h31 := (StochKolmogorov.Extinct.lemma_3_1 hn P C B X hX c γb hA δ₀ hδ₀).2.1
  obtain ⟨hP, hB, hsol⟩ := hX
  haveI := hP
  have hxo : x ∈ StochKolmogorov.Extinct.orthant n := fun i => (hx i).le
  have hY : SolvesBrownianSDE P (StochKolmogorov.Persist.diffusion (toPC C))
      (StochKolmogorov.Persist.drift (toPC C)) B (fun _ => x) (X x) := hsol x hxo
  have hAP : StochKolmogorov.Persist.Assumption11 (toPC C) c γb := hA
  have hδP : StochKolmogorov.Persist.IsDelta0 (toPC C) γb δ₀ :=
    ⟨hδ₀.1, lt_of_lt_of_le hδ₀.2.1 (min_le_left _ _), hδ₀.2.2⟩
  have hc : c ∈ StochKolmogorov.Persist.openOrthant n := hA.2.2.1
  have hrP : ∀ z ∈ StochKolmogorov.Persist.openOrthant n, r z ≤
      θ * max (γb - StochKolmogorov.Persist.Hconst (toPC C) c γb δ₀)
        (-(StochKolmogorov.Persist.cBracket (toPC C) c z +
          γb * ∑ i, (|(toPC C).f i z| + (toPC C).g i z ^ 2))) :=
    fun z hz => hrle z (fun i => (hz i).le)
  have hxP : x ∈ StochKolmogorov.Persist.openOrthant n := hx
  have hxf : x ∈ StochKolmogorov.Persist.faceOpen (Finset.univ : Finset (Fin n)) :=
    ⟨fun i => (hx i).le, fun i hi => absurd (Finset.mem_univ i) hi, fun i _ => hx i⟩
  have hinv : ∀ᵐ ω ∂P, ∀ t, X x t ω ∈ StochKolmogorov.Persist.openOrthant n := by
    filter_upwards [h31 Finset.univ x hxo (fun i => by simp [hx i])] with ω hω t i
    exact (hω t).1 i (Finset.mem_univ i)
  set D := Finset.univ.filter (fun i : Fin n => i ∉ StochKolmogorov.Extinct.supp mu) with hD
  set E : Ω → ℝ := fun ω => Real.exp (∫ s in (0 : ℝ)..(t : ℝ), r (X x s.toNNReal ω)) with hE
  have hEm : Measurable E :=
    Real.measurable_exp.comp (measurable_intervalIntegral_of_continuous _ t
      (fun s _ => hr.measurable.comp (hY.1 s)) (fun ω => hr.comp (hY.2.1 ω)))
  have hUt : ∀ y ∈ StochKolmogorov.Persist.openOrthant n,
      StochKolmogorov.Extinct.Utheta c mu phat pcheck θ y =
        ∑ i ∈ D, Uf θ c (qv mu phat pcheck i) y := fun y hy =>
    Finset.sum_congr rfl fun i _ => Ui_rpow_eq hc hy
  have hae : ∀ᵐ ω ∂P, ENNReal.ofReal (E ω *
      StochKolmogorov.Extinct.Utheta c mu phat pcheck θ (X x t ω)) =
        ∑ i ∈ D, ENNReal.ofReal (E ω * Uf θ c (qv mu phat pcheck i) (X x t ω)) := by
    filter_upwards [hinv] with ω hω
    have hYt : X x t ω ∈ StochKolmogorov.Persist.openOrthant n :=
      hω t
    rw [hUt _ hYt, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
    exact fun i _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hmeas : ∀ i ∈ D, Measurable fun ω =>
      ENNReal.ofReal (E ω * Uf θ c (qv mu phat pcheck i) (X x t ω)) := fun i _ =>
    ENNReal.measurable_ofReal.comp (hEm.mul ((Uf_measurable θ c _).comp (hY.1 t)))
  rw [lintegral_congr_ae hae, lintegral_finset_sum D hmeas, hUt x hxP, ENNReal.ofReal_sum_of_nonneg (f := fun i => Uf θ c (qv mu phat pcheck i) x)
    (fun i _ => (Real.exp_pos _).le)]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : i ∉ StochKolmogorov.Extinct.supp mu := (Finset.mem_filter.1 hi).2
  exact lintegral_weighted_le hn hB hAP hδP
    (fun j => qv_abs_le hi' hδ₀.1 hphat.1 hpcheck j) hθ.1 hθ.2.le hr hK hrP hxP hY hinv t

end OSEA

end FlatA_A6

open StochKolmogorov.Extinct in
open EthierKurtz in
theorem solution {n : ℕ} (hn : 0 < n) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (C : Coeffs n) (B : ℝ≥0 → Ω → SDEState n)
    (X : SDEState n → ℝ≥0 → Ω → SDEState n) (hX : IsSolutionFamily P C B X)
    (c : SDEState n) (γb : ℝ) (hA : Assumption11 C c γb)
    (δ₀ : ℝ) (hδ₀ : IsDelta0 C γb δ₀) (mu : Measure (SDEState n))
    (phat : Fin n → ℝ) (hphat : (∀ i ∈ supp mu, 0 < phat i ∧ phat i < δ₀) ∧
      (∑ i ∈ supp mu, phat i) ≤ δ₀)
    (pcheck : ℝ) (hpcheck : 0 < pcheck ∧ pcheck < δ₀) (θ : ℝ) (hθ : 0 < θ ∧ θ < δ₀)
    (r : SDEState n → ℝ) (hr : Continuous r) (K : ℝ) (hK : ∀ z, -K ≤ r z)
    (hrle : ∀ z ∈ orthant n, r z ≤ θ * max (γb - Hconst C c γb δ₀)
      (-(cBracket C c z + γb * ∑ i, (|C.f i z| + C.g i z ^ 2))))
    (x : SDEState n) (hx : x ∈ openOrthant n) (t : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (∫ s in (0 : ℝ)..(t : ℝ), r (X x s.toNNReal ω)) *
        Utheta c mu phat pcheck θ (X x t ω)) ∂P ≤
      ENNReal.ofReal (Utheta c mu phat pcheck θ x) := by
  exact OSEA.weightedDynkin hn P C B X hX c γb hA δ₀ hδ₀ mu phat hphat pcheck hpcheck θ hθ r hr K hK
    hrle x hx t
