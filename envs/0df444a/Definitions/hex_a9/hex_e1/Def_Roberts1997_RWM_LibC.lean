-- Prove2me | Definitions.hex_a9.hex_e1.Def_Roberts1997_RWM_LibC
-- name    : Roberts1997_RWM_LibC
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T23:52:44.753131+00:00
-- url     : https://prove2.me/theorems/a9e1f105-865f-5216-bdd8-e928e970bff4
-- title:
--   Library: jump and characteristic conditions (EK 7.4.1) for the RWM first coordinate
-- statement:
--   Proved jump and characteristic-convergence conditions (4.3)–(4.7) of Ethier–Kurtz (1986), Chapter 7, Theorem 4.1, for the speeded-up first coordinate $U^n$ of the random walk Metropolis chain with characteristics $B_n$, $A_n$ (Roberts–Gelman–Gilks 1997, Theorem 1.1). Under the chain law conditioned on the initial cell $[k,k+1)$, with $\tau^r_n$ the exit time of $U^n$ from the ball of radius $r$, for every $T,\varepsilon>0$:
--
--   1. the expected maximal squared jumps of $U^n$ and $B_n$, and the expected maximal jump of $A_n$, before $T\wedge\tau_n^r$ tend to $0$;
--   2. $$P\Bigl(\sup_{t\le T\wedge\tau_n^r}\Bigl|B_n(t)-\int_0^t\tfrac12h\,(\log f)'(U^n_s)\,ds\Bigr|\ge\varepsilon\Bigr)\to0,\qquad P\Bigl(\sup_{t\le T\wedge\tau_n^r}|A_n(t)-h\,t|\ge\varepsilon\Bigr)\to0 .$$
--
--   The proof uses stationarity of $\pi_n$ (so only single-time $L^1(\pi_n)$ estimates are needed, no union bound over time) and the drift/variance convergence. **Formalization Note** Helpers are in `Roberts1997.RWM.C`.
-- source:
--   Roberts, Gelman, Gilks (1997), Ann. Appl. Probab. 7(1) 110-120, https://doi.org/10.1214/aoap/1034625254, Section 2 (proof of Theorem 1.1); Ethier-Kurtz (1986) Ch. 7 Thm 4.1

import Definitions.hex_9c.hex_ca.Def_Roberts1997_RWM_Characteristics
import Definitions.hex_7d.hex_11.Def_Roberts1997_RWM_LibA
import Definitions.hex_90.hex_77.Def_Roberts1997_RWM_LibB3c


open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace Roberts1997.RWM
namespace C

theorem floor_iff (N m : ℕ) (s : ℝ) (hs : 0 ≤ s) :
    ⌊(N : ℝ≥0) * s.toNNReal⌋₊ = m ↔ (m : ℝ) ≤ N * s ∧ (N : ℝ) * s < m + 1 := by
  rw [Nat.floor_eq_iff zero_le, ← NNReal.coe_le_coe, ← NNReal.coe_lt_coe]
  simp [Real.coe_toNNReal _ hs]

theorem floor_div (N j : ℕ) (hN : 0 < N) : ⌊(N : ℝ≥0) * ((j : ℝ≥0) / N)⌋₊ = j := by
  have : (N : ℝ≥0) * ((j : ℝ≥0) / N) = j := by
    rw [mul_div_cancel₀]; exact_mod_cast hN.ne'
  rw [this, Nat.floor_natCast]

theorem leftLim_step {E : Type*} [TopologicalSpace E] [T2Space E] (g : ℕ → E) (N : ℕ)
    (hN : 0 < N) (t : ℝ≥0) (ht : 0 < t) :
    ∃ j : ℕ, Function.leftLim (fun s : ℝ≥0 => g ⌊(N : ℝ≥0) * s⌋₊) t = g j ∧
      (j : ℝ≥0) < N * t ∧ (⌊(N : ℝ≥0) * t⌋₊ = j ∨ ⌊(N : ℝ≥0) * t⌋₊ = j + 1) := by
  set x : ℝ≥0 := (N : ℝ≥0) * t with hx
  have hNpos : (0 : ℝ≥0) < N := by exact_mod_cast hN
  have hxpos : 0 < x := mul_pos hNpos ht
  have hc1 : 1 ≤ ⌈x⌉₊ := Nat.one_le_iff_ne_zero.2 (by
    intro h; rw [Nat.ceil_eq_zero] at h; exact absurd h (not_le.2 hxpos))
  obtain ⟨j, hj⟩ : ∃ j, ⌈x⌉₊ = j + 1 := ⟨⌈x⌉₊ - 1, by omega⟩
  have hcl := Nat.ceil_lt_add_one (by positivity : (0:ℝ≥0) ≤ x)
  rw [hj] at hcl; push_cast at hcl
  have hjx : (j : ℝ≥0) < x := lt_of_add_lt_add_right hcl
  refine ⟨j, ?_, hjx, ?_⟩
  · have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
    apply leftLim_eq_of_tendsto
    apply tendsto_const_nhds.congr'
    have hlt : (j : ℝ≥0) / N < t := by
      rw [div_lt_iff₀ hNpos, mul_comm]; exact hjx
    filter_upwards [Ioo_mem_nhdsLT hlt] with s hs
    symm; congr 1
    rw [Nat.floor_eq_iff zero_le]
    constructor
    · have := hs.1; rw [div_lt_iff₀ hNpos, mul_comm] at this; exact this.le
    · have h1 : (N : ℝ≥0) * s < x := mul_lt_mul_of_pos_left hs.2 hNpos
      have h2 := Nat.le_ceil x
      rw [hj] at h2; push_cast at h2
      exact lt_of_lt_of_le h1 h2
  · have h1 := Nat.floor_le_ceil x
    have h2 := Nat.ceil_le_floor_add_one x
    omega

theorem lt_of_le_exit {Ω : Type*} (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)) (r : ℝ) (w : Ω)
    (t s : ℝ≥0) (ht : (t : WithTop ℝ≥0) ≤ EthierKurtz.diffusionExit X r w) (hs : s < t) :
    ‖X s w‖ < r := by
  by_contra h
  push Not at h
  have : EthierKurtz.diffusionExit X r w ≤ (s : WithTop ℝ≥0) :=
    sInf_le ⟨s, rfl, Or.inl h⟩
  have := ht.trans this
  exact absurd (WithTop.coe_le_coe.1 this) (not_le.2 hs)

theorem norm_toE1 (u : ℝ) : ‖toE1 u‖ = |u| := by
  simp [toE1, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

theorem toE1_apply (u : ℝ) (i : Fin 1) : toE1 u i = u := rfl

end C
end Roberts1997.RWM


open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace Roberts1997.RWM
namespace C

theorem piece (g : ℕ → ℝ) (N : ℕ) (hN : 0 < N) (m : ℕ) (a b : ℝ) (ha : (m : ℝ) / N ≤ a)
    (hab : a ≤ b) (hb : b ≤ ((m : ℝ) + 1) / N) :
    IntervalIntegrable (fun s : ℝ => g ⌊(N : ℝ≥0) * s.toNNReal⌋₊) volume a b ∧
    ∫ s in a..b, g ⌊(N : ℝ≥0) * s.toNNReal⌋₊ = (b - a) * g m := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hae : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Set.uIoc a b →
      g ⌊(N : ℝ≥0) * s.toNNReal⌋₊ = g m := by
    have h1 : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ b := by
      rw [ae_iff]; simp
    filter_upwards [h1] with s hsb hs
    rw [uIoc_of_le hab] at hs
    have hs0 : 0 ≤ s := le_trans (by positivity) (ha.trans hs.1.le)
    congr 1
    rw [floor_iff N m s hs0]
    constructor
    · have := ha.trans hs.1.le; rwa [div_le_iff₀ hNr, mul_comm] at this
    · have h2 := (lt_of_le_of_ne hs.2 hsb).trans_le hb
      rwa [lt_div_iff₀ hNr, mul_comm] at h2
  constructor
  · refine (intervalIntegrable_const (c := g m)).congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hae] with s hs hs'
    exact (hs hs').symm
  · rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul]

theorem upto (g : ℕ → ℝ) (N : ℕ) (hN : 0 < N) : ∀ m : ℕ,
    IntervalIntegrable (fun s : ℝ => g ⌊(N : ℝ≥0) * s.toNNReal⌋₊) volume 0 ((m : ℝ) / N) ∧
    ∫ s in (0 : ℝ)..((m : ℝ) / N), g ⌊(N : ℝ≥0) * s.toNNReal⌋₊ = (∑ j ∈ Finset.range m, g j) / N
  | 0 => by simp
  | m + 1 => by
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    obtain ⟨hi, he⟩ := upto g N hN m
    obtain ⟨hp, hpe⟩ := piece g N hN m ((m : ℝ) / N) (((m : ℝ) + 1) / N) le_rfl
      (div_le_div_of_nonneg_right (by linarith) hNr.le) le_rfl
    push_cast
    refine ⟨hi.trans hp, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hi hp, he, hpe, Finset.sum_range_succ]
    field_simp; ring

theorem step_integral (g : ℕ → ℝ) (N : ℕ) (hN : 0 < N) (t : ℝ≥0) :
    ∫ s in (0 : ℝ)..(t : ℝ), g ⌊(N : ℝ≥0) * s.toNNReal⌋₊ =
      (∑ m ∈ Finset.range ⌊(N : ℝ≥0) * t⌋₊, g m) / N +
        ((t : ℝ) - (⌊(N : ℝ≥0) * t⌋₊ : ℝ) / N) * g ⌊(N : ℝ≥0) * t⌋₊ := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set J := ⌊(N : ℝ≥0) * t⌋₊ with hJ
  have h1 : (J : ℝ≥0) ≤ N * t := Nat.floor_le zero_le
  have h2 : (N : ℝ≥0) * t < J + 1 := Nat.lt_floor_add_one _
  have h1' : (J : ℝ) ≤ N * t := by exact_mod_cast h1
  have h2' : (N : ℝ) * t < J + 1 := by exact_mod_cast h2
  have ha : (J : ℝ) / N ≤ t := by rw [div_le_iff₀ hNr, mul_comm]; exact h1'
  have hb : (t : ℝ) ≤ ((J : ℝ) + 1) / N := by rw [le_div_iff₀ hNr, mul_comm]; exact h2'.le
  obtain ⟨hi, he⟩ := upto g N hN J
  obtain ⟨hp, hpe⟩ := piece g N hN J ((J : ℝ) / N) t le_rfl ha hb
  rw [← intervalIntegral.integral_add_adjacent_intervals hi hp, he, hpe]

end C
end Roberts1997.RWM


open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace Roberts1997.RWM
namespace C

theorem inside_of_le_exit {Ω : Type*} (N : ℕ) (hN : 0 < N) (u : ℕ → Ω → ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)) (hX : ∀ t w, X t w = toE1 (u ⌊(N : ℝ≥0) * t⌋₊ w))
    (r : ℝ) (w : Ω) (t : ℝ≥0) (ht : (t : WithTop ℝ≥0) ≤ EthierKurtz.diffusionExit X r w)
    (m : ℕ) (hm : (m : ℝ≥0) < N * t) : |u m w| < r := by
  have hNn : (0 : ℝ≥0) < N := by exact_mod_cast hN
  have := lt_of_le_exit X r w t ((m : ℝ≥0) / N) ht (by rw [div_lt_iff₀ hNn, mul_comm]; exact hm)
  rwa [hX, floor_div N m hN, norm_toE1] at this

theorem disc_bound {Ω : Type*} (N : ℕ) (hN : 0 < N) (u : ℕ → Ω → ℝ) (φ : ℕ → Ω → ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)) (hX : ∀ t w, X t w = toE1 (u ⌊(N : ℝ≥0) * t⌋₊ w))
    (Y : ℝ≥0 → Ω → ℝ) (hY : ∀ t w, Y t w = ∑ m ∈ Finset.range ⌊(N : ℝ≥0) * t⌋₊, φ m w)
    (c : EuclideanSpace ℝ (Fin 1) → ℝ) (c' : ℝ → ℝ) (hc : ∀ v, c (toE1 v) = c' v)
    (r Cr : ℝ) (hCr0 : 0 ≤ Cr) (hCr : ∀ v, |v| < r → |c' v| ≤ Cr) (T : ℝ≥0) (w : Ω) :
    EthierKurtz.diffusionDiscrepancy X Y c T (EthierKurtz.diffusionExit X r) w ≤
      ∑ m ∈ Finset.range ⌊(N : ℝ≥0) * T⌋₊,
        ENNReal.ofReal (if |u m w| < r then |φ m w - c' (u m w) / N| else 0)
        + ENNReal.ofReal (Cr / N) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  unfold EthierKurtz.diffusionDiscrepancy
  refine iSup_le fun t => ?_
  obtain ⟨t, htT, htτ⟩ := t
  dsimp only
  set J := ⌊(N : ℝ≥0) * t⌋₊ with hJ
  have hint : ∫ s in (0 : ℝ)..(t : ℝ), c (X s.toNNReal w) =
      (∑ m ∈ Finset.range J, c' (u m w)) / N + ((t : ℝ) - J / N) * c' (u J w) := by
    have : (fun s : ℝ => c (X s.toNNReal w)) =
        fun s => (fun j => c' (u j w)) ⌊(N : ℝ≥0) * s.toNNReal⌋₊ := by
      funext s; rw [hX, hc]
    rw [this]; exact step_integral (fun j => c' (u j w)) N hN t
  rw [hY, hint]
  have hJM : J ≤ ⌊(N : ℝ≥0) * T⌋₊ := Nat.floor_le_floor (mul_le_mul_right htT _)
  set D : ℕ → ℝ := fun m => if |u m w| < r then |φ m w - c' (u m w) / N| else 0 with hDdef
  have hD0 : ∀ m, 0 ≤ D m := fun m => by simp only [hDdef]; split_ifs <;> positivity
  have hJle : (J : ℝ≥0) ≤ N * t := Nat.floor_le zero_le
  have hJlt : (N : ℝ≥0) * t < J + 1 := Nat.lt_floor_add_one _
  have hJlt' : (N : ℝ) * t < J + 1 := by exact_mod_cast hJlt
  have hlast : |((t : ℝ) - J / N) * c' (u J w)| ≤ Cr / N := by
    rcases eq_or_lt_of_le hJle with h | h
    · have h' : (J : ℝ) = N * t := by exact_mod_cast h
      have : (t : ℝ) - J / N = 0 := by rw [h']; field_simp; ring
      rw [this, zero_mul, abs_zero]; positivity
    · have hu := inside_of_le_exit N hN u X hX r w t htτ J h
      have h' : (J : ℝ) < N * t := by exact_mod_cast h
      have e1 : 0 ≤ (t : ℝ) - J / N := by
        rw [sub_nonneg, div_le_iff₀ hNr, mul_comm]; exact h'.le
      have e2 : (t : ℝ) - J / N ≤ 1 / N := by
        have : (t : ℝ) ≤ ((J : ℝ) + 1) / N := by rw [le_div_iff₀ hNr, mul_comm]; linarith
        calc (t : ℝ) - J / N ≤ ((J : ℝ) + 1) / N - J / N := by linarith
          _ = 1 / N := by ring
      rw [abs_mul, abs_of_nonneg e1]
      calc ((t : ℝ) - J / N) * |c' (u J w)| ≤ (1 / N) * Cr :=
            mul_le_mul e2 (hCr _ hu) (abs_nonneg _) (by positivity)
        _ = Cr / N := by ring
  have hsum : |∑ m ∈ Finset.range J, φ m w - (∑ m ∈ Finset.range J, c' (u m w)) / N|
      ≤ ∑ m ∈ Finset.range J, D m := by
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
    have hmJ : m < J := Finset.mem_range.1 hm
    have hm' : (m : ℝ≥0) < N * t := by
      have : ((m + 1 : ℕ) : ℝ≥0) ≤ J := by exact_mod_cast hmJ
      push_cast at this
      exact lt_of_lt_of_le (by simp) (this.trans hJle)
    have hu := inside_of_le_exit N hN u X hX r w t htτ m hm'
    simp only [hDdef, if_pos hu, le_refl]
  have hmono : ∑ m ∈ Finset.range J, D m ≤ ∑ m ∈ Finset.range ⌊(N : ℝ≥0) * T⌋₊, D m :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hJM)
      (fun m _ _ => hD0 m)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun m _ => hD0 m), ← ENNReal.ofReal_add
    (Finset.sum_nonneg fun m _ => hD0 m) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc |∑ m ∈ Finset.range J, φ m w -
        ((∑ m ∈ Finset.range J, c' (u m w)) / N + ((t : ℝ) - J / N) * c' (u J w))|
      ≤ |∑ m ∈ Finset.range J, φ m w - (∑ m ∈ Finset.range J, c' (u m w)) / N|
        + |((t : ℝ) - J / N) * c' (u J w)| := by
        rw [← sub_sub]; exact abs_sub _ _
    _ ≤ _ := add_le_add (hsum.trans hmono) hlast

end C
end Roberts1997.RWM


open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace Roberts1997.RWM
namespace C

variable {f : ℝ → ℝ}

theorem first_measurable (n : ℕ) : Measurable (first : (Fin n → ℝ) → ℝ) := by
  by_cases h : 0 < n
  · have : (first : (Fin n → ℝ) → ℝ) = fun x => x ⟨0, h⟩ := by funext x; simp [first, h]
    rw [this]; exact measurable_pi_apply _
  · have : (first : (Fin n → ℝ) → ℝ) = fun _ => 0 := by funext x; simp [first, h]
    rw [this]; exact measurable_const

theorem fLaw_univ (hf : IsRegularTarget f) : fLaw f univ = 1 := by
  have hint : Integrable f :=
    Integrable.of_integral_ne_zero (by rw [hf.integral_eq_one]; norm_num)
  rw [fLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => (hf.pos x).le),
    hf.integral_eq_one, ENNReal.ofReal_one]

theorem target_prob (hf : IsRegularTarget f) (N : ℕ) : IsProbabilityMeasure (target f N) := by
  have : IsProbabilityMeasure (volume.withDensity (fun y => ENNReal.ofReal (f y))) :=
    ⟨fLaw_univ hf⟩
  unfold target; infer_instance

theorem innov_prob (N : ℕ) : IsProbabilityMeasure (innovLaw N) := by
  unfold innovLaw; infer_instance

theorem lintegral_condLaw_le (N : ℕ) (k : ℤ) (F : Omega N → ℝ≥0∞) :
    ∫⁻ w, F w ∂(condLaw f N k) ≤ (cellMass f k)⁻¹ * ∫⁻ w, F w ∂(chainLaw f N) := by
  rw [condLaw, lintegral_smul_measure, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) zero_le

theorem condLaw_le (N : ℕ) (k : ℤ) (s : Set (Omega N)) :
    condLaw f N k s ≤ (cellMass f k)⁻¹ * chainLaw f N s := by
  rw [condLaw, Measure.smul_apply, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (Measure.restrict_apply_le _ _) zero_le

theorem lintegral_chain (hf : IsRegularTarget f) (N : ℕ) (l : ℝ) (m : ℕ)
    (G : (Fin N → ℝ) → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ w, G (chain f N l m w) ∂(chainLaw f N) = ∫⁻ x, G x ∂(target f N) := by
  rw [← chain_stationary hf N l m, lintegral_map hG (chain_measurable f hf N l m)]

theorem xi_law (hf : IsRegularTarget f) (N : ℕ) (hN : 0 < N) (m : ℕ) :
    Measure.map (fun w : Omega N => (w.2 m).1 ⟨0, hN⟩) (chainLaw f N) = gaussianReal 0 1 := by
  have := target_prob hf N
  have := innov_prob N
  have e : (fun w : Omega N => (w.2 m).1 ⟨0, hN⟩) =
      (fun x : Fin N → ℝ => x ⟨0, hN⟩) ∘ Prod.fst ∘
        (fun e : ℕ → (Fin N → ℝ) × unitInterval => e m) ∘ Prod.snd := rfl
  rw [e, ← Measure.map_map (measurable_pi_apply _)
      (measurable_fst.comp ((measurable_pi_apply m).comp measurable_snd)),
    ← Measure.map_map measurable_fst ((measurable_pi_apply m).comp measurable_snd),
    ← Measure.map_map (measurable_pi_apply m) measurable_snd]
  rw [chainLaw, Measure.map_snd_prod, measure_univ, one_smul, Measure.infinitePi_map_eval,
    innovLaw, Measure.map_fst_prod, measure_univ, one_smul, (measurePreserving_eval _ _).map_eq]

theorem gauss4_lt : ∫⁻ z, ENNReal.ofReal (z ^ 4) ∂(gaussianReal 0 1) < ∞ := by
  have : Integrable (fun z : ℝ => z ^ 4) (gaussianReal 0 1) := by
    have h := (memLp_id_gaussianReal (μ := 0) (v := 1) (4 : ℝ≥0)).integrable_norm_pow
      (p := 4) (by norm_num)
    refine h.congr (ae_of_all _ fun z => ?_)
    simp [Real.norm_eq_abs, Even.pow_abs (by decide : Even 4)]
  exact this.lintegral_lt_top

end C
end Roberts1997.RWM


open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace Roberts1997.RWM
namespace C

variable {f : ℝ → ℝ}

theorem tendsto_dimN : Tendsto dimN atTop atTop :=
  tendsto_atTop_mono (fun n => le_max_left n 2) tendsto_id

theorem conv_bound (hf : IsRegularTarget f) (l : ℝ) (k : ℤ) (r : ℝ) (T : ℝ≥0) (ε : ℝ)
    (hε : 0 < ε) (N : ℕ) (hN : 2 ≤ N) (φ : (Fin N → ℝ) → ℝ) (hφm : Measurable φ)
    (c : EuclideanSpace ℝ (Fin 1) → ℝ) (c' : ℝ → ℝ) (hc : ∀ v, c (toE1 v) = c' v)
    (hc'm : Measurable c') (Cr : ℝ) (hCr0 : 0 ≤ Cr) (hCr : ∀ v, |v| ≤ r → |c' v| ≤ Cr)
    (C : ℝ) (hbd : ∀ x : Fin N → ℝ, |first x| ≤ r → |(N : ℝ) * φ x| ≤ C)
    (hNe : Cr / N ≤ ε / 2)
    (Y : ℝ≥0 → Omega N → ℝ)
    (hY : ∀ t w, Y t w = ∑ m ∈ Finset.range ⌊(N : ℝ≥0) * t⌋₊, φ (chain f N l m w)) :
    condLaw f N k {w | ENNReal.ofReal ε ≤ EthierKurtz.diffusionDiscrepancy (Xc f N l) Y c T
        (EthierKurtz.diffusionExit (Xc f N l) r) w}
      ≤ (cellMass f k)⁻¹ * ENNReal.ofReal (T * ∫ x in {x : Fin N → ℝ | |first x| < r},
          |(N : ℝ) * φ x - c' (first x)| ∂(target f N)) / ENNReal.ofReal (ε / 2) := by
  have hN0 : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have := target_prob hf N
  set S := {x : Fin N → ℝ | |first x| < r} with hS
  have hfm := first_measurable N
  have hSm : MeasurableSet S :=
    measurableSet_lt (continuous_abs.measurable.comp hfm) measurable_const
  set D : (Fin N → ℝ) → ℝ := fun x => if |first x| < r then |φ x - c' (first x) / N| else 0
    with hD
  have hD0 : ∀ x, 0 ≤ D x := fun x => by simp only [hD]; split_ifs <;> positivity
  have hDm : Measurable D :=
    Measurable.ite hSm (continuous_abs.measurable.comp
      (hφm.sub ((hc'm.comp hfm).div_const _))) measurable_const
  have hDeq : ∀ x, D x = (1 / (N : ℝ)) * S.indicator (fun x => |(N : ℝ) * φ x - c' (first x)|) x := by
    intro x
    simp only [hD, Set.indicator, hS, Set.mem_setOf_eq]
    split_ifs
    · rw [show φ x - c' (first x) / N = (1 / N) * ((N : ℝ) * φ x - c' (first x)) by
        field_simp, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / N)]
    · simp
  have hDint : Integrable D (target f N) := by
    refine Integrable.of_bound hDm.aestronglyMeasurable ((|C| + Cr) / N)
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hD0 x)]
    simp only [hD]
    split_ifs with h
    · have h1 : |φ x| ≤ |C| / N := by
        have := hbd x h.le
        rw [abs_mul, abs_of_pos hNr] at this
        rw [le_div_iff₀ hNr]; linarith [le_abs_self C]
      have h2 : |c' (first x) / N| ≤ Cr / N := by
        rw [abs_div, abs_of_pos hNr]
        exact div_le_div_of_nonneg_right (hCr _ h.le) hNr.le
      calc |φ x - c' (first x) / N| ≤ |φ x| + |c' (first x) / N| := abs_sub _ _
        _ ≤ |C| / N + Cr / N := add_le_add h1 h2
        _ = (|C| + Cr) / N := by ring
    · positivity
  set M := ⌊(N : ℝ≥0) * T⌋₊ with hM
  set Ssum : Omega N → ℝ≥0∞ :=
    fun w => ∑ m ∈ Finset.range M, ENNReal.ofReal (D (chain f N l m w)) with hSsum
  have hSsm : Measurable Ssum := Finset.measurable_sum _ fun m _ =>
    ENNReal.measurable_ofReal.comp (hDm.comp (chain_measurable f hf N l m))
  have hdisc : ∀ w, EthierKurtz.diffusionDiscrepancy (Xc f N l) Y c T
      (EthierKurtz.diffusionExit (Xc f N l) r) w ≤ Ssum w + ENNReal.ofReal (Cr / N) :=
    fun w => disc_bound N hN0 (fun m w => first (chain f N l m w))
      (fun m w => φ (chain f N l m w)) (Xc f N l) (fun t w => rfl) Y hY c c' hc r Cr hCr0
      (fun v hv => hCr v hv.le) T w
  have hsub : {w | ENNReal.ofReal ε ≤ EthierKurtz.diffusionDiscrepancy (Xc f N l) Y c T
      (EthierKurtz.diffusionExit (Xc f N l) r) w} ⊆ {w | ENNReal.ofReal (ε / 2) ≤ Ssum w} := by
    intro w hw
    have h1 := le_trans hw (hdisc w)
    have h2 : ENNReal.ofReal ε = ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
    have h3 : ENNReal.ofReal (Cr / N) ≤ ENNReal.ofReal (ε / 2) := ENNReal.ofReal_le_ofReal hNe
    rw [h2] at h1
    exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top
      (h1.trans (by gcongr))
  have hI0 : 0 ≤ ∫ x in S, |(N : ℝ) * φ x - c' (first x)| ∂(target f N) :=
    setIntegral_nonneg hSm fun x _ => abs_nonneg _
  have hlin : ∫⁻ w, Ssum w ∂(chainLaw f N) =
      M * ENNReal.ofReal ((1 / (N : ℝ)) * ∫ x in S, |(N : ℝ) * φ x - c' (first x)| ∂(target f N)) := by
    have hsum : ∫⁻ w, Ssum w ∂(chainLaw f N) = ∑ m ∈ Finset.range M,
        ∫⁻ w, ENNReal.ofReal (D (chain f N l m w)) ∂(chainLaw f N) :=
      lintegral_finset_sum _ (fun m _ =>
        ENNReal.measurable_ofReal.comp (hDm.comp (chain_measurable f hf N l m)))
    rw [hsum]
    simp_rw [lintegral_chain hf N l _ (fun x => ENNReal.ofReal (D x))
      (ENNReal.measurable_ofReal.comp hDm)]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← ofReal_integral_eq_lintegral_ofReal hDint (ae_of_all _ hD0)]
    congr 2
    simp_rw [hDeq]
    rw [integral_const_mul, integral_indicator hSm]
  have hMT : (M : ℝ) * (1 / N) ≤ T := by
    have : (M : ℝ≥0) ≤ N * T := Nat.floor_le zero_le
    have : (M : ℝ) ≤ N * T := by exact_mod_cast this
    rw [mul_one_div, div_le_iff₀ hNr]; linarith
  calc condLaw f N k {w | ENNReal.ofReal ε ≤ EthierKurtz.diffusionDiscrepancy (Xc f N l) Y c T
        (EthierKurtz.diffusionExit (Xc f N l) r) w}
      ≤ condLaw f N k {w | ENNReal.ofReal (ε / 2) ≤ Ssum w} := measure_mono hsub
    _ ≤ (∫⁻ w, Ssum w ∂(condLaw f N k)) / ENNReal.ofReal (ε / 2) :=
        meas_ge_le_lintegral_div hSsm.aemeasurable
          (by simp [ENNReal.ofReal_eq_zero]; linarith) ENNReal.ofReal_ne_top
    _ ≤ ((cellMass f k)⁻¹ * ∫⁻ w, Ssum w ∂(chainLaw f N)) / ENNReal.ofReal (ε / 2) := by
        gcongr; exact lintegral_condLaw_le N k Ssum
    _ ≤ _ := by
        rw [hlin]
        gcongr
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← mul_assoc]
        apply ENNReal.ofReal_le_ofReal
        exact mul_le_mul_of_nonneg_right hMT hI0

theorem conv_generic (hf : IsRegularTarget f) (l : ℝ) (k : ℤ) (r : ℝ) (T : ℝ≥0) (ε : ℝ)
    (hε : 0 < ε) (φ : ∀ N : ℕ, (Fin N → ℝ) → ℝ) (hφm : ∀ N, Measurable (φ N))
    (c : EuclideanSpace ℝ (Fin 1) → ℝ) (c' : ℝ → ℝ) (hc : ∀ v, c (toE1 v) = c' v)
    (hc'm : Measurable c') (Cr : ℝ) (hCr0 : 0 ≤ Cr) (hCr : ∀ v, |v| ≤ r → |c' v| ≤ Cr)
    (C : ℝ) (hbd : ∀ N : ℕ, 2 ≤ N → ∀ x : Fin N → ℝ, |first x| ≤ r → |(N : ℝ) * φ N x| ≤ C)
    (hL1 : Tendsto (fun N : ℕ => ∫ x in {x : Fin N → ℝ | |first x| < r},
      |(N : ℝ) * φ N x - c' (first x)| ∂(target f N)) atTop (𝓝 0))
    (Y : ∀ N : ℕ, ℝ≥0 → Omega N → ℝ)
    (hY : ∀ N t w, Y N t w = ∑ m ∈ Finset.range ⌊(N : ℝ≥0) * t⌋₊, φ N (chain f N l m w)) :
    Tendsto (fun n => condLaw f (dimN n) k {w | ENNReal.ofReal ε ≤
      EthierKurtz.diffusionDiscrepancy (Xc f (dimN n) l) (Y (dimN n)) c T
        (EthierKurtz.diffusionExit (Xc f (dimN n) l) r) w}) atTop (𝓝 0) := by
  set I : ℕ → ℝ := fun N => ∫ x in {x : Fin N → ℝ | |first x| < r},
      |(N : ℝ) * φ N x - c' (first x)| ∂(target f N) with hI
  have hlim : Tendsto (fun n => (cellMass f k)⁻¹ * ENNReal.ofReal (T * I (dimN n)) /
      ENNReal.ofReal (ε / 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => I (dimN n)) atTop (𝓝 0) := hL1.comp tendsto_dimN
    have h2 : Tendsto (fun n => ENNReal.ofReal (T * I (dimN n))) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := (T : ℝ))).mul h1)
      simpa using this
    have h3 := ENNReal.Tendsto.const_mul h2
      (Or.inr (ENNReal.inv_ne_top.2 (cellMass_pos hf k).ne'))
    have h4 := ENNReal.Tendsto.div_const (b := ENNReal.ofReal (ε / 2)) h3
      (Or.inr (ENNReal.ofReal_pos.2 (by linarith)).ne')
    simpa using h4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => zero_le) ?_
  have hev : ∀ᶠ n in atTop, Cr / (dimN n : ℝ) ≤ ε / 2 := by
    have : Tendsto (fun n => Cr / (dimN n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp tendsto_dimN)
    exact this (Iic_mem_nhds (by linarith))
  filter_upwards [hev] with n hn
  exact conv_bound hf l k r T ε hε (dimN n) (le_max_right _ _) (φ _) (hφm _) c c' hc hc'm
    Cr hCr0 hCr C (hbd _ (le_max_right _ _)) hn (Y _) (hY _)

end C
end Roberts1997.RWM


open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace Roberts1997.RWM
namespace C

variable {f : ℝ → ℝ}

theorem jump_le {E : Type*} [NormedAddCommGroup E] (g : ℕ → E) (N : ℕ) (hN : 0 < N)
    (t : ℝ≥0) (ht : 0 < t) (b : ℝ) (hb0 : 0 ≤ b)
    (hb : ∀ j : ℕ, (j : ℝ≥0) < N * t → j + 1 = ⌊(N : ℝ≥0) * t⌋₊ → ‖g (j + 1) - g j‖ ≤ b) :
    ‖g ⌊(N : ℝ≥0) * t⌋₊ - Function.leftLim (fun s : ℝ≥0 => g ⌊(N : ℝ≥0) * s⌋₊) t‖ ≤ b := by
  obtain ⟨j, hj, hjt, hfl⟩ := leftLim_step g N hN t ht
  rw [hj]
  rcases hfl with h | h
  · rw [h, sub_self, norm_zero]; exact hb0
  · rw [h]; exact hb j hjt h.symm

theorem toE1_sub (x y : ℝ) : toE1 x - toE1 y = toE1 (x - y) := by
  ext i; simp [toE1]

theorem sigmaSq_nonneg (N : ℕ) (hN : 2 ≤ N) (l : ℝ) : 0 ≤ sigmaSq N l := by
  have : (2 : ℝ) ≤ N := by exact_mod_cast hN
  unfold sigmaSq; apply div_nonneg (sq_nonneg _); linarith

theorem sigmaSq_le (N : ℕ) (hN : 2 ≤ N) (l : ℝ) : sigmaSq N l ≤ 2 * l ^ 2 / N := by
  have : (2 : ℝ) ≤ N := by exact_mod_cast hN
  unfold sigmaSq
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [sq_nonneg l]

theorem tendsto_sigmaSq (l : ℝ) : Tendsto (fun n => sigmaSq (dimN n) l) atTop (𝓝 0) := by
  have h : Tendsto (fun n => 2 * l ^ 2 / (dimN n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp tendsto_dimN)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n => sigmaSq_nonneg _ (le_max_right _ _) l) (fun n => sigmaSq_le _ (le_max_right _ _) l)

theorem first_eq {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) : first x = x ⟨0, hN⟩ := by
  simp [first, hN]

theorem incr_le (N : ℕ) (hN : 0 < N) (l : ℝ) (j : ℕ) (w : Omega N) :
    |first (chain f N l (j + 1) w) - first (chain f N l j w)| ≤
      Real.sqrt (sigmaSq N l) * |(w.2 j).1 ⟨0, hN⟩| := by
  rw [first_eq hN, first_eq hN]
  show |(if ((w.2 j).2 : ℝ) < accept f N (chain f N l j w)
        (chain f N l j w + Real.sqrt (sigmaSq N l) • (w.2 j).1)
      then chain f N l j w + Real.sqrt (sigmaSq N l) • (w.2 j).1 else chain f N l j w) ⟨0, hN⟩
      - chain f N l j w ⟨0, hN⟩| ≤ _
  split_ifs
  · simp [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  · simp; positivity

theorem chainLaw_prob (hf : IsRegularTarget f) (N : ℕ) : IsProbabilityMeasure (chainLaw f N) := by
  have := target_prob hf N
  have := innov_prob N
  unfold chainLaw; infer_instance

theorem hAjump_C (hf : IsRegularTarget f) (l : ℝ) (k : ℤ) (r : ℝ) (T : ℝ≥0) (i j : Fin 1) :
    Tendsto (fun n => EthierKurtz.expectedStoppedMaxJump (condLaw f (dimN n) k)
      (fun t w => Ac f (dimN n) l t w i j) 1 T
      (EthierKurtz.diffusionExit (Xc f (dimN n) l) r)) atTop (𝓝 0) := by
  have hb : ∀ n, EthierKurtz.expectedStoppedMaxJump (condLaw f (dimN n) k)
      (fun t w => Ac f (dimN n) l t w i j) 1 T
      (EthierKurtz.diffusionExit (Xc f (dimN n) l) r) ≤ ENNReal.ofReal (sigmaSq (dimN n) l) := by
    intro n
    set N := dimN n
    have hN : 2 ≤ N := le_max_right _ _
    have := condLaw_isProb hf N hN k
    unfold EthierKurtz.expectedStoppedMaxJump
    calc _ ≤ ∫⁻ w, ENNReal.ofReal (sigmaSq N l) ∂(condLaw f N k) := by
          refine lintegral_mono fun w => iSup_le fun t => ?_
          apply ENNReal.ofReal_le_ofReal
          rw [pow_one]
          exact jump_le (fun m => ∑ q ∈ Finset.range m, stepVar f N l (chain f N l q w)) N
            (by omega) t.1 t.2.1 (sigmaSq N l) (sigmaSq_nonneg N hN l) (fun m _ _ => by
              rw [Finset.sum_range_succ, add_sub_cancel_left, Real.norm_eq_abs,
                abs_of_nonneg (stepVar_bounds hf l N hN _).1]
              exact (stepVar_bounds hf l N hN _).2)
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  have hlim : Tendsto (fun n => ENNReal.ofReal (sigmaSq (dimN n) l)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_sigmaSq l)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n => zero_le) hb

theorem hBjump_C (hf : IsRegularTarget f) (l : ℝ) (hl : 0 < l) (k : ℤ) (r : ℝ) (T : ℝ≥0) :
    Tendsto (fun n => EthierKurtz.expectedStoppedMaxJump (condLaw f (dimN n) k)
      (Bc f (dimN n) l) 2 T (EthierKurtz.diffusionExit (Xc f (dimN n) l) r))
      atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := stepMean_bound hf l hl r
  have hb : ∀ n, EthierKurtz.expectedStoppedMaxJump (condLaw f (dimN n) k)
      (Bc f (dimN n) l) 2 T (EthierKurtz.diffusionExit (Xc f (dimN n) l) r) ≤
      ENNReal.ofReal (max (C / (dimN n : ℝ)) 0 ^ 2) := by
    intro n
    set N := dimN n
    have hN : 2 ≤ N := le_max_right _ _
    have hN0 : 0 < N := by omega
    have := condLaw_isProb hf N hN k
    unfold EthierKurtz.expectedStoppedMaxJump
    calc _ ≤ ∫⁻ w, ENNReal.ofReal (max (C / (N : ℝ)) 0 ^ 2) ∂(condLaw f N k) := by
          refine lintegral_mono fun w => iSup_le fun t => ?_
          apply ENNReal.ofReal_le_ofReal
          refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          exact jump_le (fun m => toE1 (∑ q ∈ Finset.range m, stepMean f N l (chain f N l q w)))
            N hN0 t.1 t.2.1 _ (le_max_right _ _) (fun m hm _ => by
              rw [toE1_sub, norm_toE1, Finset.sum_range_succ, add_sub_cancel_left]
              have hin := inside_of_le_exit N hN0 (fun m w => first (chain f N l m w)) (Xc f N l)
                (fun t w => rfl) r w t.1 t.2.2.2 m hm
              exact (hC N hN _ hin.le).trans (le_max_left _ _))
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  have hlim : Tendsto (fun n => ENNReal.ofReal (max (C / (dimN n : ℝ)) 0 ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => C / (dimN n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp tendsto_dimN)
    have h2 := (h1.max (tendsto_const_nhds (x := (0:ℝ)))).pow 2
    simpa using ENNReal.tendsto_ofReal h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n => zero_le) hb

theorem sq_le_aux (x a : ℝ) (ha : 0 < a) : x ^ 2 ≤ a + x ^ 4 / a := by
  rw [← sub_nonneg]
  have : a + x ^ 4 / a - x ^ 2 = ((x ^ 2 - a) ^ 2 + a * x ^ 2) / a := by field_simp; ring
  rw [this]; positivity

theorem real_aux (N : ℕ) (hN : 2 ≤ N) (l : ℝ) (T : ℝ≥0) (M : ℕ) (hM : (M : ℝ) ≤ N * T) :
    sigmaSq N l * Real.sqrt N ≤ 2 * l ^ 2 / Real.sqrt N ∧
    (M : ℝ) * (sigmaSq N l / Real.sqrt N) ≤ T * (2 * l ^ 2 / Real.sqrt N) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.2 hNr
  have hss : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hNr.le
  have h1 := sigmaSq_le N hN l
  have h0 := sigmaSq_nonneg N hN l
  constructor
  · calc sigmaSq N l * Real.sqrt N ≤ 2 * l ^ 2 / N * Real.sqrt N :=
          mul_le_mul_of_nonneg_right h1 hs.le
      _ = 2 * l ^ 2 / Real.sqrt N := by
          rw [div_mul_eq_mul_div, div_eq_div_iff hNr.ne' hs.ne', mul_assoc, hss]
  · calc (M : ℝ) * (sigmaSq N l / Real.sqrt N) ≤ (N * T) * (2 * l ^ 2 / N / Real.sqrt N) :=
          mul_le_mul hM (div_le_div_of_nonneg_right h1 hs.le) (by positivity) (by positivity)
      _ = T * (2 * l ^ 2 / Real.sqrt N) := by field_simp

theorem hXjump_C (hf : IsRegularTarget f) (l : ℝ) (k : ℤ) (r : ℝ) (T : ℝ≥0) :
    Tendsto (fun n => EthierKurtz.expectedStoppedMaxJump (condLaw f (dimN n) k)
      (Xc f (dimN n) l) 2 T (EthierKurtz.diffusionExit (Xc f (dimN n) l) r))
      atTop (𝓝 0) := by
  set K4 := ∫⁻ z, ENNReal.ofReal (z ^ 4) ∂(gaussianReal 0 1) with hK4
  set c0 := (cellMass f k)⁻¹ with hc0
  have hb : ∀ n, EthierKurtz.expectedStoppedMaxJump (condLaw f (dimN n) k)
      (Xc f (dimN n) l) 2 T (EthierKurtz.diffusionExit (Xc f (dimN n) l) r) ≤
      c0 * (ENNReal.ofReal (2 * l ^ 2 / Real.sqrt (dimN n)) +
        ENNReal.ofReal (T * (2 * l ^ 2 / Real.sqrt (dimN n))) * K4) := by
    intro n
    set N := dimN n
    have hN : 2 ≤ N := le_max_right _ _
    have hN0 : 0 < N := by omega
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
    have := chainLaw_prob hf N
    set σ2 := sigmaSq N l with hσ2
    have hσ0 : 0 ≤ σ2 := sigmaSq_nonneg N hN l
    set a := Real.sqrt N with ha
    have ha0 : 0 < a := Real.sqrt_pos.2 hNr
    set M := ⌊(N : ℝ≥0) * T⌋₊ with hM
    set ξ : ℕ → Omega N → ℝ := fun m w => (w.2 m).1 ⟨0, hN0⟩ with hξ
    have hξm : ∀ m, Measurable (ξ m) := fun m =>
      (measurable_pi_apply _).comp (measurable_fst.comp ((measurable_pi_apply m).comp measurable_snd))
    set F : Omega N → ℝ≥0∞ := fun w => ENNReal.ofReal (σ2 * a) +
      ∑ m ∈ Finset.range M, ENNReal.ofReal (σ2 / a) * ENNReal.ofReal (ξ m w ^ 4) with hF
    have hFm : Measurable F := measurable_const.add (Finset.measurable_sum _ fun m _ =>
      measurable_const.mul (ENNReal.measurable_ofReal.comp ((hξm m).pow_const 4)))
    have hpt : ∀ w, (⨆ t : {t : ℝ≥0 // 0 < t ∧ t ≤ T ∧
        (t : WithTop ℝ≥0) ≤ EthierKurtz.diffusionExit (Xc f N l) r w},
        ENNReal.ofReal (‖Xc f N l t.val w -
          Function.leftLim (fun s => Xc f N l s w) t.val‖ ^ 2)) ≤ F w := by
      intro w
      refine iSup_le fun t => ?_
      set S4 := ∑ m ∈ Finset.range M, ξ m w ^ 4 / a with hS4
      have hS40 : 0 ≤ S4 := Finset.sum_nonneg fun m _ => by positivity
      have hjump : ‖Xc f N l t.val w - Function.leftLim (fun s => Xc f N l s w) t.val‖ ≤
          Real.sqrt σ2 * Real.sqrt (a + S4) :=
        jump_le (fun m => toE1 (first (chain f N l m w))) N hN0 t.1 t.2.1 _ (by positivity)
          (fun m _ hm => by
            rw [toE1_sub, norm_toE1]
            refine (incr_le N hN0 l m w).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
            apply Real.abs_le_sqrt
            have hmM : m ∈ Finset.range M := by
              rw [Finset.mem_range]
              have : ⌊(N : ℝ≥0) * t.1⌋₊ ≤ M := Nat.floor_le_floor (mul_le_mul_right t.2.2.1 _)
              omega
            have := Finset.single_le_sum (f := fun m => ξ m w ^ 4 / a)
              (fun m _ => by positivity) hmM
            have h2 := sq_le_aux (ξ m w) a ha0
            linarith)
      calc ENNReal.ofReal (‖Xc f N l t.val w -
            Function.leftLim (fun s => Xc f N l s w) t.val‖ ^ 2)
          ≤ ENNReal.ofReal ((Real.sqrt σ2 * Real.sqrt (a + S4)) ^ 2) :=
            ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hjump 2)
        _ = ENNReal.ofReal (σ2 * a + ∑ m ∈ Finset.range M, σ2 / a * ξ m w ^ 4) := by
            congr 1
            rw [mul_pow, Real.sq_sqrt hσ0, Real.sq_sqrt (by positivity), mul_add, hS4,
              Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun m _ => ?_
            ring
        _ = F w := by
            rw [ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun m _ => by positivity),
              ENNReal.ofReal_sum_of_nonneg (fun m _ => by positivity)]
            simp only [hF]
            congr 1
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [ENNReal.ofReal_mul (by positivity)]
    have hFint : ∫⁻ w, F w ∂(chainLaw f N) =
        ENNReal.ofReal (σ2 * a) + M * (ENNReal.ofReal (σ2 / a) * K4) := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      have hsum : ∫⁻ w, ∑ m ∈ Finset.range M, ENNReal.ofReal (σ2 / a) * ENNReal.ofReal (ξ m w ^ 4)
          ∂(chainLaw f N) = ∑ m ∈ Finset.range M,
          ∫⁻ w, ENNReal.ofReal (σ2 / a) * ENNReal.ofReal (ξ m w ^ 4) ∂(chainLaw f N) :=
        lintegral_finset_sum _ (fun m _ =>
          measurable_const.mul (ENNReal.measurable_ofReal.comp ((hξm m).pow_const 4)))
      rw [hsum]
      congr 1
      rw [Finset.sum_congr rfl (g := fun _ => ENNReal.ofReal (σ2 / a) * K4), Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
      intro m _
      refine (lintegral_const_mul _ (f := fun w => ENNReal.ofReal (ξ m w ^ 4))
        (ENNReal.measurable_ofReal.comp ((hξm m).pow_const 4))).trans ?_
      congr 1
      have := lintegral_map (μ := chainLaw f N)
        (ENNReal.measurable_ofReal.comp (measurable_id.pow_const 4) :
          Measurable fun z : ℝ => ENNReal.ofReal (z ^ 4)) (hξm m)
      rw [show ξ m = fun w : Omega N => (w.2 m).1 ⟨0, hN0⟩ from rfl, xi_law hf N hN0 m] at this
      exact this.symm
    have hMT : (M : ℝ) ≤ N * T := by
      have : (M : ℝ≥0) ≤ N * T := Nat.floor_le zero_le
      exact_mod_cast this
    obtain ⟨r1, r2⟩ := real_aux N hN l T M hMT
    unfold EthierKurtz.expectedStoppedMaxJump
    calc _ ≤ ∫⁻ w, F w ∂(condLaw f N k) := lintegral_mono hpt
      _ ≤ c0 * ∫⁻ w, F w ∂(chainLaw f N) := lintegral_condLaw_le N k F
      _ ≤ _ := by
        rw [hFint, ← mul_assoc (M : ℝ≥0∞)]
        gcongr
        all_goals first
          | exact ENNReal.ofReal_le_ofReal r1
          | (rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
             exact ENNReal.ofReal_le_ofReal r2)
  have he : Tendsto (fun n => 2 * l ^ 2 / Real.sqrt (dimN n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp tendsto_dimN))
  have hK4 : K4 ≠ ∞ := gauss4_lt.ne
  have hlim : Tendsto (fun n => c0 * (ENNReal.ofReal (2 * l ^ 2 / Real.sqrt (dimN n)) +
      ENNReal.ofReal (T * (2 * l ^ 2 / Real.sqrt (dimN n))) * K4)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ENNReal.ofReal (2 * l ^ 2 / Real.sqrt (dimN n))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal he
    have h2 : Tendsto (fun n => ENNReal.ofReal (T * (2 * l ^ 2 / Real.sqrt (dimN n)))) atTop
        (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := (T : ℝ))).mul he)
    have h3 := ENNReal.Tendsto.mul_const h2 (Or.inr hK4)
    have h4 := h1.add h3
    have h5 := ENNReal.Tendsto.const_mul h4
      (Or.inr (ENNReal.inv_ne_top.2 (cellMass_pos hf k).ne'))
    simpa using h5
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n => zero_le) hb

end C
end Roberts1997.RWM



open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace Roberts1997.RWM

variable {f : ℝ → ℝ}

theorem hXjump (hf : IsRegularTarget f) (l : ℝ) (hl : 0 < l) (k : ℤ)
    (r : ℝ) (hr : 0 < r) (T : ℝ≥0) (hT : 0 < T) :
    Tendsto (fun n => EthierKurtz.expectedStoppedMaxJump (condLaw f (dimN n) k)
      (Xc f (dimN n) l) 2 T (EthierKurtz.diffusionExit (Xc f (dimN n) l) r))
      atTop (𝓝 0) := C.hXjump_C hf l k r T

theorem hBjump (hf : IsRegularTarget f) (l : ℝ) (hl : 0 < l) (k : ℤ)
    (r : ℝ) (hr : 0 < r) (T : ℝ≥0) (hT : 0 < T) :
    Tendsto (fun n => EthierKurtz.expectedStoppedMaxJump (condLaw f (dimN n) k)
      (Bc f (dimN n) l) 2 T (EthierKurtz.diffusionExit (Xc f (dimN n) l) r))
      atTop (𝓝 0) := C.hBjump_C hf l hl k r T

theorem hAjump (hf : IsRegularTarget f) (l : ℝ) (hl : 0 < l) (k : ℤ)
    (r : ℝ) (hr : 0 < r) (T : ℝ≥0) (hT : 0 < T) (i j : Fin 1) :
    Tendsto (fun n => EthierKurtz.expectedStoppedMaxJump (condLaw f (dimN n) k)
      (fun t w => Ac f (dimN n) l t w i j) 1 T
      (EthierKurtz.diffusionExit (Xc f (dimN n) l) r)) atTop (𝓝 0) := C.hAjump_C hf l k r T i j

theorem hBconv (hf : IsRegularTarget f) (l : ℝ) (hl : 0 < l) (k : ℤ)
    (r : ℝ) (hr : 0 < r) (T : ℝ≥0) (hT : 0 < T) (i : Fin 1) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => condLaw f (dimN n) k {w | ENNReal.ofReal ε ≤
      EthierKurtz.diffusionDiscrepancy (Xc f (dimN n) l)
        (fun t w => Bc f (dimN n) l t w i) (fun x => bE f l x i) T
        (EthierKurtz.diffusionExit (Xc f (dimN n) l) r) w}) atTop (𝓝 0) := by
  have hfc : Continuous f := hf.contDiff.continuous
  have hdc : Continuous (deriv f) := hf.contDiff.continuous_deriv (by norm_num)
  have hc'c : Continuous (fun v => speed f l / 2 * (deriv f v / f v)) :=
    continuous_const.mul (hdc.div hfc fun v => (hf.pos v).ne')
  obtain ⟨Cb, hCb⟩ := (isCompact_Icc (a := -r) (b := r)).exists_bound_of_continuousOn
    hc'c.continuousOn
  obtain ⟨Cm, hC⟩ := stepMean_bound hf l hl r
  refine C.conv_generic hf l k r T ε hε (fun N => stepMean f N l)
    (fun N => stepMean_measurable hf N l) (fun x => bE f l x i)
    (fun v => speed f l / 2 * (deriv f v / f v)) (fun v => rfl) hc'c.measurable (max Cb 0)
    (le_max_right _ _) (fun v hv => ?_) Cm (fun N hN x hx => ?_) (drift_L1 hf l hl r)
    (fun N t w => Bc f N l t w i) (fun N t w => rfl)
  · have := hCb v (abs_le.1 hv)
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  · have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have := hC N hN x hx
    rw [abs_mul, abs_of_pos hNr]
    calc (N : ℝ) * |stepMean f N l x| ≤ N * (Cm / N) := mul_le_mul_of_nonneg_left this hNr.le
      _ = Cm := by field_simp

theorem hAconv (hf : IsRegularTarget f) (l : ℝ) (hl : 0 < l) (k : ℤ)
    (r : ℝ) (hr : 0 < r) (T : ℝ≥0) (hT : 0 < T) (i j : Fin 1) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => condLaw f (dimN n) k {w | ENNReal.ofReal ε ≤
      EthierKurtz.diffusionDiscrepancy (Xc f (dimN n) l)
        (fun t w => Ac f (dimN n) l t w i j) (fun x => aE f l x i j) T
        (EthierKurtz.diffusionExit (Xc f (dimN n) l) r) w}) atTop (𝓝 0) := by
  refine C.conv_generic hf l k r T ε hε (fun N => stepVar f N l)
    (fun N => stepVar_measurable hf N l) (fun x => aE f l x i j)
    (fun _ => speed f l) (fun v => rfl) measurable_const |speed f l|
    (abs_nonneg _) (fun v _ => le_rfl) (2 * l ^ 2) (fun N hN x _ => ?_) (var_L1 hf l hl r)
    (fun N t w => Ac f N l t w i j) (fun N t w => rfl)
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  obtain ⟨h0, h1⟩ := stepVar_bounds hf l N hN x
  rw [abs_of_nonneg (mul_nonneg hNr.le h0)]
  calc (N : ℝ) * stepVar f N l x ≤ N * (2 * l ^ 2 / N) :=
        mul_le_mul_of_nonneg_left (h1.trans (C.sigmaSq_le N hN l)) hNr.le
    _ = 2 * l ^ 2 := by field_simp

end Roberts1997.RWM


