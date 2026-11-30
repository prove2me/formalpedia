-- Prove2me | Definitions.hex_d4.hex_85.Def_GevreyGibbsSep_QLibGrover
-- name    : GevreyGibbsSep_QLibGrover
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T13:15:15.33055+00:00
-- url     : https://prove2.me/theorems/d485d3ba-3dad-5190-a8dc-6e9e11a06c9c
-- title:
--   Amplitude amplification and first-success sampling
-- statement:
--   Exact amplitude amplification and the first-success post-processing.
--
--   1. **Grover.** Let $A$ be unitary, $s$ a unit vector, $K$ a closed subspace with projection $P_K$, and $G=A R_s A^{-1}R_K$ with $R$ the reflections. Then $P_K G^j A s=u\,P_K A s$ for a real $u$, and
--   $$\|P_K G^jAs\|^2=\sin^2\big((2j+1)\theta\big),\qquad \theta=\arcsin\|P_KAs\|.$$
--   2. **Schedule.** If $0<\theta\le\pi/4$ and $(2^{L+1}-1)\theta\ge\pi/4$, some depth $j=2^l-1$ with $l\le L$ has $\sin^2((2j+1)\theta)\ge\tfrac12$.
--   3. **First success.** For independent copies with laws $m_c$, outputting the first copy whose outcome is good gives an explicit law. If the good outcomes of the first $c_0$ copies have a common conditional law $\nu$, then for every set $S$ the output differs from any probability $\pi$ at $S$ by at most $|\nu(S)-\pi(S)|$ plus the probability that none of the first $c_0$ copies succeeds.
-- source:
--   arXiv:2608.24527, Provable Quantum-Classical Separation for Continuous Gibbs Sampling (STOC 2027 paper 68), Theorem 2 / Eq. (8): quantum upper bound via Grover-amplified rejection sampling; supporting library for the child theorem GevreyGibbsSep.quantum_upper_bound

import Mathlib

section
open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace GevreyGibbsSep.QG

section GroverSec

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

noncomputable def reflOff (K : Submodule ℂ H) [K.HasOrthogonalProjection] : H ≃ₗᵢ[ℂ] H :=
  (K.reflection).trans (LinearIsometryEquiv.neg ℂ)

theorem reflOff_apply (K : Submodule ℂ H) [K.HasOrthogonalProjection] (ψ : H) :
    reflOff K ψ = ψ - (2 : ℂ) • K.starProjection ψ := by
  simp only [reflOff, LinearIsometryEquiv.trans_apply, Submodule.reflection_apply]
  change -(2 • K.starProjection ψ - ψ) = _
  rw [two_smul, two_smul]; abel

noncomputable def groverIter (A : H ≃ₗᵢ[ℂ] H) (s : H) (K : Submodule ℂ H)
    [K.HasOrthogonalProjection] : H ≃ₗᵢ[ℂ] H :=
  (reflOff K).trans (A.symm.trans ((reflOff (ℂ ∙ s)).trans A))

theorem groverIter_apply (A : H ≃ₗᵢ[ℂ] H) (s : H) (hs : ‖s‖ = 1) (K : Submodule ℂ H)
    [K.HasOrthogonalProjection] (φ : H) :
    groverIter A s K φ = reflOff K φ - (2 : ℂ) • (⟪A s, reflOff K φ⟫_ℂ • A s) := by
  simp only [groverIter, LinearIsometryEquiv.trans_apply]
  rw [reflOff_apply (ℂ ∙ s), Submodule.starProjection_unit_singleton ℂ hs]
  rw [map_sub, map_smul, map_smul, LinearIsometryEquiv.apply_symm_apply]
  congr 2
  rw [← LinearIsometryEquiv.inner_map_map A s, LinearIsometryEquiv.apply_symm_apply]

noncomputable def coefUV (p : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 1)
  | j + 1 => ((2 * p - 1) * (coefUV p j).1 - 2 * (1 - p) * (coefUV p j).2,
              2 * p * (coefUV p j).1 + (2 * p - 1) * (coefUV p j).2)

theorem coefUV_trig (θ : ℝ) (j : ℕ) :
    (coefUV (Real.sin θ ^ 2) j).1 * Real.sin θ = (-1) ^ j * Real.sin ((2 * j + 1) * θ) ∧
    (coefUV (Real.sin θ ^ 2) j).2 * Real.cos θ = (-1) ^ j * Real.cos ((2 * j + 1) * θ) := by
  induction j with
  | zero => simp [coefUV]
  | succ j ih =>
    obtain ⟨h1, h2⟩ := ih
    have hx : (2 * ((j + 1 : ℕ) : ℝ) + 1) * θ = (2 * (j : ℝ) + 1) * θ + 2 * θ := by
      push_cast; ring
    rw [hx, Real.sin_add, Real.cos_add, Real.sin_two_mul, Real.cos_two_mul]
    have hc : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by rw [← Real.sin_sq_add_cos_sq θ]; ring
    constructor
    · simp only [coefUV]
      have : ((2 * Real.sin θ ^ 2 - 1) * (coefUV (Real.sin θ ^ 2) j).1 -
          2 * (1 - Real.sin θ ^ 2) * (coefUV (Real.sin θ ^ 2) j).2) * Real.sin θ
          = (2 * Real.sin θ ^ 2 - 1) * ((coefUV (Real.sin θ ^ 2) j).1 * Real.sin θ)
            - 2 * Real.sin θ * Real.cos θ * ((coefUV (Real.sin θ ^ 2) j).2 * Real.cos θ) := by
        rw [← hc]; ring
      rw [this, h1, h2, pow_succ]
      rw [show (2 * Real.cos θ ^ 2 - 1) = 1 - 2 * Real.sin θ ^ 2 by rw [hc]; ring]
      ring
    · simp only [coefUV]
      have : (2 * Real.sin θ ^ 2 * (coefUV (Real.sin θ ^ 2) j).1 +
          (2 * Real.sin θ ^ 2 - 1) * (coefUV (Real.sin θ ^ 2) j).2) * Real.cos θ
          = 2 * Real.sin θ * Real.cos θ * ((coefUV (Real.sin θ ^ 2) j).1 * Real.sin θ)
            + (2 * Real.sin θ ^ 2 - 1) * ((coefUV (Real.sin θ ^ 2) j).2 * Real.cos θ) := by
        ring
      rw [this, h1, h2, pow_succ]
      rw [show (2 * Real.cos θ ^ 2 - 1) = 1 - 2 * Real.sin θ ^ 2 by rw [hc]; ring]
      ring

theorem grover (A : H ≃ₗᵢ[ℂ] H) (s : H) (hs : ‖s‖ = 1) (K : Submodule ℂ H)
    [K.HasOrthogonalProjection] (j : ℕ) :
    ∃ u : ℝ, K.starProjection ((groverIter A s K)^[j] (A s)) = (u : ℂ) • K.starProjection (A s) ∧
      ‖K.starProjection ((groverIter A s K)^[j] (A s))‖ ^ 2
        = Real.sin ((2 * j + 1) * Real.arcsin ‖K.starProjection (A s)‖) ^ 2 := by
  set ψ := A s with hψ
  set g := K.starProjection ψ with hg
  set b := ψ - g with hb
  have hψn : ‖ψ‖ = 1 := by rw [hψ, LinearIsometryEquiv.norm_map, hs]
  have hgK : g ∈ K := K.starProjection_apply_mem ψ
  have hbK : b ∈ Kᗮ := K.sub_starProjection_mem_orthogonal ψ
  have hPg : K.starProjection g = g := (K.starProjection_eq_self_iff).2 hgK
  have hPb : K.starProjection b = 0 := (K.starProjection_apply_eq_zero_iff).2 hbK
  have hgb : ⟪g, b⟫_ℂ = 0 := Submodule.inner_right_of_mem_orthogonal hgK hbK
  have hbg : ⟪b, g⟫_ℂ = 0 := Submodule.inner_left_of_mem_orthogonal hgK hbK
  set p := ‖g‖ ^ 2 with hp
  have hψgb : ψ = g + b := by rw [hb]; abel
  have hnorm : ‖g‖ ^ 2 + ‖b‖ ^ 2 = 1 := by
    have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero g b hgb
    rw [← hψgb, hψn] at this
    nlinarith
  have hgg : ⟪g, g⟫_ℂ = ((p : ℝ) : ℂ) := by
    rw [hp, inner_self_eq_norm_sq_to_K]; norm_cast
  have hbb : ⟪b, b⟫_ℂ = ((1 - p : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    have : ‖b‖ ^ 2 = 1 - p := by rw [hp]; linarith
    rw [← this]; norm_cast

  have step : ∀ u v : ℝ, groverIter A s K ((u : ℂ) • g + (v : ℂ) • b)
      = (((2 * p - 1) * u - 2 * (1 - p) * v : ℝ) : ℂ) • g
        + ((2 * p * u + (2 * p - 1) * v : ℝ) : ℂ) • b := by
    intro u v
    rw [groverIter_apply A s hs K]
    have hR : reflOff K ((u : ℂ) • g + (v : ℂ) • b) = (-(u : ℂ)) • g + (v : ℂ) • b := by
      rw [reflOff_apply, map_add, map_smul, map_smul, hPg, hPb, smul_zero, add_zero]
      module
    rw [hR, ← hψ, hψgb]
    simp only [inner_add_left, inner_add_right, inner_smul_right, hgg, hbb, hgb, hbg]
    push_cast
    module
  have iter : ∀ j : ℕ, (groverIter A s K)^[j] ψ
      = ((coefUV p j).1 : ℂ) • g + ((coefUV p j).2 : ℂ) • b := by
    intro j
    induction j with
    | zero => simp [coefUV, hψgb]
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, step]
      simp [coefUV]
  refine ⟨(coefUV p j).1, ?_, ?_⟩
  · rw [iter j, map_add, map_smul, map_smul, hPg, hPb, smul_zero, add_zero]
  · rw [iter j, map_add, map_smul, map_smul, hPg, hPb, smul_zero, add_zero, norm_smul]
    have hg1 : ‖g‖ ≤ 1 := by nlinarith [sq_nonneg ‖b‖, norm_nonneg g]
    set θ := Real.arcsin ‖g‖ with hθ
    have hsin : Real.sin θ = ‖g‖ := Real.sin_arcsin (by linarith [norm_nonneg g]) hg1
    have hpθ : p = Real.sin θ ^ 2 := by rw [hsin]
    have := (coefUV_trig θ j).1
    rw [← hpθ] at this
    rw [mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← hsin, ← mul_pow, this,
      mul_pow, ← pow_mul, show (j * 2 : ℕ) = 2 * j by ring, pow_mul]
    norm_num

end GroverSec

theorem sin_sq_ge_half (x : ℝ) (h1 : Real.pi / 4 ≤ x) (h2 : x ≤ 3 * Real.pi / 4) :
    1 / 2 ≤ Real.sin x ^ 2 := by
  have hpi := Real.pi_pos
  have key : Real.sin (Real.pi / 4) ≤ Real.sin x := by
    rcases le_total x (Real.pi / 2) with h | h
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h h1
    · rw [← Real.sin_pi_sub x]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have h0 : 0 ≤ Real.sin (Real.pi / 4) := by rw [Real.sin_pi_div_four]; positivity
  have : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith

theorem schedule (θ : ℝ) (hθ : 0 < θ) (hθ4 : θ ≤ Real.pi / 4) (L : ℕ)
    (hL : Real.pi / 4 ≤ (2 ^ (L + 1) - 1 : ℝ) * θ) :
    ∃ l ≤ L, 1 / 2 ≤ Real.sin ((2 * ((2 ^ l - 1 : ℕ) : ℝ) + 1) * θ) ^ 2 := by
  classical
  have hex : ∃ l, Real.pi / 4 ≤ (2 ^ (l + 1) - 1 : ℝ) * θ := ⟨L, hL⟩
  set l := Nat.find hex with hl
  have hlL : l ≤ L := Nat.find_min' hex hL
  have hspec : Real.pi / 4 ≤ (2 ^ (l + 1) - 1 : ℝ) * θ := Nat.find_spec hex
  refine ⟨l, hlL, ?_⟩
  have hcast : (2 * ((2 ^ l - 1 : ℕ) : ℝ) + 1) = (2 ^ (l + 1) - 1 : ℝ) := by
    rw [Nat.cast_sub (Nat.one_le_two_pow), Nat.cast_pow]; push_cast; ring
  rw [hcast]
  apply sin_sq_ge_half _ hspec
  rcases Nat.eq_zero_or_pos l with h0 | hpos
  · rw [h0]; norm_num; linarith [Real.pi_pos]
  · have hmin : ¬ Real.pi / 4 ≤ (2 ^ (l - 1 + 1) - 1 : ℝ) * θ :=
      Nat.find_min hex (by omega)
    rw [show l - 1 + 1 = l by omega] at hmin
    push Not at hmin
    have h2l : (2 : ℝ) ≤ 2 ^ l := by
      have : (2 : ℝ) ^ 1 ≤ 2 ^ l := pow_le_pow_right₀ (by norm_num) hpos
      simpa using this
    have : (2 ^ (l + 1) - 1 : ℝ) ≤ 3 * (2 ^ l - 1) := by rw [pow_succ]; linarith
    nlinarith

noncomputable def firstSucc {Q X : Type} [MeasurableSpace X] (good : Q → Prop) [DecidablePred good]
    (out : Q → ProbabilityMeasure X) (garb : ProbabilityMeasure X) :
    {C : ℕ} → (Fin C → Q) → ProbabilityMeasure X
  | 0, _ => garb
  | _ + 1, w => if good (w 0) then out (w 0) else firstSucc good out garb (Fin.tail w)

theorem tsum_pi_fin {Q : Type} : ∀ {C : ℕ} (f : Fin C → Q → ℝ≥0∞),
    ∑' w : Fin C → Q, ∏ c, f c (w c) = ∏ c, ∑' q, f c q
  | 0, f => by simp
  | C + 1, f => by
    rw [← (Fin.consEquiv (fun _ : Fin (C + 1) => Q)).tsum_eq, ENNReal.tsum_prod']
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    rw [tsum_pi_fin (fun c => f c.succ)]

theorem firstSucc_law {Q X : Type} [MeasurableSpace X] (good : Q → Prop) [DecidablePred good]
    (out : Q → ProbabilityMeasure X) (garb : ProbabilityMeasure X) :
    ∀ {C : ℕ} (m : Fin C → Q → ℝ≥0∞), (∀ c, ∑' q, m c q = 1) → ∀ (S : Set X),
    ∑' w : Fin C → Q, (∏ c, m c (w c)) * (firstSucc good out garb w : Measure X) S
      = ∑ c : Fin C, (∏ c' ∈ Finset.univ.filter (· < c),
            (1 - ∑' q, if good q then m c' q else 0)) *
          (∑' q, if good q then m c q * (out q : Measure X) S else 0)
        + (∏ c, (1 - ∑' q, if good q then m c q else 0)) * (garb : Measure X) S
  | 0, m, _, S => by simp [firstSucc]
  | C + 1, m, hm, S => by
    have IH := firstSucc_law good out garb (fun c => m c.succ) (fun c => hm c.succ) S
    rw [← (Fin.consEquiv (fun _ : Fin (C + 1) => Q)).tsum_eq, ENNReal.tsum_prod']
    have htail : ∀ (a : Q) (b : Fin C → Q),
        Fin.tail ((Fin.consEquiv fun _ : Fin (C + 1) => Q) (a, b)) = b := fun a b => by
      simp [Fin.consEquiv]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      firstSucc, htail]

    have hsplit : ∀ (q : Q) (w : Fin C → Q),
        m 0 q * (∏ i : Fin C, m i.succ (w i)) *
          ((if good q then out q else firstSucc good out garb w : ProbabilityMeasure X) :
            Measure X) S
        = (if good q then m 0 q * (out q : Measure X) S else 0) * (∏ i : Fin C, m i.succ (w i))
          + (if good q then 0 else m 0 q) *
            ((∏ i : Fin C, m i.succ (w i)) * (firstSucc good out garb w : Measure X) S) := by
      intro q w
      by_cases hq : good q <;> simp [hq] <;> ring
    simp_rw [hsplit]
    simp_rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    rw [IH, tsum_pi_fin (fun c => m c.succ), Finset.prod_eq_one (fun c _ => hm c.succ), mul_one]

    set P0 := ∑' q, if good q then m 0 q else 0 with hP0
    have hbad : ∑' q, (if good q then 0 else m 0 q) = 1 - P0 := by
      have h1 : ∑' q, m 0 q = P0 + ∑' q, (if good q then 0 else m 0 q) := by
        rw [hP0, ← ENNReal.tsum_add]; congr 1; funext q; by_cases hq : good q <;> simp [hq]
      have hP0le : P0 ≠ ⊤ := by
        have : P0 ≤ 1 := by rw [← hm 0, hP0]; exact ENNReal.tsum_le_tsum fun q => by
                              by_cases hq : good q <;> simp [hq]
        exact ne_top_of_le_ne_top ENNReal.one_ne_top this
      rw [hm 0] at h1
      rw [h1, ENNReal.add_sub_cancel_left hP0le]
    rw [hbad]

    rw [Fin.sum_univ_succ]
    have hfilt0 : (Finset.univ.filter (· < (0 : Fin (C + 1)))) = ∅ := by
      ext c; simp
    rw [hfilt0, Finset.prod_empty, one_mul]
    have hfilt : ∀ c : Fin C, ∏ c' ∈ Finset.univ.filter (· < c.succ),
        (1 - ∑' q, if good q then m c' q else 0)
        = (1 - P0) * ∏ c' ∈ Finset.univ.filter (· < c),
          (1 - ∑' q, if good q then m c'.succ q else 0) := by
      intro c
      rw [Finset.prod_filter, Finset.prod_filter, Fin.prod_univ_succ]
      rw [if_pos (Fin.succ_pos c)]
      simp_rw [Fin.succ_lt_succ_iff]
      rfl
    simp_rw [hfilt]
    rw [mul_add, Finset.mul_sum]
    simp_rw [mul_assoc]
    ring

theorem telescope {C : ℕ} (p : Fin C → ℝ) :
    ∀ k : ℕ, k ≤ C →
    ∑ c ∈ Finset.univ.filter (fun c : Fin C => c.val < k),
        (∏ c' ∈ Finset.univ.filter (· < c), (1 - p c')) * p c
      + ∏ c ∈ Finset.univ.filter (fun c : Fin C => c.val < k), (1 - p c) = 1
  | 0, _ => by simp
  | k + 1, hk => by
    have IH := telescope p k (by omega)
    have hins : Finset.univ.filter (fun c : Fin C => c.val < k + 1)
        = insert ⟨k, by omega⟩ (Finset.univ.filter (fun c : Fin C => c.val < k)) := by
      ext c; simp [Fin.ext_iff]; omega
    have hnot : (⟨k, by omega⟩ : Fin C) ∉ Finset.univ.filter (fun c : Fin C => c.val < k) := by
      simp
    have hlt : Finset.univ.filter (· < (⟨k, by omega⟩ : Fin C))
        = Finset.univ.filter (fun c : Fin C => c.val < k) := by
      ext c; simp [Fin.lt_def]
    rw [hins, Finset.sum_insert hnot, Finset.prod_insert hnot, hlt]
    linarith [IH]

theorem firstSucc_tv {Q X : Type} [MeasurableSpace X] (good : Q → Prop) [DecidablePred good]
    (out : Q → ProbabilityMeasure X) (garb : ProbabilityMeasure X) {C : ℕ}
    (m : Fin C → Q → ℝ≥0∞) (hm : ∀ c, ∑' q, m c q = 1) (S : Set X)
    (c₀ : ℕ) (hc₀ : c₀ ≤ C) (ν π : Measure X) [IsProbabilityMeasure ν] [IsProbabilityMeasure π]
    (hgood : ∀ c : Fin C, c.val < c₀ →
      (∑' q, if good q then m c q * (out q : Measure X) S else 0)
        = (∑' q, if good q then m c q else 0) * ν S) :
    |(∑' w : Fin C → Q, (∏ c, m c (w c)) * (firstSucc good out garb w : Measure X) S).toReal
        - (π S).toReal|
      ≤ |(ν S).toReal - (π S).toReal|
        + ∏ c ∈ Finset.univ.filter (fun c : Fin C => c.val < c₀),
            (1 - (∑' q, if good q then m c q else 0).toReal) := by
  rw [firstSucc_law good out garb m hm S]
  set P : Fin C → ℝ≥0∞ := fun c => ∑' q, if good q then m c q else 0 with hPdef
  set B : Fin C → ℝ≥0∞ := fun c => ∑' q, if good q then m c q * (out q : Measure X) S else 0
    with hBdef
  have hP1 : ∀ c, P c ≤ 1 := fun c => by
    rw [← hm c]; exact ENNReal.tsum_le_tsum fun q => by by_cases hq : good q <;> simp [hq]
  have hBP : ∀ c, B c ≤ P c := fun c => ENNReal.tsum_le_tsum fun q => by
    by_cases hq : good q
    · simp only [hq, if_true]
      calc m c q * (out q : Measure X) S ≤ m c q * 1 := by gcongr; exact prob_le_one
        _ = m c q := mul_one _
    · simp [hq]
  have hPfin : ∀ c, P c ≠ ⊤ := fun c => ne_top_of_le_ne_top ENNReal.one_ne_top (hP1 c)
  have hBfin : ∀ c, B c ≠ ⊤ := fun c => ne_top_of_le_ne_top (hPfin c) (hBP c)
  set p : Fin C → ℝ := fun c => (P c).toReal with hpdef
  set b : Fin C → ℝ := fun c => (B c).toReal with hbdef
  have hp0 : ∀ c, 0 ≤ p c := fun c => ENNReal.toReal_nonneg
  have hp1 : ∀ c, p c ≤ 1 := fun c => by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hP1 c)
  have hb0 : ∀ c, 0 ≤ b c := fun c => ENNReal.toReal_nonneg
  have hbp : ∀ c, b c ≤ p c := fun c => ENNReal.toReal_mono (hPfin c) (hBP c)
  have hsub : ∀ c, (1 - P c).toReal = 1 - p c := fun c => by
    rw [ENNReal.toReal_sub_of_le (hP1 c) ENNReal.one_ne_top]; simp [hpdef]
  have hsubfin : ∀ c, 1 - P c ≠ ⊤ := fun c => ENNReal.sub_ne_top ENNReal.one_ne_top

  have hconv : (∑ c : Fin C, (∏ c' ∈ Finset.univ.filter (· < c), (1 - P c')) * B c
      + (∏ c, (1 - P c)) * (garb : Measure X) S).toReal
      = ∑ c : Fin C, (∏ c' ∈ Finset.univ.filter (· < c), (1 - p c')) * b c
        + (∏ c, (1 - p c)) * ((garb : Measure X) S).toReal := by
    rw [ENNReal.toReal_add (ENNReal.sum_ne_top.2 fun c _ => ENNReal.mul_ne_top
        (ENNReal.prod_ne_top fun c' _ => hsubfin c') (hBfin c))
      (ENNReal.mul_ne_top (ENNReal.prod_ne_top fun c' _ => hsubfin c') (measure_ne_top _ _)),
      ENNReal.toReal_sum (fun c _ => ENNReal.mul_ne_top
        (ENNReal.prod_ne_top fun c' _ => hsubfin c') (hBfin c)), ENNReal.toReal_mul,
      ENNReal.toReal_prod]
    simp_rw [ENNReal.toReal_mul, ENNReal.toReal_prod, hsub]
    rfl
  rw [hconv]
  set w : Fin C → ℝ := fun c => ∏ c' ∈ Finset.univ.filter (· < c), (1 - p c') with hwdef
  have hw0 : ∀ c, 0 ≤ w c := fun c => Finset.prod_nonneg fun c' _ => by linarith [hp1 c']
  set g := ((garb : Measure X) S).toReal with hgdef
  have hg0 : 0 ≤ g := ENNReal.toReal_nonneg
  have hg1 : g ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := (garb : Measure X)) (s := S))
    simpa using this
  set v := (ν S).toReal with hvdef
  set pv := (π S).toReal with hpvdef
  have hv0 : 0 ≤ v := ENNReal.toReal_nonneg
  have hv1 : v ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := ν) (s := S))
  have hpv0 : 0 ≤ pv := ENNReal.toReal_nonneg
  have hpv1 : pv ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := π) (s := S))
  have hbgood : ∀ c : Fin C, c.val < c₀ → b c = p c * v := fun c hc => by
    have := hgood c hc
    simp only [hbdef, hpdef, hvdef]
    rw [show B c = P c * ν S from this, ENNReal.toReal_mul]

  set F := Finset.univ.filter (fun c : Fin C => c.val < c₀) with hF
  set r := ∏ c ∈ F, (1 - p c) with hr
  have hfull := telescope p C le_rfl
  have hpre := telescope p c₀ hc₀
  have hFuniv : Finset.univ.filter (fun c : Fin C => c.val < C) = Finset.univ := by
    ext c; simp
  rw [hFuniv] at hfull
  have hsplit : ∀ f : Fin C → ℝ, ∑ c, f c = ∑ c ∈ F, f c + ∑ c ∈ Finset.univ.filter
      (fun c : Fin C => ¬ c.val < c₀), f c := fun f => by
    rw [hF, Finset.sum_filter_add_sum_filter_not]
  rw [hsplit (fun c => w c * b c)]
  rw [hsplit (fun c => w c * p c)] at hfull
  have hprefix : ∑ c ∈ F, w c * b c = (∑ c ∈ F, w c * p c) * v := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro c hc
    rw [hF, Finset.mem_filter] at hc
    rw [hbgood c hc.2]; ring
  rw [hprefix]
  set a := ∑ c ∈ F, w c * p c with ha
  set Rr := ∑ c ∈ Finset.univ.filter (fun c : Fin C => ¬ c.val < c₀), w c * b c
    + (∏ c, (1 - p c)) * g with hRr
  have hwn0 : 0 ≤ ∏ c, (1 - p c) := Finset.prod_nonneg fun c _ => by linarith [hp1 c]
  have hR0 : 0 ≤ Rr := by
    apply add_nonneg (Finset.sum_nonneg fun c _ => mul_nonneg (hw0 c) (hb0 c))
      (mul_nonneg hwn0 hg0)
  have hRle : Rr ≤ r := by
    have h1 : ∑ c ∈ Finset.univ.filter (fun c : Fin C => ¬ c.val < c₀), w c * b c
        ≤ ∑ c ∈ Finset.univ.filter (fun c : Fin C => ¬ c.val < c₀), w c * p c :=
      Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hbp c) (hw0 c)
    have h2 : (∏ c, (1 - p c)) * g ≤ ∏ c, (1 - p c) := by nlinarith
    have : a + r = 1 := hpre
    linarith
  have har : a + r = 1 := hpre
  have hr0 : 0 ≤ r := Finset.prod_nonneg fun c _ => by linarith [hp1 c]
  have ha0 : 0 ≤ a := Finset.sum_nonneg fun c _ => mul_nonneg (hw0 c) (hp0 c)

  have h1 : |a * (v - pv)| ≤ |v - pv| := by
    rw [abs_mul, abs_of_nonneg ha0]
    have : a ≤ 1 := by linarith
    nlinarith [abs_nonneg (v - pv)]
  have h2 : |Rr - r * pv| ≤ r := by
    rw [abs_le]; constructor <;> nlinarith
  calc _ = |a * (v - pv) + (Rr - r * pv)| := by
        congr 1; rw [hRr]; linear_combination pv * har
    _ ≤ |a * (v - pv)| + |Rr - r * pv| := abs_add_le _ _
    _ ≤ |v - pv| + r := add_le_add h1 h2

end GevreyGibbsSep.QG
end


