-- Prove2me | solution 1 for SmithRegenerative.Moments.Supplement.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:56:11.137189+00:00
-- url     : https://prove2.me/submissions/d15df923-cea5-41a5-b9e9-e641e0959b96

import Mathlib
import Definitions.hex_b5.hex_dc.Def_SmithRegenerative_Moments_Supplement_Equilibrium

open SmithRegenerative
open SmithRegenerative.Moments
open SmithRegenerative.Moments.Supplement

open MeasureTheory Filter Topology
set_option maxHeartbeats 0

/-- Smith (1955), Theorem 3, p. 16, (3·5·1)–(3·5·2), corrected span factor.
Formalization Note: arbitrary maximal span w>0, arbitrary real phase 0≤ξ<w, and
summability only of the sampled kernel. The finite delay is supported on the same unshifted lattice
(its own nondegenerate span is an integral multiple of w). Infinite cycle mean gives zero. Printed 1/μ is corrected to w/μ:
cycles and delay identically 2 with constant state give actual limit 1, not 1/2.
This is a change of units, with no excluded cases. -/
theorem solution {Ω X Z : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (E : Equilibrium Ω X Z) (z : Z) (A : Set X) (hA : A ∈ E.sets)
    (w ξ : ℝ) (hF : HasPeriod E.F w)
    (hK : OnLattice (E.K z) w)
    (hcertain : E.K z (Set.Iio ⊤) = 1)
    (hphase : 0 ≤ ξ ∧ ξ < w)
    (hsum : Summable (fun p : ℕ => kernel E A ((p : ℝ) * w + ξ))) :
    (extendedMean E.F = ⊤ →
      Tendsto (fun p : ℕ => (E.P z {ω | E.x ((p : ℝ) * w + ξ) ω ∈ A}).toReal)
        atTop (𝓝 0)) ∧
    (extendedMean E.F ≠ ⊤ →
      Tendsto (fun p : ℕ => (E.P z {ω | E.x ((p : ℝ) * w + ξ) ω ∈ A}).toReal)
        atTop (𝓝 (w / (extendedMean E.F).toReal *
          ∑' p : ℕ, kernel E A ((p : ℝ) * w + ξ)))) := by
            (
            set c : ℝ := w / (extendedMean E.F).toReal with hc
            set kk : ℕ → ℝ := fun q => kernel E A ((q : ℝ) * w + ξ) with hkk
            set u : ℕ → ℝ := fun k => ∑' n : ℕ,
              (E.P z {ω | extEpoch E.τ n ω = ENNReal.ofReal ((k : ℝ) * w)}).toReal with hu
            set a : ℕ → ℝ := fun p => (E.P z {ω | E.x ((p : ℝ) * w + ξ) ω ∈ A}).toReal with ha
            set d : ℕ → ℝ := fun p => (E.P z {ω | ENNReal.ofReal ((p : ℝ) * w + ξ) < E.τ 0 ω}).toReal
              with hd
            have hkk0 : ∀ q, 0 ≤ kk q := by
              intro q
              have hv : 0 ≤ (q : ℝ) * w + ξ := by
                exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) hF.1.le) hphase.1
              have h1 := (E.probability_φ A hA _ hv).1
              exact mul_nonneg h1 ENNReal.toReal_nonneg
            have hpairREQ : (∀ k : ℕ, Summable (fun n : ℕ =>
                (E.P z {ω | extEpoch E.τ n ω = ENNReal.ofReal ((k : ℝ) * w)}).toReal)) ∧
                (∀ k, u k = (E.K z {ENNReal.ofReal ((k : ℝ) * w)}).toReal +
                ∑ j ∈ Finset.range (k + 1), (E.F {ENNReal.ofReal ((j : ℝ) * w)}).toReal * u (k - j)) := by
              have hS : ∀ n ω, extEpoch E.τ (n + 1) ω = extEpoch E.τ n ω + E.τ (n + 1) ω := by
                intro n ω; simp only [extEpoch]; rw [Finset.sum_range_succ]
              have hw := hF.1
              have hind : ∀ n, ProbabilityTheory.IndepFun (fun ω => extEpoch E.τ n ω) (E.τ (n + 1)) (E.P z) := by
                intro n
                have h := (E.independent z).indepFun_finsetSum_of_notMem E.measurable
                  (s := Finset.range (n + 1)) (i := n + 1) (by simp)
                convert h using 1
                ext ω; simp [extEpoch, Finset.sum_apply]
              have hSmeas : ∀ n, Measurable (fun ω => extEpoch E.τ n ω) := by
                intro n
                simp only [extEpoch]
                exact Finset.measurable_sum _ (fun i _ => E.measurable i)
              have hlatτ : ∀ n, ∀ᵐ ω ∂E.P z, E.τ (n + 1) ω = ⊤ ∨ ∃ j : ℕ, E.τ (n + 1) ω = ENNReal.ofReal ((j : ℝ) * w) := by
                intro n
                have h := hF.2.1
                rw [← E.cycle_law z n] at h
                exact ae_of_ae_map (E.measurable (n + 1)).aemeasurable h
              have harith : ∀ (s : ENNReal) (j k : ℕ), s + ENNReal.ofReal ((j : ℝ) * w) = ENNReal.ofReal ((k : ℝ) * w) ↔
                  j ≤ k ∧ s = ENNReal.ofReal (((k - j : ℕ) : ℝ) * w) := by
                intro s j k
                constructor
                · intro h
                  have hs : s ≠ ⊤ := by
                    intro hs; rw [hs, top_add] at h; exact ENNReal.ofReal_ne_top h.symm
                  have h2 := congrArg ENNReal.toReal h
                  rw [ENNReal.toReal_add hs ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity),
                    ENNReal.toReal_ofReal (by positivity)] at h2
                  have hs0 : 0 ≤ s.toReal := ENNReal.toReal_nonneg
                  have hjk : j ≤ k := by
                    by_contra hc
                    push_neg at hc
                    have : (k : ℝ) + 1 ≤ j := by exact_mod_cast hc
                    nlinarith
                  refine ⟨hjk, ?_⟩
                  rw [← ENNReal.ofReal_toReal hs]
                  congr 1
                  rw [Nat.cast_sub hjk]; linarith
                · rintro ⟨hjk, rfl⟩
                  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
                  congr 1
                  rw [Nat.cast_sub hjk]; ring
              have hinj : Function.Injective (fun n : ℕ => ENNReal.ofReal ((n : ℝ) * w)) := by
                intro m n hmn
                have h1 := congrArg ENNReal.toReal hmn
                simp only at h1
                rw [ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) hF.1.le),
                  ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) hF.1.le)] at h1
                have := mul_right_cancel₀ hF.1.ne' h1
                exact_mod_cast this
              have := E.probability z
              have hstep : ∀ n k : ℕ, E.P z {ω | extEpoch E.τ (n + 1) ω = ENNReal.ofReal ((k : ℝ) * w)} =
                  ∑ j ∈ Finset.range (k + 1), E.F {ENNReal.ofReal ((j : ℝ) * w)} *
                    E.P z {ω | extEpoch E.τ n ω = ENNReal.ofReal (((k - j : ℕ) : ℝ) * w)} := by
                intro n k
                have hae : {ω | extEpoch E.τ (n + 1) ω = ENNReal.ofReal ((k : ℝ) * w)} =ᵐ[E.P z]
                    ⋃ j ∈ Finset.range (k + 1), ((fun ω => extEpoch E.τ n ω) ⁻¹'
                      {ENNReal.ofReal (((k - j : ℕ) : ℝ) * w)} ∩ E.τ (n + 1) ⁻¹' {ENNReal.ofReal ((j : ℝ) * w)}) := by
                  filter_upwards [hlatτ n] with ω hω
                  apply propext
                  change (ω ∈ ({ω | extEpoch E.τ (n + 1) ω = ENNReal.ofReal ((k : ℝ) * w)} : Set Ω)) ↔ ω ∈
                    (⋃ j ∈ Finset.range (k + 1), ((fun ω => extEpoch E.τ n ω) ⁻¹'
                      {ENNReal.ofReal (((k - j : ℕ) : ℝ) * w)} ∩ E.τ (n + 1) ⁻¹' {ENNReal.ofReal ((j : ℝ) * w)}))
                  simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_range, exists_prop, Set.mem_inter_iff,
                    Set.mem_preimage, Set.mem_singleton_iff]
                  rw [hS]
                  rcases hω with h | ⟨j0, hj0⟩
                  · rw [h, add_top]
                    constructor
                    · intro h'; exact absurd h'.symm ENNReal.ofReal_ne_top
                    · rintro ⟨j, -, -, h'⟩; exact absurd h'.symm ENNReal.ofReal_ne_top
                  · rw [hj0, harith]
                    constructor
                    · rintro ⟨hjk, h⟩; exact ⟨j0, by omega, h, rfl⟩
                    · rintro ⟨j, hj, h, h'⟩
                      have := hinj h'; subst this
                      exact ⟨by omega, h⟩
                rw [measure_congr hae, measure_biUnion_finset]
                · apply Finset.sum_congr rfl
                  intro j _
                  rw [(hind n).measure_inter_preimage_eq_mul _ _ (measurableSet_singleton _)
                    (measurableSet_singleton _), mul_comm]
                  congr 1
                  rw [← E.cycle_law z n, Measure.map_apply (E.measurable _) (measurableSet_singleton _)]
                · intro i _ j _ hij
                  simp only [Function.onFun]
                  rw [Set.disjoint_left]
                  rintro ω ⟨-, h1⟩ ⟨-, h2⟩
                  simp only [Set.mem_preimage, Set.mem_singleton_iff] at h1 h2
                  exact hij (hinj (h1.symm.trans h2))
                · intro j _
                  exact ((hSmeas n) (measurableSet_singleton _)).inter ((E.measurable _) (measurableSet_singleton _))
              have hzero : ∀ k : ℕ, E.P z {ω | extEpoch E.τ 0 ω = ENNReal.ofReal ((k : ℝ) * w)} =
                  E.K z {ENNReal.ofReal ((k : ℝ) * w)} := by
                intro k
                rw [← E.delay_law z, Measure.map_apply (E.measurable _) (measurableSet_singleton _)]
                congr 1; ext ω; simp [extEpoch]
              have := E.cycle_probability
              have hKprob : IsProbabilityMeasure (E.K z) := by
                rw [← E.delay_law z]; exact Measure.isProbabilityMeasure_map (E.measurable 0).aemeasurable
              set pp : ℕ → ℕ → ℝ := fun n k =>
                (E.P z {ω | extEpoch E.τ n ω = ENNReal.ofReal ((k : ℝ) * w)}).toReal with hpp
              set ff : ℕ → ℝ := fun j => (E.F {ENNReal.ofReal ((j : ℝ) * w)}).toReal with hff
              set gg : ℕ → ℝ := fun j => (E.K z {ENNReal.ofReal ((j : ℝ) * w)}).toReal with hgg
              have hstepR : ∀ n k : ℕ, pp (n + 1) k = ∑ j ∈ Finset.range (k + 1), ff j * pp n (k - j) := by
                intro n k
                simp only [hpp, hff]
                rw [hstep, ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (measure_ne_top _ _)
                  (measure_ne_top _ _))]
                simp only [ENNReal.toReal_mul]
              have hzeroR : ∀ k : ℕ, pp 0 k = gg k := by
                intro k; simp only [hpp, hgg]; rw [hzero]
              have hpp0 : ∀ n k, 0 ≤ pp n k := fun _ _ => ENNReal.toReal_nonneg
              have hff0 : ∀ j, 0 ≤ ff j := fun _ => ENNReal.toReal_nonneg
              have hff1 : ∀ j, ff j ≤ 1 := fun j =>
                ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
              have hgg1 : ∀ j, gg j ≤ 1 := fun j =>
                ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
              have hf00 : ff 0 < 1 := by
                simp only [hff, Nat.cast_zero, zero_mul, ENNReal.ofReal_zero]
                exact ENNReal.toReal_lt_of_lt_ofReal (by simpa using E.not_zero)
              set R : ℕ → ℕ → ℝ := fun N k => ∑ n ∈ Finset.range N, pp n k with hR
              have hR0 : ∀ N k, 0 ≤ R N k := fun N k => Finset.sum_nonneg (fun n _ => hpp0 n k)
              have hRs : ∀ N k, R (N + 1) k = gg k + ∑ j ∈ Finset.range (k + 1), ff j * R N (k - j) := by
                intro N k
                simp only [hR]
                rw [Finset.sum_range_succ', hzeroR, add_comm]
                congr 1
                simp_rw [hstepR, Finset.mul_sum]
                exact Finset.sum_comm
              have hbd : ∀ k, ∃ B, 0 ≤ B ∧ ∀ i < k, ∀ N, R N i ≤ B := by
                intro k
                induction k with
                | zero => exact ⟨0, le_rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
                | succ k ih =>
                  obtain ⟨B, hB0, hB⟩ := ih
                  set C : ℝ := (1 + k * B) / (1 - ff 0) with hC
                  have h1f : 0 < 1 - ff 0 := by linarith
                  have hC0 : 0 ≤ C := div_nonneg (by positivity) h1f.le
                  have hCeq : C * (1 - ff 0) = 1 + k * B := by rw [hC]; field_simp
                  have hk : ∀ N, R N k ≤ C := by
                    intro N
                    induction N with
                    | zero => simp [hR, hC0]
                    | succ N ihN =>
                      rw [hRs, Finset.sum_range_succ']
                      have hs : ∑ j ∈ Finset.range k, ff (j + 1) * R N (k - (j + 1)) ≤ k * B := by
                        calc ∑ j ∈ Finset.range k, ff (j + 1) * R N (k - (j + 1))
                            ≤ ∑ j ∈ Finset.range k, B := by
                              apply Finset.sum_le_sum
                              intro j hj
                              rw [Finset.mem_range] at hj
                              calc ff (j + 1) * R N (k - (j + 1)) ≤ 1 * B :=
                                    mul_le_mul (hff1 _) (hB _ (by omega) N) (hR0 _ _) zero_le_one
                                _ = B := one_mul B
                          _ = k * B := by simp
                      have h0 : ff 0 * R N (k - 0) ≤ ff 0 * C := by
                        simpa using mul_le_mul_of_nonneg_left ihN (hff0 0)
                      nlinarith [hgg1 k]
                  refine ⟨max B C, le_max_of_le_left hB0, fun i hi N => ?_⟩
                  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
                  · exact le_max_of_le_left (hB i h N)
                  · subst h; exact le_max_of_le_right (hk N)
              have hUsum' : ∀ k : ℕ, Summable (fun n : ℕ => pp n k) := by
                intro k
                obtain ⟨B, -, hB⟩ := hbd (k + 1)
                exact summable_of_sum_range_le (fun n => hpp0 n k) (fun N => hB k (Nat.lt_succ_self k) N)
              have hreq0' : ∀ k, u k = gg k + ∑ j ∈ Finset.range (k + 1), ff j * u (k - j) := by
                intro k
                change ∑' n, pp n k = gg k + ∑ j ∈ Finset.range (k + 1), ff j * ∑' n, pp n (k - j)
                rw [(hUsum' k).tsum_eq_zero_add, hzeroR]
                congr 1
                simp_rw [hstepR]
                rw [Summable.tsum_finsetSum (fun j _ => (hUsum' (k - j)).mul_left (ff j))]
                simp_rw [tsum_mul_left]
              exact ⟨hUsum', hreq0'⟩
            obtain ⟨hUsum, hreq0⟩ := hpairREQ
            have hrenew : Tendsto u atTop (𝓝 c) := by
              -- lattice point masses of the cycle and delay laws
              set f : ℕ → ℝ := fun j => (E.F {ENNReal.ofReal ((j : ℝ) * w)}).toReal with hf
              set g : ℕ → ℝ := fun j => (E.K z {ENNReal.ofReal ((j : ℝ) * w)}).toReal with hg
              -- (i) renewal equation, from independence and the lattice support of all epochs
              have hreq : ∀ k, u k = g k + ∑ j ∈ Finset.range (k + 1), f j * u (k - j) := hreq0
              rcases eq_or_ne (E.F {⊤}) 0 with hprop | hdef
              · -- proper cycles: (ii) mean in lattice units; infinite mean ↔ divergent first moment
                have hmean : (extendedMean E.F).toReal = w * ∑' j : ℕ, (j : ℝ) * f j := by
                  have := E.cycle_probability
                  set S : Set ENNReal := Set.range (fun n : ℕ => ENNReal.ofReal ((n : ℝ) * w)) with hS
                  have hinj : Function.Injective (fun n : ℕ => ENNReal.ofReal ((n : ℝ) * w)) := by
                    intro m n hmn
                    have h1 := congrArg ENNReal.toReal hmn
                    simp only at h1
                    rw [ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) hF.1.le),
                      ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) hF.1.le)] at h1
                    have := mul_right_cancel₀ hF.1.ne' h1
                    exact_mod_cast this
                  have hae : ∀ᵐ u ∂E.F, u ∈ S := by
                    have htop : ∀ᵐ u ∂E.F, u ≠ ⊤ := by
                      rw [ae_iff]; simpa using hprop
                    filter_upwards [hF.2.1, htop] with u hu ht
                    rcases hu with h | ⟨n, hn⟩
                    · exact absurd h ht
                    · exact ⟨n, hn.symm⟩
                  have hrestr : E.F.restrict S = E.F := Measure.restrict_eq_self_of_ae_mem hae
                  have hcount : S.Countable := Set.countable_range _
                  unfold extendedMean
                  rw [← hrestr, lintegral_countable _ hcount, hS,
                    tsum_range (fun x => x * E.F {x}) hinj]
                  rw [ENNReal.tsum_toReal_eq (fun n => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
                    (measure_ne_top _ _))]
                  rw [← tsum_mul_left]
                  congr 1 with n
                  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) hF.1.le)]
                  simp only [hf]; ring
                -- (iii) Erdős–Feller–Pollard, with f 0 < 1, maximal span (gcd 1) and Σ g = 1
                have efp : ∀ (f g u : ℕ → ℝ), (∀ j, 0 ≤ f j) → (∀ j, 0 ≤ g j) → (∀ k, 0 ≤ u k) →
                    HasSum f 1 → HasSum g 1 → (∀ d : ℕ, 2 ≤ d → ∃ j, f j ≠ 0 ∧ ¬ d ∣ j) →
                    (∀ k, u k = g k + ∑ j ∈ Finset.range (k + 1), f j * u (k - j)) →
                    Tendsto u atTop (𝓝 (1 / ∑' j : ℕ, (j : ℝ) * f j)) := by
                  have hBT : ∀ (f g u : ℕ → ℝ), (∀ j, 0 ≤ f j) → (∀ j, 0 ≤ g j) → (∀ k, 0 ≤ u k) →
                         HasSum f 1 → HasSum g 1 → f 0 < 1 →
                         (∀ k, u k = g k + ∑ j ∈ Finset.range (k + 1), f j * u (k - j)) →
                         (∀ k, u k ≤ 1 / (1 - f 0)) ∧
                         (∀ n, ∑ k ∈ Finset.range (n + 1), (1 - ∑ i ∈ Finset.range (k + 1), f i) * u (n - k) =
                           ∑ k ∈ Finset.range (n + 1), g k) := by
                    intro f g u hf0 hg0 hu0 hfs hgs hf00 hreq
                    have hpos : 0 < 1 - f 0 := by linarith
                    have hG0 : ∀ k, 0 ≤ ∑ i ∈ Finset.range (k + 1), g i :=
                      fun k => Finset.sum_nonneg (fun i _ => hg0 i)
                    have hGmono : ∀ a b, a ≤ b → ∑ i ∈ Finset.range (a + 1), g i ≤ ∑ i ∈ Finset.range (b + 1), g i := by
                      intro a b hab
                      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
                        (fun i _ _ => hg0 i)
                    have hG1 : ∀ k, ∑ i ∈ Finset.range (k + 1), g i ≤ 1 :=
                      fun k => sum_le_hasSum _ (fun i _ => hg0 i) hgs
                    have hFtail : ∀ m, ∑ j ∈ Finset.range m, f (j + 1) ≤ 1 - f 0 := by
                      intro m
                      have h := sum_le_hasSum (Finset.range (m + 1)) (fun i _ => hf0 i) hfs
                      rw [Finset.sum_range_succ'] at h
                      linarith
                    have hb : ∀ k, u k ≤ (∑ i ∈ Finset.range (k + 1), g i) / (1 - f 0) := by
                      intro k
                      induction k using Nat.strong_induction_on with
                      | _ k ih =>
                        rcases k with _ | m
                        · have h := hreq 0
                          simp only [zero_add, Finset.sum_range_one, Nat.sub_zero] at h ⊢
                          rw [le_div_iff₀ hpos]
                          nlinarith
                        · have h := hreq (m + 1)
                          rw [Finset.sum_range_succ'] at h
                          simp only [Nat.sub_zero, Nat.add_sub_add_right] at h
                          have hterm : ∀ j ∈ Finset.range (m + 1), f (j + 1) * u (m - j) ≤
                              f (j + 1) * ((∑ i ∈ Finset.range (m + 1), g i) / (1 - f 0)) := by
                            intro j hj
                            apply mul_le_mul_of_nonneg_left _ (hf0 _)
                            refine (ih (m - j) (by omega)).trans ?_
                            exact div_le_div_of_nonneg_right (hGmono _ _ (by omega)) hpos.le
                          have hs := Finset.sum_le_sum hterm
                          rw [← Finset.sum_mul] at hs
                          have hs2 : (∑ j ∈ Finset.range (m + 1), f (j + 1)) *
                              ((∑ i ∈ Finset.range (m + 1), g i) / (1 - f 0)) ≤
                              (1 - f 0) * ((∑ i ∈ Finset.range (m + 1), g i) / (1 - f 0)) :=
                            mul_le_mul_of_nonneg_right (hFtail _) (div_nonneg (hG0 _) hpos.le)
                          rw [mul_div_cancel₀ _ hpos.ne'] at hs2
                          rw [Finset.sum_range_succ _ (m + 1), le_div_iff₀ hpos]
                          nlinarith
                    refine ⟨fun k => (hb k).trans ?_, ?_⟩
                    · exact div_le_div_of_nonneg_right (hG1 k) hpos.le
                    · intro n
                      induction n with
                      | zero =>
                        have h := hreq 0
                        simp only [zero_add, Finset.sum_range_one, Nat.sub_zero] at h ⊢
                        linarith
                      | succ n ih =>
                        have h := hreq (n + 1)
                        rw [Finset.sum_range_succ'] at h
                        simp only [Nat.sub_zero, Nat.add_sub_add_right] at h
                        rw [Finset.sum_range_succ', Finset.sum_range_succ _ (n + 1)]
                        simp only [Nat.sub_zero, Nat.add_sub_add_right]
                        have e : ∀ k ∈ Finset.range (n + 1),
                            (1 - ∑ i ∈ Finset.range (k + 1 + 1), f i) * u (n - k) =
                            (1 - ∑ i ∈ Finset.range (k + 1), f i) * u (n - k) - f (k + 1) * u (n - k) := by
                          intro k _
                          rw [Finset.sum_range_succ _ (k + 1)]; ring
                        rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ih]
                        simp only [zero_add, Finset.sum_range_one]
                        linarith
                  have hSH : ∀ (f g u : ℕ → ℝ) (M lam : ℝ), (∀ j, 0 ≤ f j) → (∀ j, 0 ≤ g j) → (∀ k, 0 ≤ u k) →
                         (∀ k, u k ≤ M) → HasSum f 1 → Tendsto g atTop (𝓝 0) →
                         (∀ k, u k = g k + ∑ j ∈ Finset.range (k + 1), f j * u (k - j)) →
                         ((∀ ε > 0, ∀ᶠ n in atTop, u n ≤ lam + ε) ∨ (∀ ε > 0, ∀ᶠ n in atTop, lam - ε ≤ u n)) →
                         ∀ (ψ : ℕ → ℕ), Tendsto ψ atTop atTop → Tendsto (fun ν => u (ψ ν)) atTop (𝓝 lam) →
                         ∀ j, 0 < f j → Tendsto (fun ν => u (ψ ν - j)) atTop (𝓝 lam) := by
                    intro f g u M lam hf0 hg0 hu0 huM hfs hgt hreq hcase ψ hψ hψl j hj
                    have hlam0 : 0 ≤ lam := ge_of_tendsto' hψl (fun ν => hu0 _)
                    have hlamM : lam ≤ M := le_of_tendsto' hψl (fun ν => huM _)
                    have hM0 : 0 ≤ M := (hu0 0).trans (huM 0)
                    have hS : Tendsto (fun n => ∑ i ∈ Finset.range n, f i) atTop (𝓝 1) := hfs.tendsto_sum_nat
                    have hSle : ∀ n, ∑ i ∈ Finset.range n, f i ≤ 1 :=
                      fun n => sum_le_hasSum _ (fun i _ => hf0 i) hfs
                    have hfj1 : f j ≤ 1 := le_hasSum hfs j (fun i _ => hf0 i)
                    have hdec : ∀ n, j ≤ n →
                        u n - g n - lam * ∑ i ∈ Finset.range (n+1), f i = f j * (u (n - j) - lam) +
                          ∑ k ∈ (Finset.range (n+1)).erase j, f k * (u (n - k) - lam) := by
                      intro n hjn
                      rw [Finset.add_sum_erase _ (fun k => f k * (u (n - k) - lam))
                        (Finset.mem_range.2 (by omega))]
                      rw [hreq n, Finset.mul_sum, add_sub_cancel_left, ← Finset.sum_sub_distrib]
                      apply Finset.sum_congr rfl; intro k _; ring
                    have hT : ∀ K n, K ≤ n → ∑ k ∈ Finset.range (n+1), f k * (if K < k then 1 else 0) ≤
                        1 - ∑ i ∈ Finset.range (K+1), f i := by
                      intro K n hKn
                      rw [← Finset.sum_range_add_sum_Ico _ (show K+1 ≤ n+1 by omega)]
                      rw [Finset.sum_eq_zero (fun k hk => by
                        rw [Finset.mem_range] at hk; rw [if_neg (by omega), mul_zero]), zero_add]
                      have e2 : ∑ k ∈ Finset.Ico (K+1) (n+1), f k * (if K < k then 1 else 0) =
                          ∑ k ∈ Finset.Ico (K+1) (n+1), f k :=
                        Finset.sum_congr rfl (fun k hk => by
                          rw [Finset.mem_Ico] at hk; rw [if_pos (by omega), mul_one])
                      rw [e2]
                      have := Finset.sum_range_add_sum_Ico f (show K+1 ≤ n+1 by omega)
                      linarith [hSle (n+1)]
                    rw [Metric.tendsto_nhds]
                    intro ε hε
                    set η : ℝ := ε * f j / 6 with hη
                    have hη0 : 0 < η := by positivity
                    have hηε : η < ε := by rw [hη]; nlinarith
                    set δ : ℝ := η / (M + 1) with hδ
                    have hδ0 : 0 < δ := by positivity
                    have hMδ : M * δ ≤ η := by
                      rw [hδ, mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
                    obtain ⟨K0, hK0⟩ := eventually_atTop.1
                      (hS.eventually (Ioi_mem_nhds (show 1 - δ < 1 by linarith)))
                    set K := K0 with hKdef
                    have hSK : 1 - ∑ i ∈ Finset.range (K+1), f i < δ := by
                      have := hK0 (K0+1) (by omega); linarith
                    -- bound on the weighted tail sum
                    have hW : ∀ n, K ≤ n → ∑ k ∈ Finset.range (n+1), f k * (η + M * (if K < k then 1 else 0))
                        ≤ 2 * η := by
                      intro n hKn
                      have e : ∑ k ∈ Finset.range (n+1), f k * (η + M * (if K < k then 1 else 0)) =
                          (∑ k ∈ Finset.range (n+1), f k) * η +
                            M * ∑ k ∈ Finset.range (n+1), f k * (if K < k then 1 else 0) := by
                        rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
                        apply Finset.sum_congr rfl; intro k _; ring
                      rw [e]
                      have h1 := hT K n hKn
                      have h2 := hSle (n+1)
                      have h3 : M * ∑ k ∈ Finset.range (n+1), f k * (if K < k then 1 else 0) ≤ M * δ :=
                        mul_le_mul_of_nonneg_left (by linarith) hM0
                      nlinarith
                    have hWnn : ∀ n, ∀ k ∈ Finset.range (n+1), 0 ≤ f k * (η + M * (if K < k then 1 else 0)) := by
                      intro n k _
                      apply mul_nonneg (hf0 k); split_ifs <;> nlinarith
                    have hSn : ∀ n, K ≤ n → 1 - ∑ i ∈ Finset.range (n+1), f i ≤ δ := by
                      intro n hKn
                      have : ∑ i ∈ Finset.range (K+1), f i ≤ ∑ i ∈ Finset.range (n+1), f i :=
                        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
                          (fun i _ _ => hf0 i)
                      linarith
                    rcases hcase with hup | hlow
                    · obtain ⟨N1, hN1⟩ := eventually_atTop.1 (hup η hη0)
                      filter_upwards [hψ.eventually_ge_atTop (K + N1 + j), Metric.tendsto_nhds.1 hψl η hη0,
                        Metric.tendsto_nhds.1 (hgt.comp hψ) η hη0] with ν h1 h2 h3
                      set n := ψ ν with hn
                      simp only [Function.comp, Real.dist_eq, sub_zero] at h2 h3
                      have hd := hdec n (by omega)
                      have hb : ∑ k ∈ (Finset.range (n+1)).erase j, f k * (u (n - k) - lam) ≤
                          ∑ k ∈ Finset.range (n+1), f k * (η + M * (if K < k then 1 else 0)) := by
                        refine le_trans (Finset.sum_le_sum (fun k hk => ?_))
                          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                            (fun k hk _ => hWnn n k hk))
                        apply mul_le_mul_of_nonneg_left _ (hf0 k)
                        have hk' := Finset.mem_range.1 (Finset.mem_of_mem_erase hk)
                        split_ifs with hKk
                        · linarith [huM (n - k)]
                        · have := hN1 (n - k) (by omega); linarith
                      have hW' := hW n (by omega)
                      have hup' := hN1 (n - j) (by omega)
                      have hSl := hSle (n+1)
                      have hlS : lam * ∑ i ∈ Finset.range (n+1), f i ≤ lam := by nlinarith
                      have hlow' : f j * (u (n - j) - lam) ≥ -(5 * η) := by
                        have := abs_lt.1 h2; have := abs_lt.1 h3; linarith
                      rw [Real.dist_eq, abs_lt]
                      constructor
                      · by_contra hcon
                        push_neg at hcon
                        have : f j * (u (n - j) - lam) ≤ f j * (-ε) := mul_le_mul_of_nonneg_left (by linarith) hj.le
                        nlinarith
                      · nlinarith
                    · obtain ⟨N1, hN1⟩ := eventually_atTop.1 (hlow η hη0)
                      filter_upwards [hψ.eventually_ge_atTop (K + N1 + j), Metric.tendsto_nhds.1 hψl η hη0,
                        Metric.tendsto_nhds.1 (hgt.comp hψ) η hη0] with ν h1 h2 h3
                      set n := ψ ν with hn
                      simp only [Function.comp, Real.dist_eq, sub_zero] at h2 h3
                      have hd := hdec n (by omega)
                      have hb : -∑ k ∈ (Finset.range (n+1)).erase j, f k * (u (n - k) - lam) ≤
                          ∑ k ∈ Finset.range (n+1), f k * (η + M * (if K < k then 1 else 0)) := by
                        rw [← Finset.sum_neg_distrib]
                        refine le_trans (Finset.sum_le_sum (fun k hk => ?_))
                          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                            (fun k hk _ => hWnn n k hk))
                        rw [← mul_neg]
                        apply mul_le_mul_of_nonneg_left _ (hf0 k)
                        have hk' := Finset.mem_range.1 (Finset.mem_of_mem_erase hk)
                        split_ifs with hKk
                        · linarith [hu0 (n - k)]
                        · have := hN1 (n - k) (by omega); linarith
                      have hW' := hW n (by omega)
                      have hlo' := hN1 (n - j) (by omega)
                      have hSn' := hSn n (by omega)
                      have hlS : lam * (1 - ∑ i ∈ Finset.range (n+1), f i) ≤ η := by
                        have : lam * (1 - ∑ i ∈ Finset.range (n+1), f i) ≤ M * δ :=
                          mul_le_mul hlamM hSn' (by linarith [hSle (n+1)]) hM0
                        linarith
                      have hupp : f j * (u (n - j) - lam) ≤ 5 * η := by
                        have := abs_lt.1 h2; have := abs_lt.1 h3; nlinarith
                      rw [Real.dist_eq, abs_lt]
                      constructor
                      · linarith
                      · by_contra hcon
                        push_neg at hcon
                        have : f j * ε ≤ f j * (u (n - j) - lam) := mul_le_mul_of_nonneg_left hcon hj.le
                        nlinarith
                  revert hBT hSH
                  intro hBT hSH
                  intro f g u hf0 hg0 hu0 hfs hgs haper hreq
                  obtain ⟨j1, hj1ne, hj1odd⟩ := haper 2 le_rfl
                  have hj1pos : 0 < j1 := by
                    rcases Nat.eq_zero_or_pos j1 with h | h
                    · exact absurd (h ▸ dvd_zero 2) hj1odd
                    · exact h
                  have hfj1 : 0 < f j1 := lt_of_le_of_ne (hf0 j1) (Ne.symm hj1ne)
                  have hf00 : f 0 < 1 := by
                    have h := sum_le_hasSum ({0, j1} : Finset ℕ) (fun i _ => hf0 i) hfs
                    rw [Finset.sum_pair (Nat.pos_iff_ne_zero.1 hj1pos).symm] at h
                    linarith
                  obtain ⟨hbd, htail⟩ := hBT f g u hf0 hg0 hu0 hfs hgs hf00 hreq
                  set M : ℝ := 1 / (1 - f 0) with hM
                  have hMpos : 0 < M := by rw [hM]; apply div_pos one_pos; linarith
                  have hgt : Tendsto g atTop (𝓝 0) := hgs.summable.tendsto_atTop_zero
                  set S : Set ℕ := {j | 0 < f j} with hS
                  have hgcd : Nat.setGcd S = 1 := by
                    by_contra hne
                    rcases Nat.lt_or_ge (Nat.setGcd S) 2 with hlt | hge
                    · have h0 : Nat.setGcd S = 0 := by omega
                      have := Nat.setGcd_dvd_of_mem (s := S) (show j1 ∈ S from hfj1)
                      rw [h0, zero_dvd_iff] at this
                      omega
                    · obtain ⟨j, hj, hnd⟩ := haper _ hge
                      exact hnd (Nat.setGcd_dvd_of_mem (show j ∈ S from lt_of_le_of_ne (hf0 j) (Ne.symm hj)))
                  obtain ⟨n0, hn0⟩ := Nat.exists_mem_closure_of_ge S
                  have hclos : ∀ (lam : ℝ), ((∀ ε > 0, ∀ᶠ n in atTop, u n ≤ lam + ε) ∨
                      (∀ ε > 0, ∀ᶠ n in atTop, lam - ε ≤ u n)) →
                      ∀ s ∈ AddSubmonoid.closure S, ∀ ψ : ℕ → ℕ, Tendsto ψ atTop atTop →
                        Tendsto (fun ν => u (ψ ν)) atTop (𝓝 lam) →
                        Tendsto (fun ν => u (ψ ν - s)) atTop (𝓝 lam) := by
                    intro lam hlam s hs
                    induction hs using AddSubmonoid.closure_induction with
                    | mem x hx => exact fun ψ hψ h => hSH f g u M lam hf0 hg0 hu0 hbd hfs hgt hreq hlam ψ hψ h x hx
                    | zero => intro ψ hψ h; simpa using h
                    | add x y _ _ ihx ihy =>
                      intro ψ hψ h
                      have h1 := ihx ψ hψ h
                      have h2 := ihy (fun ν => ψ ν - x) ((tendsto_sub_atTop_nat x).comp hψ) h1
                      simpa [Nat.sub_sub] using h2
                  have hall : ∀ (lam : ℝ), ((∀ ε > 0, ∀ᶠ n in atTop, u n ≤ lam + ε) ∨
                      (∀ ε > 0, ∀ᶠ n in atTop, lam - ε ≤ u n)) →
                      ∀ ψ : ℕ → ℕ, Tendsto ψ atTop atTop → Tendsto (fun ν => u (ψ ν)) atTop (𝓝 lam) →
                      ∀ k, Tendsto (fun ν => u (ψ ν - n0 - k)) atTop (𝓝 lam) := by
                    intro lam hlam ψ hψ h k
                    have := hclos lam hlam (n0 + k)
                      (hn0 _ (Nat.le_add_right _ _) (by rw [hgcd]; exact one_dvd _)) ψ hψ h
                    simpa [Nat.sub_sub] using this
                  set ρ : ℕ → ℝ := fun k => 1 - ∑ i ∈ Finset.range (k + 1), f i with hρ
                  have htail' : ∀ n, ∑ k ∈ Finset.range (n + 1), ρ k * u (n - k) =
                      ∑ k ∈ Finset.range (n + 1), g k := htail
                  have hρ0 : ∀ k, 0 ≤ ρ k := fun k => by
                    have := sum_le_hasSum (Finset.range (k+1)) (fun i _ => hf0 i) hfs
                    simp only [hρ]; linarith
                  have hG1 : ∀ n, ∑ k ∈ Finset.range (n + 1), g k ≤ 1 :=
                    fun n => sum_le_hasSum _ (fun i _ => hg0 i) hgs
                  have hGt : Tendsto (fun n => ∑ k ∈ Finset.range (n + 1), g k) atTop (𝓝 1) :=
                    hgs.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
                  have hR : ∀ K : ℕ, ∑ k ∈ Finset.range K, ρ k = ∑ i ∈ Finset.range K, (i:ℝ) * f i +
                      K * (1 - ∑ i ∈ Finset.range K, f i) := by
                    intro K
                    induction K with
                    | zero => simp
                    | succ K ih =>
                      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ]
                      simp only [hρ, Finset.sum_range_succ]
                      push_cast; ring
                  have hRge : ∀ K, ∑ i ∈ Finset.range K, (i:ℝ) * f i ≤ ∑ k ∈ Finset.range K, ρ k := by
                    intro K; rw [hR K]
                    have := sum_le_hasSum (Finset.range K) (fun i _ => hf0 i) hfs
                    have : (0:ℝ) ≤ K * (1 - ∑ i ∈ Finset.range K, f i) :=
                      mul_nonneg (Nat.cast_nonneg K) (by linarith)
                    linarith
                  have hbddU : IsBoundedUnder (· ≤ ·) atTop u := isBoundedUnder_of ⟨M, hbd⟩
                  have hbddL : IsBoundedUnder (· ≥ ·) atTop u := isBoundedUnder_of ⟨0, hu0⟩
                  set lam := limsup u atTop with hlamdef
                  set eta := liminf u atTop with hetadef
                  have hup : ∀ ε > 0, ∀ᶠ n in atTop, u n ≤ lam + ε := fun ε hε =>
                    (eventually_lt_of_limsup_lt (by linarith) hbddU).mono fun n h => h.le
                  have hfreqU : ∀ ε > 0, ∃ᶠ n in atTop, lam - ε < u n := fun ε hε =>
                    frequently_lt_of_lt_limsup (isCoboundedUnder_le_of_le atTop hu0) (by linarith)
                  have hlow : ∀ ε > 0, ∀ᶠ n in atTop, eta - ε ≤ u n := fun ε hε =>
                    (eventually_lt_of_lt_liminf (by linarith) hbddL).mono fun n h => h.le
                  have hfreqL : ∀ ε > 0, ∃ᶠ n in atTop, u n < eta + ε := fun ε hε =>
                    frequently_lt_of_liminf_lt (isCoboundedUnder_ge_of_le atTop hbd) (by linarith)
                  have hsub : ∀ (l : ℝ), (∀ ε > 0, ∀ᶠ n in atTop, u n ≤ l + ε) →
                      (∀ ε > 0, ∃ᶠ n in atTop, l - ε < u n) →
                      ∃ ψ : ℕ → ℕ, Tendsto ψ atTop atTop ∧ Tendsto (fun ν => u (ψ ν)) atTop (𝓝 l) := by
                    intro l h1 h2
                    have : ∀ ν : ℕ, ∃ n ≥ ν, l - 1 / ((ν:ℝ) + 1) < u n := fun ν =>
                      frequently_atTop.1 (h2 _ Nat.one_div_pos_of_nat) ν
                    choose ψ hψν hψu using this
                    have hψ : Tendsto ψ atTop atTop := tendsto_atTop_mono hψν tendsto_id
                    refine ⟨ψ, hψ, tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩⟩
                    · have : Tendsto (fun ν : ℕ => l - 1 / ((ν:ℝ) + 1)) atTop (𝓝 (l - 0)) :=
                        tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
                      rw [sub_zero] at this
                      filter_upwards [this.eventually (lt_mem_nhds ha)] with ν hν
                      exact hν.trans (hψu ν)
                    · filter_upwards [hψ.eventually (h1 ((b - l)/2) (by linarith))] with ν hν
                      linarith
                  have hsubL : ∀ (l : ℝ), (∀ ε > 0, ∀ᶠ n in atTop, l - ε ≤ u n) →
                      (∀ ε > 0, ∃ᶠ n in atTop, u n < l + ε) →
                      ∃ ψ : ℕ → ℕ, Tendsto ψ atTop atTop ∧ Tendsto (fun ν => u (ψ ν)) atTop (𝓝 l) := by
                    intro l h1 h2
                    have : ∀ ν : ℕ, ∃ n ≥ ν, u n < l + 1 / ((ν:ℝ) + 1) := fun ν =>
                      frequently_atTop.1 (h2 _ Nat.one_div_pos_of_nat) ν
                    choose ψ hψν hψu using this
                    have hψ : Tendsto ψ atTop atTop := tendsto_atTop_mono hψν tendsto_id
                    refine ⟨ψ, hψ, tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩⟩
                    · filter_upwards [hψ.eventually (h1 ((l - a)/2) (by linarith))] with ν hν
                      linarith
                    · have : Tendsto (fun ν : ℕ => l + 1 / ((ν:ℝ) + 1)) atTop (𝓝 (l + 0)) :=
                        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
                      rw [add_zero] at this
                      filter_upwards [this.eventually (gt_mem_nhds hb)] with ν hν
                      exact (hψu ν).trans hν
                  have hupper : ∀ l : ℝ, (∀ ε > 0, ∀ᶠ n in atTop, u n ≤ l + ε) → ∀ ψ : ℕ → ℕ,
                      Tendsto ψ atTop atTop → Tendsto (fun ν => u (ψ ν)) atTop (𝓝 l) →
                      ∀ K, l * ∑ k ∈ Finset.range (K + 1), ρ k ≤ 1 := by
                    intro l h1 ψ hψ hψu K
                    have hk := hall l (Or.inl h1) ψ hψ hψu
                    have hm : Tendsto (fun ν => ψ ν - n0) atTop atTop := (tendsto_sub_atTop_nat n0).comp hψ
                    have hlim : Tendsto (fun ν => ∑ k ∈ Finset.range (K + 1), ρ k * u (ψ ν - n0 - k)) atTop
                        (𝓝 (∑ k ∈ Finset.range (K + 1), ρ k * l)) :=
                      tendsto_finset_sum _ (fun k _ => (hk k).const_mul (ρ k))
                    rw [mul_comm, Finset.sum_mul]
                    refine le_of_tendsto hlim ?_
                    filter_upwards [hm.eventually (eventually_ge_atTop K)] with ν hν
                    calc ∑ k ∈ Finset.range (K + 1), ρ k * u (ψ ν - n0 - k)
                        ≤ ∑ k ∈ Finset.range (ψ ν - n0 + 1), ρ k * u (ψ ν - n0 - k) :=
                          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
                            (fun k _ _ => mul_nonneg (hρ0 k) (hu0 _))
                      _ = ∑ k ∈ Finset.range (ψ ν - n0 + 1), g k := htail' _
                      _ ≤ 1 := hG1 _
                  have hlower : ∀ l : ℝ, (∀ ε > 0, ∀ᶠ n in atTop, l - ε ≤ u n) → ∀ ψ : ℕ → ℕ,
                      Tendsto ψ atTop atTop → Tendsto (fun ν => u (ψ ν)) atTop (𝓝 l) →
                      ∀ μ : ℝ, (∀ K, ∑ k ∈ Finset.range K, ρ k ≤ μ) →
                      ∀ K, 1 ≤ l * ∑ k ∈ Finset.range (K + 1), ρ k +
                        M * (μ - ∑ k ∈ Finset.range (K + 1), ρ k) := by
                    intro l h1 ψ hψ hψu μ hμ K
                    have hk := hall l (Or.inr h1) ψ hψ hψu
                    have hm : Tendsto (fun ν => ψ ν - n0) atTop atTop := (tendsto_sub_atTop_nat n0).comp hψ
                    have hlim : Tendsto (fun ν => ∑ k ∈ Finset.range (K + 1), ρ k * u (ψ ν - n0 - k) +
                        M * (μ - ∑ k ∈ Finset.range (K + 1), ρ k)) atTop
                        (𝓝 (∑ k ∈ Finset.range (K + 1), ρ k * l + M * (μ - ∑ k ∈ Finset.range (K + 1), ρ k))) :=
                      (tendsto_finset_sum _ (fun k _ => (hk k).const_mul (ρ k))).add_const _
                    rw [mul_comm l, Finset.sum_mul]
                    refine le_of_tendsto_of_tendsto (hGt.comp hm) hlim ?_
                    filter_upwards [hm.eventually (eventually_ge_atTop K)] with ν hν
                    simp only [Function.comp]
                    generalize ψ ν - n0 = m at hν ⊢
                    rw [← htail' m, ← Finset.sum_range_add_sum_Ico _ (show K + 1 ≤ m + 1 by omega)]
                    have h2 : ∑ k ∈ Finset.Ico (K + 1) (m + 1), ρ k * u (m - k) ≤
                        M * (μ - ∑ k ∈ Finset.range (K + 1), ρ k) := by
                      calc ∑ k ∈ Finset.Ico (K + 1) (m + 1), ρ k * u (m - k)
                          ≤ ∑ k ∈ Finset.Ico (K + 1) (m + 1), ρ k * M :=
                            Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hbd _) (hρ0 k))
                        _ = M * (∑ k ∈ Finset.range (m + 1), ρ k - ∑ k ∈ Finset.range (K + 1), ρ k) := by
                            rw [← Finset.sum_mul, mul_comm,
                              ← Finset.sum_range_add_sum_Ico _ (show K + 1 ≤ m + 1 by omega)]; ring
                        _ ≤ _ := by gcongr; exact hμ _
                    linarith
                  obtain ⟨ψ1, hψ1, hψ1u⟩ := hsub lam hup hfreqU
                  obtain ⟨ψ2, hψ2, hψ2u⟩ := hsubL eta hlow hfreqL
                  have hUB := hupper lam hup ψ1 hψ1 hψ1u
                  by_cases hsμ : Summable (fun j : ℕ => (j:ℝ) * f j)
                  · set μ := ∑' j : ℕ, (j:ℝ) * f j with hμdef
                    have hRle : ∀ K, ∑ k ∈ Finset.range K, ρ k ≤ μ := by
                      intro K
                      rw [hR K]
                      have e1 := hfs.summable.sum_add_tsum_nat_add K
                      have e2 := hsμ.sum_add_tsum_nat_add K
                      rw [hfs.tsum_eq] at e1
                      have hs1 : Summable (fun i => f (i + K)) :=
                        hfs.summable.comp_injective (add_left_injective K)
                      have hs2 : Summable (fun i => ((i + K : ℕ) : ℝ) * f (i + K)) :=
                        hsμ.comp_injective (add_left_injective K)
                      have hle : ∑' i, (K:ℝ) * f (i + K) ≤ ∑' i, ((i + K : ℕ) : ℝ) * f (i + K) :=
                        (hs1.mul_left (K:ℝ)).tsum_le_tsum (fun i => mul_le_mul_of_nonneg_right
                          (by push_cast; linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)]) (hf0 _)) hs2
                      rw [tsum_mul_left] at hle
                      have : (K:ℝ) * (1 - ∑ i ∈ Finset.range K, f i) = (K:ℝ) * ∑' i, f (i + K) := by
                        congr 1; linarith
                      rw [this]
                      linarith
                    have hRt : Tendsto (fun K => ∑ k ∈ Finset.range (K + 1), ρ k) atTop (𝓝 μ) :=
                      tendsto_of_tendsto_of_tendsto_of_le_of_le
                        ((hsμ.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)) tendsto_const_nhds
                        (fun K => hRge (K+1)) (fun K => hRle (K+1))
                    have hμpos : 0 < μ := by
                      have h := sum_le_hasSum ({j1} : Finset ℕ)
                        (fun i _ => mul_nonneg (Nat.cast_nonneg i) (hf0 i)) hsμ.hasSum
                      simp only [Finset.sum_singleton] at h
                      have : (0:ℝ) < j1 * f j1 := mul_pos (by exact_mod_cast hj1pos) hfj1
                      linarith
                    have hlamμ : lam * μ ≤ 1 := le_of_tendsto' (hRt.const_mul lam) hUB
                    have hetaμ : 1 ≤ eta * μ := by
                      have hL := hlower eta hlow ψ2 hψ2 hψ2u μ hRle
                      have h3 : Tendsto (fun K => eta * ∑ k ∈ Finset.range (K + 1), ρ k +
                          M * (μ - ∑ k ∈ Finset.range (K + 1), ρ k)) atTop (𝓝 (eta * μ + M * (μ - μ))) :=
                        (hRt.const_mul eta).add ((tendsto_const_nhds.sub hRt).const_mul M)
                      have := ge_of_tendsto' h3 hL
                      simpa using this
                    have h1 : lam ≤ 1/μ := by rw [le_div_iff₀ hμpos]; linarith
                    have h2 : 1/μ ≤ eta := by rw [div_le_iff₀ hμpos]; linarith
                    refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
                    · filter_upwards [hlow ((eta - a)/2) (by linarith)] with n hn; linarith
                    · filter_upwards [hup ((b - lam)/2) (by linarith)] with n hn; linarith
                  · rw [tsum_eq_zero_of_not_summable hsμ, div_zero]
                    have hT : Tendsto (fun K => ∑ i ∈ Finset.range K, (i:ℝ) * f i) atTop atTop :=
                      (not_summable_iff_tendsto_nat_atTop_of_nonneg
                        (fun i => mul_nonneg (Nat.cast_nonneg i) (hf0 i))).1 hsμ
                    have hlam : lam ≤ 0 := by
                      by_contra hpos
                      push_neg at hpos
                      obtain ⟨K, hK⟩ := ((hT.comp (tendsto_add_atTop_nat 1)).eventually_gt_atTop (1/lam)).exists
                      have := hUB K
                      have h4 := hRge (K+1)
                      simp only [Function.comp] at hK
                      rw [div_lt_iff₀ hpos] at hK
                      nlinarith
                    refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall (fun n => lt_of_lt_of_le ha (hu0 n)),
                      fun b hb => ?_⟩
                    filter_upwards [hup (b/2) (by linarith)] with n hn; linarith
                have := E.cycle_probability
                have := E.probability z
                have hKprob : IsProbabilityMeasure (E.K z) := by
                  rw [← E.delay_law z]; exact Measure.isProbabilityMeasure_map (E.measurable 0).aemeasurable
                have hinj : Function.Injective (fun n : ℕ => ENNReal.ofReal ((n : ℝ) * w)) := by
                  intro m n hmn
                  have h1 := congrArg ENNReal.toReal hmn
                  simp only at h1
                  rw [ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) hF.1.le),
                    ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) hF.1.le)] at h1
                  have := mul_right_cancel₀ hF.1.ne' h1
                  exact_mod_cast this
                -- a probability law on the lattice (no mass at ⊤) has lattice masses summing to one
                have hlat : ∀ (D : Measure ENNReal), IsProbabilityMeasure D → OnLattice D w → D {⊤} = 0 →
                    HasSum (fun j : ℕ => (D {ENNReal.ofReal ((j : ℝ) * w)}).toReal) 1 := by
                  intro D hD hDl hDt
                  have hae : ∀ᵐ u ∂D, u ∈ ⋃ j : ℕ, ({ENNReal.ofReal ((j : ℝ) * w)} : Set ENNReal) := by
                    have htop : ∀ᵐ u ∂D, u ≠ ⊤ := by
                      rw [ae_iff]; simpa using hDt
                    filter_upwards [hDl, htop] with u hu ht
                    rcases hu with h | ⟨n, hn⟩
                    · exact absurd h ht
                    · exact Set.mem_iUnion.2 ⟨n, hn⟩
                  have hU : D (⋃ j : ℕ, ({ENNReal.ofReal ((j : ℝ) * w)} : Set ENNReal)) = 1 := by
                    rw [← measure_univ (μ := D)]
                    exact measure_congr ((ae_eq_univ).2 (ae_iff.1 hae))
                  have hdisj : Pairwise (Function.onFun Disjoint
                      (fun j : ℕ => ({ENNReal.ofReal ((j : ℝ) * w)} : Set ENNReal))) := by
                    intro i j hij
                    simp only [Function.onFun, Set.disjoint_singleton]
                    exact fun h => hij (hinj h)
                  have hT : ∑' j : ℕ, D {ENNReal.ofReal ((j : ℝ) * w)} = 1 := by
                    rw [← measure_iUnion hdisj (fun _ => measurableSet_singleton _), hU]
                  have hs : Summable (fun j : ℕ => (D {ENNReal.ofReal ((j : ℝ) * w)}).toReal) :=
                    ENNReal.summable_toReal (by rw [hT]; exact ENNReal.one_ne_top)
                  have : ∑' j : ℕ, (D {ENNReal.ofReal ((j : ℝ) * w)}).toReal = 1 := by
                    rw [← ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _), hT]; simp
                  rw [← this]; exact hs.hasSum
                have hfs : HasSum f 1 := hlat E.F E.cycle_probability hF.2.1 hprop
                have hKtop : E.K z {⊤} = 0 := by
                  have h1 : ({⊤} : Set ENNReal) = (Set.Iio ⊤)ᶜ := by
                    ext x; simp
                  rw [h1, prob_compl_eq_zero_iff measurableSet_Iio]; exact hcertain
                have hgs : HasSum g 1 := hlat (E.K z) hKprob hK hKtop
                have haper : ∀ d : ℕ, 2 ≤ d → ∃ j, f j ≠ 0 ∧ ¬ d ∣ j := by
                  intro d hd
                  by_contra hcon
                  push_neg at hcon
                  have hnull : ∀ᵐ u ∂E.F, ∀ j : ℕ, u = ENNReal.ofReal ((j : ℝ) * w) →
                      E.F {ENNReal.ofReal ((j : ℝ) * w)} ≠ 0 := by
                    rw [ae_all_iff]
                    intro j
                    by_cases h0 : E.F {ENNReal.ofReal ((j : ℝ) * w)} = 0
                    · have : ∀ᵐ u ∂E.F, u ∉ ({ENNReal.ofReal ((j : ℝ) * w)} : Set ENNReal) :=
                        measure_eq_zero_iff_ae_notMem.1 h0
                      filter_upwards [this] with u hu h
                      exact absurd h hu
                    · exact Eventually.of_forall (fun _ _ => h0)
                  have hlatd : OnLattice E.F ((d : ℝ) * w) := by
                    have htop : ∀ᵐ u ∂E.F, u ≠ ⊤ := by
                      rw [ae_iff]; simpa using hprop
                    filter_upwards [hF.2.1, hnull] with u hu hn
                    rcases hu with h | ⟨n, hn'⟩
                    · exact Or.inl h
                    · right
                      have hfn : f n ≠ 0 := by
                        simp only [hf]
                        rw [ENNReal.toReal_ne_zero]
                        exact ⟨hn n hn', measure_ne_top _ _⟩
                      obtain ⟨m, rfl⟩ := hcon n hfn
                      refine ⟨m, ?_⟩
                      rw [hn']; congr 1; push_cast; ring
                  have hdw := hF.2.2 ((d : ℝ) * w) (mul_pos (by positivity) hF.1) hlatd
                  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
                  nlinarith [hF.1]
                have hefp : Tendsto u atTop (𝓝 (1 / ∑' j : ℕ, (j : ℝ) * f j)) :=
                  efp f g u (fun j => ENNReal.toReal_nonneg) (fun j => ENNReal.toReal_nonneg)
                    (fun k => tsum_nonneg (fun n => ENNReal.toReal_nonneg)) hfs hgs haper hreq
                have hw : c = 1 / ∑' j : ℕ, (j : ℝ) * f j := by
                  rw [hc, hmean]
                  rcases eq_or_ne (∑' j : ℕ, (j : ℝ) * f j) 0 with h0 | h0
                  · simp [h0]
                  · field_simp [hF.1.ne']
                rw [hw]; exact hefp
              · -- defective cycles: the mean is ⊤ and the renewal sequence is summable
                have hmtop : extendedMean E.F = ⊤ := by
                  unfold extendedMean
                  rw [eq_top_iff]
                  calc (⊤ : ENNReal) = ∫⁻ u in {⊤}, u ∂E.F := by
                        rw [lintegral_singleton]; simp [hdef]
                    _ ≤ ∫⁻ u, u ∂E.F := setLIntegral_le_lintegral _ _
                have hc0 : c = 0 := by simp [hc, hmtop]
                have hsumu : Summable u := by
                  have := E.cycle_probability
                  have := E.probability z
                  have hKprob : IsProbabilityMeasure (E.K z) := by
                    rw [← E.delay_law z]; exact Measure.isProbabilityMeasure_map (E.measurable 0).aemeasurable
                  have hu0 : ∀ k, 0 ≤ u k := fun k => tsum_nonneg (fun n => ENNReal.toReal_nonneg)
                  have hf0 : ∀ j, 0 ≤ f j := fun j => ENNReal.toReal_nonneg
                  have hg0 : ∀ j, 0 ≤ g j := fun j => ENNReal.toReal_nonneg
                  have hinj : Function.Injective (fun n : ℕ => ENNReal.ofReal ((n : ℝ) * w)) := by
                    intro m n hmn
                    have h1 := congrArg ENNReal.toReal hmn
                    simp only at h1
                    rw [ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) hF.1.le),
                      ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) hF.1.le)] at h1
                    have := mul_right_cancel₀ hF.1.ne' h1
                    exact_mod_cast this
                  set β : ℝ := 1 - (E.F {⊤}).toReal with hβ
                  have hβ1 : β < 1 := by
                    have : 0 < (E.F {⊤}).toReal :=
                      ENNReal.toReal_pos hdef (measure_ne_top _ _)
                    linarith
                  have hfsum : ∀ N, ∑ j ∈ Finset.range N, f j ≤ β := by
                    intro N
                    have hdisj : Set.PairwiseDisjoint (↑(Finset.range N))
                        (fun j : ℕ => ({ENNReal.ofReal ((j : ℝ) * w)} : Set ENNReal)) := by
                      intro i _ j _ hij
                      simp only [Function.onFun, Set.disjoint_singleton]
                      exact fun h => hij (hinj h)
                    have h1 : ∑ j ∈ Finset.range N, E.F {ENNReal.ofReal ((j : ℝ) * w)} =
                        E.F (⋃ j ∈ Finset.range N, {ENNReal.ofReal ((j : ℝ) * w)}) :=
                      (measure_biUnion_finset hdisj (fun _ _ => measurableSet_singleton _)).symm
                    have h2 : (⋃ j ∈ Finset.range N, ({ENNReal.ofReal ((j : ℝ) * w)} : Set ENNReal)) ⊆
                        {⊤}ᶜ := by
                      intro x hx
                      simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hx
                      obtain ⟨j, -, rfl⟩ := hx
                      exact ENNReal.ofReal_ne_top
                    have h3 : E.F {⊤}ᶜ = 1 - E.F {⊤} := prob_compl_eq_one_sub (measurableSet_singleton _)
                    calc ∑ j ∈ Finset.range N, f j
                        = (∑ j ∈ Finset.range N, E.F {ENNReal.ofReal ((j : ℝ) * w)}).toReal := by
                          rw [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
                      _ = (E.F (⋃ j ∈ Finset.range N, {ENNReal.ofReal ((j : ℝ) * w)})).toReal := by rw [h1]
                      _ ≤ (E.F {⊤}ᶜ).toReal := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono h2)
                      _ = β := by
                          rw [h3, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top]
                          simp [hβ]
                  have hgsum : ∀ N, ∑ j ∈ Finset.range N, g j ≤ 1 := by
                    intro N
                    have hdisj : Set.PairwiseDisjoint (↑(Finset.range N))
                        (fun j : ℕ => ({ENNReal.ofReal ((j : ℝ) * w)} : Set ENNReal)) := by
                      intro i _ j _ hij
                      simp only [Function.onFun, Set.disjoint_singleton]
                      exact fun h => hij (hinj h)
                    have h1 : ∑ j ∈ Finset.range N, E.K z {ENNReal.ofReal ((j : ℝ) * w)} =
                        E.K z (⋃ j ∈ Finset.range N, {ENNReal.ofReal ((j : ℝ) * w)}) :=
                      (measure_biUnion_finset hdisj (fun _ _ => measurableSet_singleton _)).symm
                    calc ∑ j ∈ Finset.range N, g j
                        = (∑ j ∈ Finset.range N, E.K z {ENNReal.ofReal ((j : ℝ) * w)}).toReal := by
                          rw [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
                      _ = (E.K z (⋃ j ∈ Finset.range N, {ENNReal.ofReal ((j : ℝ) * w)})).toReal := by rw [h1]
                      _ ≤ 1 := by
                          have := prob_le_one (μ := E.K z)
                            (s := ⋃ j ∈ Finset.range N, {ENNReal.ofReal ((j : ℝ) * w)})
                          exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
                  have hconv : ∀ N, ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range (k + 1), f j * u (k - j) ≤
                      β * ∑ k ∈ Finset.range N, u k := by
                    intro N
                    have e1 : ∀ k ∈ Finset.range N, ∑ j ∈ Finset.range (k + 1), f j * u (k - j) =
                        ∑ j ∈ Finset.range N, (if j ≤ k then f j * u (k - j) else 0) := by
                      intro k hk
                      rw [Finset.mem_range] at hk
                      rw [← Finset.sum_filter]
                      apply Finset.sum_congr _ (fun _ _ => rfl)
                      ext j; simp only [Finset.mem_range, Finset.mem_filter]; omega
                    rw [Finset.sum_congr rfl e1, Finset.sum_comm]
                    have e2 : ∀ j ∈ Finset.range N,
                        ∑ k ∈ Finset.range N, (if j ≤ k then f j * u (k - j) else 0) ≤
                          f j * ∑ k ∈ Finset.range N, u k := by
                      intro j hj
                      rw [Finset.mul_sum]
                      have : ∑ k ∈ Finset.range N, (if j ≤ k then f j * u (k - j) else 0) =
                          ∑ i ∈ Finset.range (N - j), f j * u i := by
                        rw [← Finset.sum_filter]
                        have : (Finset.range N).filter (fun k => j ≤ k) = Finset.Ico j N := by
                          ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
                        rw [this, Finset.sum_Ico_eq_sum_range]
                        apply Finset.sum_congr rfl; intro i _; congr 2; omega
                      rw [this]
                      apply Finset.sum_le_sum_of_subset_of_nonneg
                      · intro i; simp only [Finset.mem_range]; omega
                      · intro i _ _; exact mul_nonneg (hf0 j) (hu0 i)
                    calc _ ≤ ∑ j ∈ Finset.range N, f j * ∑ k ∈ Finset.range N, u k := Finset.sum_le_sum e2
                      _ = (∑ j ∈ Finset.range N, f j) * ∑ k ∈ Finset.range N, u k := by
                          rw [Finset.sum_mul]
                      _ ≤ β * ∑ k ∈ Finset.range N, u k :=
                          mul_le_mul_of_nonneg_right (hfsum N) (Finset.sum_nonneg (fun k _ => hu0 k))
                  refine summable_of_sum_range_le hu0 (c := 1 / (1 - β)) (fun N => ?_)
                  have hU : ∑ k ∈ Finset.range N, u k ≤ 1 + β * ∑ k ∈ Finset.range N, u k := by
                    calc ∑ k ∈ Finset.range N, u k
                        = ∑ k ∈ Finset.range N, g k +
                          ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range (k + 1), f j * u (k - j) := by
                          rw [← Finset.sum_add_distrib]
                          exact Finset.sum_congr rfl (fun k _ => hreq k)
                      _ ≤ 1 + β * ∑ k ∈ Finset.range N, u k := add_le_add (hgsum N) (hconv N)
                  rw [le_div_iff₀ (by linarith)]
                  nlinarith
                rw [hc0]; exact hsumu.tendsto_atTop_zero
            have hbound : ∃ C : ℝ, ∀ k, 0 ≤ u k ∧ u k ≤ C := by
              obtain ⟨C, hC⟩ := hrenew.bddAbove_range
              exact ⟨C, fun k => ⟨tsum_nonneg (fun n => ENNReal.toReal_nonneg), hC ⟨k, rfl⟩⟩⟩
            have hdecomp : ∀ p : ℕ, |a p - ∑' q : ℕ, (if q ≤ p then u (p - q) * kk q else 0)| ≤ d p := by
              intro p
              have := E.probability z
              set t : ℝ := (p : ℝ) * w + ξ with ht
              have ht0 : 0 ≤ t := add_nonneg (mul_nonneg (Nat.cast_nonneg _) hF.1.le) hphase.1
              -- the representation with B = univ
              have hrep : (E.P z {ω | E.x t ω ∈ A ∧ 0 < extCount E.τ t ω}).toReal =
                  ∫ ω in {ω | 0 < extCount E.τ t ω}, E.φ A (t - extLast E.τ t ω) ∂E.P z := by
                have h := E.repr z A hA t ht0 Set.univ MeasurableSet.univ
                simpa using h
              -- the atom decomposition of the renewal term (lattice support of all epochs)
              have hatoms : ∫ ω in {ω | 0 < extCount E.τ t ω}, E.φ A (t - extLast E.τ t ω) ∂E.P z =
                  ∑' q : ℕ, (if q ≤ p then u (p - q) * kk q else 0) := by
                have hw := hF.1
                have hSmeas : ∀ n, Measurable (extEpoch E.τ n) := by
                  intro n
                  have : extEpoch E.τ n = fun ω => ∑ i ∈ Finset.range (n + 1), E.τ i ω := rfl
                  rw [this]; exact Finset.measurable_sum _ (fun i _ => E.measurable i)
                have hSsucc : ∀ n ω, extEpoch E.τ (n + 1) ω = extEpoch E.τ n ω + E.τ (n + 1) ω := by
                  intro n ω; simp only [extEpoch]; rw [Finset.sum_range_succ]
                have hSmono : ∀ ω, Monotone (fun n => extEpoch E.τ n ω) := by
                  intro ω m n hmn
                  exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega))
                have hS0 : ∀ ω, extEpoch E.τ 0 ω = E.τ 0 ω := by intro ω; simp [extEpoch]
                have hinj : Function.Injective (fun n : ℕ => ENNReal.ofReal ((n : ℝ) * w)) := by
                  intro m n hmn
                  have h1 := congrArg ENNReal.toReal hmn
                  simp only at h1
                  rw [ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) hF.1.le),
                    ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) hF.1.le)] at h1
                  have := mul_right_cancel₀ hF.1.ne' h1
                  exact_mod_cast this
                have hmle : ∀ m : ℕ, ((m : ℝ) * w ≤ t ↔ m ≤ p) := by
                  intro m; constructor
                  · intro h
                    have h1 : (m : ℝ) * w < ((p : ℝ) + 1) * w := by rw [ht] at h; nlinarith [hphase.2]
                    have h2 : (m : ℝ) < (p : ℝ) + 1 := lt_of_mul_lt_mul_right h1 hw.le
                    have : m < p + 1 := by exact_mod_cast h2
                    omega
                  · intro h
                    have : (m : ℝ) ≤ p := by exact_mod_cast h
                    rw [ht]; nlinarith [hphase.1]
                have hgood : ∀ᵐ ω ∂E.P z, ∀ i, E.τ i ω = ⊤ ∨
                    ∃ k : ℕ, E.τ i ω = ENNReal.ofReal ((k : ℝ) * w) := by
                  rw [ae_all_iff]; intro i
                  cases i with
                  | zero =>
                    have h := hK
                    rw [OnLattice, ← E.delay_law z] at h
                    exact ae_of_ae_map (E.measurable 0).aemeasurable h
                  | succ n =>
                    have h := hF.2.1
                    rw [OnLattice, ← E.cycle_law z n] at h
                    exact ae_of_ae_map (E.measurable _).aemeasurable h
                have hSlat : ∀ᵐ ω ∂E.P z, ∀ n, extEpoch E.τ n ω = ⊤ ∨
                    ∃ k : ℕ, extEpoch E.τ n ω = ENNReal.ofReal ((k : ℝ) * w) := by
                  filter_upwards [hgood] with ω hω n
                  induction n with
                  | zero => rw [hS0]; exact hω 0
                  | succ n ih =>
                    rw [hSsucc]
                    rcases ih with h | ⟨a', hka⟩
                    · left; rw [h, top_add]
                    · rcases hω (n + 1) with h' | ⟨b', hkb⟩
                      · left; rw [h', add_top]
                      · right; refine ⟨a' + b', ?_⟩
                        rw [hka, hkb, ← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hw.le)
                          (mul_nonneg (Nat.cast_nonneg _) hw.le)]
                        push_cast; ring_nf
                have hfin : ∀ ω, (∀ n, extEpoch E.τ n ω = ⊤ ∨
                    ∃ k : ℕ, extEpoch E.τ n ω = ENNReal.ofReal ((k : ℝ) * w)) →
                    ∀ n, extEpoch E.τ n ω ≤ ENNReal.ofReal t → ∃ m ∈ Finset.range (p + 1),
                      extEpoch E.τ n ω = ENNReal.ofReal ((m : ℝ) * w) := by
                  intro ω hl n hle
                  rcases hl n with h | ⟨k, hk⟩
                  · rw [h] at hle; exact absurd hle (not_le.2 ENNReal.ofReal_lt_top)
                  · refine ⟨k, ?_, hk⟩
                    rw [hk, ENNReal.ofReal_le_ofReal_iff ht0] at hle
                    rw [Finset.mem_range]; have := (hmle k).1 hle; omega
                have hnull : E.P z {ω | ∀ n, extEpoch E.τ n ω ≤ ENNReal.ofReal t} = 0 := by
                  have hle : ∀ n, (E.P z {ω | ∀ n, extEpoch E.τ n ω ≤ ENNReal.ofReal t}).toReal ≤
                      ∑ m ∈ Finset.range (p + 1),
                        (E.P z {ω | extEpoch E.τ n ω = ENNReal.ofReal ((m : ℝ) * w)}).toReal := by
                    intro n
                    rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
                    apply ENNReal.toReal_mono (ENNReal.sum_ne_top.2 (fun _ _ => measure_ne_top _ _))
                    calc E.P z {ω | ∀ n, extEpoch E.τ n ω ≤ ENNReal.ofReal t}
                        ≤ E.P z (⋃ m ∈ Finset.range (p + 1),
                            {ω | extEpoch E.τ n ω = ENNReal.ofReal ((m : ℝ) * w)}) := by
                          apply measure_mono_ae
                          filter_upwards [hSlat] with ω hl
                          intro hω
                          obtain ⟨m, hm, hm'⟩ := hfin ω hl n (hω n)
                          exact Set.mem_biUnion hm hm'
                      _ ≤ _ := measure_biUnion_finset_le _ _
                  have htend : Tendsto (fun n => ∑ m ∈ Finset.range (p + 1),
                      (E.P z {ω | extEpoch E.τ n ω = ENNReal.ofReal ((m : ℝ) * w)}).toReal)
                      atTop (𝓝 0) := by
                    have := tendsto_finset_sum (Finset.range (p + 1))
                      (fun m _ => (hUsum m).tendsto_atTop_zero)
                    simpa using this
                  have h0 := ge_of_tendsto' htend hle
                  rcases (ENNReal.toReal_eq_zero_iff _).1 (le_antisymm h0 ENNReal.toReal_nonneg) with h | h
                  · exact h
                  · exact absurd h (measure_ne_top _ _)
                have hcnt : ∀ ω, (0 < extCount E.τ t ω ↔ E.τ 0 ω ≤ ENNReal.ofReal t) := by
                  intro ω
                  simp only [extCount, Set.encard_pos]
                  constructor
                  · rintro ⟨n, -, hn⟩
                    refine le_trans ?_ hn
                    rw [← hS0]; exact hSmono ω (Nat.zero_le n)
                  · intro h
                    exact ⟨0, ht0, by rw [hS0]; exact h⟩
                let Ev : ℕ → ℕ → Set Ω := fun n m => {ω | extEpoch E.τ n ω = ENNReal.ofReal ((m : ℝ) * w) ∧
                  ENNReal.ofReal t < extEpoch E.τ (n + 1) ω}
                let D : ℕ → Set Ω := fun n => ⋃ m ∈ Finset.range (p + 1), Ev n m
                have hEvm : ∀ n m, MeasurableSet (Ev n m) := fun n m =>
                  ((hSmeas n) (measurableSet_singleton _)).inter
                    (measurableSet_lt measurable_const (hSmeas (n + 1)))
                have hDm : ∀ n, MeasurableSet (D n) := fun n =>
                  Finset.measurableSet_biUnion _ (fun m _ => hEvm n m)
                have hEvle : ∀ n m ω, ω ∈ Ev n m → m ≤ p → extEpoch E.τ n ω ≤ ENNReal.ofReal t := by
                  intro n m ω hω hm
                  rw [hω.1]; exact ENNReal.ofReal_le_ofReal ((hmle m).2 hm)
                have hDsub : (⋃ n, D n) ⊆ {ω | 0 < extCount E.τ t ω} := by
                  intro ω hω
                  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hω
                  obtain ⟨m, hm, hω'⟩ := Set.mem_iUnion₂.1 hn
                  rw [Finset.mem_range] at hm
                  show 0 < extCount E.τ t ω
                  rw [hcnt, ← hS0]
                  exact le_trans (hSmono ω (Nat.zero_le n)) (hEvle n m ω hω' (by omega))
                have hCeq : {ω | 0 < extCount E.τ t ω} =ᵐ[E.P z] ⋃ n, D n := by
                  have hn' := measure_eq_zero_iff_ae_notMem.1 hnull
                  refine Filter.Eventually.set_eq ?_
                  filter_upwards [hSlat, hn'] with ω hl hn
                  constructor
                  · intro hC
                    change 0 < extCount E.τ t ω at hC
                    rw [hcnt, ← hS0] at hC
                    simp only [Set.mem_setOf_eq, not_forall, not_le] at hn
                    classical
                    have hN := Nat.find_spec hn
                    have hmin := fun k (hk : k < Nat.find hn) => Nat.find_min hn hk
                    generalize Nat.find hn = N at hN hmin
                    have hN0 : N ≠ 0 := by
                      intro h0; rw [h0] at hN; exact absurd hC (not_le.2 hN)
                    obtain ⟨n, hn1⟩ : ∃ n, N = n + 1 := Nat.exists_eq_succ_of_ne_zero hN0
                    have hnle : extEpoch E.τ n ω ≤ ENNReal.ofReal t := not_lt.1 (hmin n (by omega))
                    obtain ⟨m, hm, hm'⟩ := hfin ω hl n hnle
                    refine Set.mem_iUnion.2 ⟨n, Set.mem_biUnion hm ⟨hm', ?_⟩⟩
                    rw [← hn1]; exact hN
                  · intro h; exact hDsub h
                have hdisjD : Pairwise (Function.onFun Disjoint D) := by
                  intro i j hij
                  rw [Function.onFun, Set.disjoint_left]
                  intro ω hi hj
                  obtain ⟨m, hm, hi'⟩ := Set.mem_iUnion₂.1 hi
                  obtain ⟨m', hm', hj'⟩ := Set.mem_iUnion₂.1 hj
                  rw [Finset.mem_range] at hm hm'
                  have hi3 := hEvle i m ω hi' (by omega)
                  have hj3 := hEvle j m' ω hj' (by omega)
                  rcases lt_or_gt_of_ne hij with h | h
                  · exact absurd (lt_of_lt_of_le hi'.2 (hSmono ω (show i + 1 ≤ j by omega)))
                      (not_lt.2 hj3)
                  · exact absurd (lt_of_lt_of_le hj'.2 (hSmono ω (show j + 1 ≤ i by omega)))
                      (not_lt.2 hi3)
                have hdisjE : ∀ n, Set.Pairwise (↑(Finset.range (p + 1))) (Function.onFun Disjoint (Ev n)) := by
                  intro n m _ m' _ hmm
                  rw [Function.onFun, Set.disjoint_left]
                  intro ω h1 h2
                  exact hmm (hinj (h1.1.symm.trans h2.1))
                have hlast : ∀ n m ω, ω ∈ Ev n m → m ≤ p → extLast E.τ t ω = (m : ℝ) * w := by
                  intro n m ω hω hm
                  have hle := hEvle n m ω hω hm
                  obtain ⟨h1, h2⟩ := hω
                  have hsup : (⨆ k : ℕ, if extEpoch E.τ k ω ≤ ENNReal.ofReal t then extEpoch E.τ k ω else 0)
                      = extEpoch E.τ n ω := by
                    apply le_antisymm
                    · apply iSup_le; intro k
                      split_ifs with hk
                      · rcases le_or_gt k n with hkn | hkn
                        · exact hSmono ω hkn
                        · exact absurd hk (not_le.2 (lt_of_lt_of_le h2 (hSmono ω (show n + 1 ≤ k by omega))))
                      · exact bot_le
                    · refine le_trans ?_ (le_iSup _ n)
                      rw [if_pos hle]
                  unfold extLast; rw [hsup, h1, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) hw.le)]
                have hprob : ∀ n m, m ≤ p → E.P z (Ev n m) =
                    E.P z {ω | extEpoch E.τ n ω = ENNReal.ofReal ((m : ℝ) * w)} *
                      E.F (Set.Ioi (ENNReal.ofReal (t - (m : ℝ) * w))) := by
                  intro n m hm
                  have hmt := (hmle m).2 hm
                  have hsplitT : ENNReal.ofReal t =
                      ENNReal.ofReal (t - (m : ℝ) * w) + ENNReal.ofReal ((m : ℝ) * w) := by
                    rw [← ENNReal.ofReal_add (by linarith) (mul_nonneg (Nat.cast_nonneg _) hw.le)]
                    congr 1; ring
                  have hset : Ev n m = extEpoch E.τ n ⁻¹' {ENNReal.ofReal ((m : ℝ) * w)} ∩
                      E.τ (n + 1) ⁻¹' Set.Ioi (ENNReal.ofReal (t - (m : ℝ) * w)) := by
                    ext ω
                    simp only [Ev, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage,
                      Set.mem_singleton_iff, Set.mem_Ioi]
                    constructor
                    · rintro ⟨h1, h2⟩
                      refine ⟨h1, ?_⟩
                      rw [hSsucc, h1, hsplitT, add_comm (ENNReal.ofReal ((m : ℝ) * w))] at h2
                      exact (ENNReal.add_lt_add_iff_right ENNReal.ofReal_ne_top).1 h2
                    · rintro ⟨h1, h2⟩
                      refine ⟨h1, ?_⟩
                      rw [hSsucc, h1, hsplitT, add_comm (ENNReal.ofReal ((m : ℝ) * w))]
                      exact (ENNReal.add_lt_add_iff_right ENNReal.ofReal_ne_top).2 h2
                  rw [hset]
                  have hind : ProbabilityTheory.IndepFun (extEpoch E.τ n) (E.τ (n + 1)) (E.P z) := by
                    have h := (E.independent z).indepFun_finsetSum_of_notMem E.measurable
                      (s := Finset.range (n + 1)) (i := n + 1) (by simp)
                    have heq : (∑ j ∈ Finset.range (n + 1), E.τ j) = extEpoch E.τ n := by
                      funext ω; simp [extEpoch, Finset.sum_apply]
                    rwa [heq] at h
                  rw [hind.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton _) measurableSet_Ioi]
                  congr 1
                  rw [← E.cycle_law z n, Measure.map_apply (E.measurable _) measurableSet_Ioi]
                have hIC := E.integrable_repr z A hA t ht0
                have hint : IntegrableOn (fun ω => E.φ A (t - extLast E.τ t ω)) (⋃ n, D n) (E.P z) :=
                  hIC.mono_set hDsub
                rw [setIntegral_congr_set hCeq, integral_iUnion hDm hdisjD hint]
                have hDn : ∀ n, ∫ ω in D n, E.φ A (t - extLast E.τ t ω) ∂E.P z =
                    ∑ m ∈ Finset.range (p + 1),
                      (E.P z {ω | extEpoch E.τ n ω = ENNReal.ofReal ((m : ℝ) * w)}).toReal *
                        ((E.F (Set.Ioi (ENNReal.ofReal (t - (m : ℝ) * w)))).toReal *
                          E.φ A (t - (m : ℝ) * w)) := by
                  intro n
                  rw [integral_biUnion_finset _ (fun m _ => hEvm n m) (hdisjE n)
                    (fun m hm => hint.mono_set (fun ω hω => Set.mem_iUnion.2 ⟨n, Set.mem_biUnion hm hω⟩))]
                  refine Finset.sum_congr rfl (fun m hm => ?_)
                  have hm' : m ≤ p := by rw [Finset.mem_range] at hm; omega
                  rw [setIntegral_congr_fun (hEvm n m)
                    (g := fun _ => E.φ A (t - (m : ℝ) * w)) (fun ω hω => by
                      simp only; rw [hlast n m ω hω hm'])]
                  rw [setIntegral_const, smul_eq_mul, Measure.real_def, hprob n m hm', ENNReal.toReal_mul]
                  ring
                simp_rw [hDn]
                rw [Summable.tsum_finsetSum (fun m _ => (hUsum m).mul_right _)]
                simp_rw [tsum_mul_right]
                rw [tsum_eq_sum (s := Finset.range (p + 1)) (fun q hq => by
                  rw [Finset.mem_range] at hq; rw [if_neg (by omega)])]
                rw [Finset.sum_congr rfl (fun q hq => if_pos (by rw [Finset.mem_range] at hq; omega))]
                conv_rhs => rw [← Finset.sum_range_reflect]
                refine Finset.sum_congr rfl (fun m hm => ?_)
                rw [Finset.mem_range] at hm
                have h1 : p + 1 - 1 - m = p - m := by omega
                have h2 : p - (p - m) = m := by omega
                rw [h1, h2]
                have h3 : ((p - m : ℕ) : ℝ) * w + ξ = t - (m : ℝ) * w := by
                  rw [Nat.cast_sub (by omega), ht]; ring
                simp only [hkk, hu, kernel]
                rw [h3]; ring
              -- before the first renewal
              have hzero : {ω | E.x t ω ∈ A ∧ ¬ 0 < extCount E.τ t ω} ⊆
                  {ω | ENNReal.ofReal t < E.τ 0 ω} := by
                intro ω hω
                simp only [Set.mem_setOf_eq, not_lt, nonpos_iff_eq_zero, Set.encard_eq_zero,
                  extCount] at hω ⊢
                by_contra hle
                push_neg at hle
                have : (0 : ℕ) ∈ {n : ℕ | 0 ≤ t ∧ extEpoch E.τ n ω ≤ ENNReal.ofReal t} := by
                  refine ⟨ht0, ?_⟩
                  simpa [extEpoch] using hle
                rw [hω.2] at this
                exact this
              have hsplit : E.P z {ω | E.x t ω ∈ A} = E.P z {ω | E.x t ω ∈ A ∧ 0 < extCount E.τ t ω} +
                  E.P z {ω | E.x t ω ∈ A ∧ ¬ 0 < extCount E.τ t ω} := by
                have hcnt : {ω | 0 < extCount E.τ t ω} = {ω | E.τ 0 ω ≤ ENNReal.ofReal t} := by
                  ext ω
                  simp only [Set.mem_setOf_eq, extCount, Set.encard_pos]
                  constructor
                  · rintro ⟨n, -, hn⟩
                    refine le_trans ?_ hn
                    have : extEpoch E.τ 0 ω ≤ extEpoch E.τ n ω := by
                      unfold extEpoch
                      exact Finset.sum_le_sum_of_subset (by simp)
                    simpa [extEpoch] using this
                  · intro h
                    exact ⟨0, ht0, by simpa [extEpoch] using h⟩
                have hmc : MeasurableSet {ω | 0 < extCount E.τ t ω} := by
                  rw [hcnt]; exact measurableSet_le (E.measurable 0) measurable_const
                have hmx : MeasurableSet {ω | E.x t ω ∈ A} :=
                  E.measurable_x t (E.measurable_sets A hA)
                rw [← measure_inter_add_diff {ω | E.x t ω ∈ A} hmc]
                rfl
              have hle0 : (E.P z {ω | E.x t ω ∈ A ∧ ¬ 0 < extCount E.τ t ω}).toReal ≤ d p :=
                ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hzero)
              have ha' : a p = (E.P z {ω | E.x t ω ∈ A ∧ 0 < extCount E.τ t ω}).toReal +
                  (E.P z {ω | E.x t ω ∈ A ∧ ¬ 0 < extCount E.τ t ω}).toReal := by
                simp only [ha]
                rw [hsplit, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
              rw [ha', hrep, hatoms, add_sub_cancel_left, abs_of_nonneg ENNReal.toReal_nonneg]
              exact hle0
            have hdelay : Tendsto d atTop (𝓝 0) := by
              have := E.probability z
              have hKprob : IsProbabilityMeasure (E.K z) := by
                rw [← E.delay_law z]; exact Measure.isProbabilityMeasure_map (E.measurable 0).aemeasurable
              have hKtop : E.K z {⊤} = 0 := by
                have h1 : ({⊤} : Set ENNReal) = (Set.Iio ⊤)ᶜ := by
                  ext x; simp
                rw [h1, prob_compl_eq_zero_iff measurableSet_Iio]; exact hcertain
              have hdK : ∀ p : ℕ, d p = (E.K z (Set.Ioi (ENNReal.ofReal ((p : ℝ) * w + ξ)))).toReal := by
                intro p
                rw [← E.delay_law z, Measure.map_apply (E.measurable 0) measurableSet_Ioi]; rfl
              have hanti : Antitone (fun p : ℕ => Set.Ioi (ENNReal.ofReal ((p : ℝ) * w + ξ))) := by
                intro m n hmn
                apply Set.Ioi_subset_Ioi
                apply ENNReal.ofReal_le_ofReal
                have : (m : ℝ) ≤ n := by exact_mod_cast hmn
                nlinarith [hF.1]
              have hint : (⋂ p : ℕ, Set.Ioi (ENNReal.ofReal ((p : ℝ) * w + ξ))) = {⊤} := by
                ext x
                simp only [Set.mem_iInter, Set.mem_Ioi, Set.mem_singleton_iff]
                constructor
                · intro h
                  by_contra hx
                  obtain ⟨n, hn⟩ := exists_nat_gt (x.toReal / w)
                  have h2 := h n
                  have h3 : x.toReal < (n : ℝ) * w + ξ := by
                    rw [div_lt_iff₀ hF.1] at hn; linarith [hphase.1]
                  have : ENNReal.ofReal ((n : ℝ) * w + ξ) < ENNReal.ofReal ((n : ℝ) * w + ξ) := by
                    calc ENNReal.ofReal ((n : ℝ) * w + ξ) < x := h2
                      _ = ENNReal.ofReal x.toReal := (ENNReal.ofReal_toReal hx).symm
                      _ ≤ _ := ENNReal.ofReal_le_ofReal h3.le
                  exact lt_irrefl _ this
                · rintro rfl p; exact ENNReal.ofReal_lt_top
              have hT := tendsto_measure_iInter_atTop (μ := E.K z)
                (fun p => measurableSet_Ioi.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
              rw [hint, hKtop] at hT
              have hT2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hT
              simp only [ENNReal.toReal_zero] at hT2
              refine hT2.congr (fun p => ?_)
              rw [hdK p]; rfl
            have hmain : Tendsto (fun p : ℕ => ∑' q : ℕ, (if q ≤ p then u (p - q) * kk q else 0))
                atTop (𝓝 (c * ∑' q, kk q)) := by
              obtain ⟨C, hC⟩ := hbound
              rw [← tsum_mul_left]
              refine tendsto_tsum_of_dominated_convergence (bound := fun q => C * kk q)
                (hsum.mul_left C) ?_ ?_
              · intro q
                have h1 : Tendsto (fun p => u (p - q) * kk q) atTop (𝓝 (c * kk q)) :=
                  ((hrenew.comp (tendsto_sub_atTop_nat q)).mul_const _)
                refine h1.congr' ?_
                filter_upwards [eventually_ge_atTop q] with p hp
                simp [hp]
              · refine Eventually.of_forall (fun p q => ?_)
                split_ifs
                · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hC _).1 (hkk0 q))]
                  exact mul_le_mul_of_nonneg_right (hC _).2 (hkk0 q)
                · simp only [norm_zero]
                  exact mul_nonneg ((hC 0).1.trans (hC 0).2) (hkk0 q)
            have hlim : Tendsto a atTop (𝓝 (c * ∑' q, kk q)) := by
              have h2 : Tendsto (fun p => a p - ∑' q : ℕ, (if q ≤ p then u (p - q) * kk q else 0))
                  atTop (𝓝 0) := by
                refine squeeze_zero_norm (fun p => ?_) hdelay
                rw [Real.norm_eq_abs]; exact hdecomp p
              have := h2.add hmain
              simpa using this
            refine ⟨fun hinf => ?_, fun _ => hlim⟩
            have : c = 0 := by simp [hc, hinf]
            simpa [this] using hlim)
