-- Prove2me | solution 1 for BosonicResources.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-11-27T17:47:59.322861+00:00
-- url     : https://prove2.me/submissions/8a82214a-90d9-4d1c-a5e6-3b542877dbd1

import Mathlib
import Definitions.hex_8d.hex_ea.Def_BosonicLearn_successProb
import Theorems.hex_e3.hex_3a.Thm_BosonicResources_gaussian_measurement_law
import Theorems.hex_fa.hex_31.Thm_LogLogJam_Supplement_nonadaptive_transcript_product
import Theorems.hex_40.hex_70.Thm_BosonicLearn_traceDist_triangle
import Theorems.hex_79.hex_0e.Thm_BosonicResources_heterodyne_gaussian_packing
import Theorems.hex_33.hex_75.Thm_StatisticalLearning_iid_packing_kl_converse

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix
open BosonicLearn BosonicResources
open QAlgorithms.Papers.Independent.Dependency50.P33 (State traceSize NuclearExpansion)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)

private theorem traceSize_neg_le {I : Type} (X : Matrix I I ℂ) : traceSize (-X) ≤ traceSize X := by
  apply le_iInf
  intro e
  let f : NuclearExpansion (-X) := {
    left := fun k => -e.left k
    right := e.right
    summable := by simpa using e.summable
    coefficients := by
      intro i j
      change -(X i j) = ∑' k, -(e.left k i) * star (e.right k j)
      simp only [e.coefficients i j, neg_mul, tsum_neg] }
  exact (iInf_le _ f).trans (le_of_eq (by simp [f]))

private theorem traceDist_comm' {I : Type} (X Y : Matrix I I ℂ) :
    traceDist X Y = traceDist Y X := by
  have h (A B : Matrix I I ℂ) : traceDist A B ≤ traceDist B A := by
    unfold traceDist
    have h := traceSize_neg_le (B - A)
    rw [neg_sub] at h
    gcongr
  exact le_antisymm (h X Y) (h Y X)

/-- Closed trace-distance balls around a state are Borel sets of the trace-norm topology. -/
private lemma measurableSet_traceBall {I : Type} (ρ : State I) (ε : ℝ) (hε : 0 ≤ ε) :
    MeasurableSet {σ : State I | traceDist σ.coefficients ρ.coefficients ≤ ENNReal.ofReal ε} := by
  have e : {σ : State I | traceDist σ.coefficients ρ.coefficients ≤ ENNReal.ofReal ε} =
      ⋂ k : ℕ, {σ : State I | traceSize (σ.coefficients - ρ.coefficients) <
        ENNReal.ofReal (2 * ε + 1 / ((k : ℝ) + 1))} := by
    ext σ
    rw [Set.mem_iInter]
    show traceDist σ.coefficients ρ.coefficients ≤ ENNReal.ofReal ε ↔
      ∀ k : ℕ, traceSize (σ.coefficients - ρ.coefficients) <
        ENNReal.ofReal (2 * ε + 1 / ((k : ℝ) + 1))
    unfold traceDist
    rw [ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    have h2 : ENNReal.ofReal ε * 2 = ENNReal.ofReal (2 * ε) := by
      rw [mul_comm 2 ε, ENNReal.ofReal_mul hε]
      simp
    rw [h2]
    constructor
    · intro h k
      refine h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_)
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    · intro h
      refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show (0 : ℝ) < δ by exact_mod_cast hδ)
      refine (h k).le.trans ?_
      have h3 : ENNReal.ofReal (2 * ε) + (δ : ℝ≥0∞) = ENNReal.ofReal (2 * ε + δ) := by
        rw [ENNReal.ofReal_add (by positivity) δ.coe_nonneg, ENNReal.ofReal_coe_nnreal]
      rw [h3]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  rw [e]
  refine MeasurableSet.iInter fun k => ?_
  have ho : IsOpen {σ : State I | traceSize (σ.coefficients - ρ.coefficients) <
      ENNReal.ofReal (2 * ε + 1 / ((k : ℝ) + 1))} :=
    TopologicalSpace.isOpen_generateFrom_of_mem ⟨ρ, 2 * ε + 1 / ((k : ℝ) + 1), by positivity, rfl⟩
  exact MeasurableSpace.measurableSet_generateFrom ho


private theorem disjoint_traceBalls {I : Type} (ε : ℝ) (hε : 0 ≤ ε) (ρ τ : State I)
    (h : ENNReal.ofReal (2 * ε) < traceDist ρ.coefficients τ.coefficients) :
    Disjoint {σ : State I | traceDist σ.coefficients ρ.coefficients ≤ ENNReal.ofReal ε}
      {σ : State I | traceDist σ.coefficients τ.coefficients ≤ ENNReal.ofReal ε} := by
  apply Set.disjoint_left.mpr
  intro σ hρ hτ
  apply h.not_ge
  calc
    traceDist ρ.coefficients τ.coefficients ≤
      traceDist ρ.coefficients σ.coefficients + traceDist σ.coefficients τ.coefficients :=
      traceDist_triangle _ _ _
    _ ≤ ENNReal.ofReal ε + ENNReal.ofReal ε :=
      add_le_add (by rw [traceDist_comm']; exact hρ) hτ
    _ = ENNReal.ofReal (2 * ε) := by rw [two_mul, ENNReal.ofReal_add hε hε]

/-- Freeze the POVMs at the default history. This preserves the transcript on a
state whenever all histories at a given round have the same Born law on it. -/
private theorem transcript_of_history_independent_laws {n N : ℕ} {O : Type}
    [MeasurableSpace O] [Inhabited O] (sch : AdaptiveScheme n N O)
    (ρ : State (Occupation (Fin n)))
    (h : ∀ (t : Fin N) (x y : Fin t → O),
      (sch.povm t x).law ρ.coefficients = (sch.povm t y).law ρ.coefficients) :
    transcriptLaw sch ρ.coefficients =
      Measure.pi (fun i => (sch.povm i (fun _ => default)).law ρ.coefficients) := by
  let frozen : AdaptiveScheme n N O := {
    povm := fun t _ => sch.povm t (fun _ => default)
    round := fun σ t => Kernel.const _ (sch.round σ t (fun _ => default))
    round_markov := by
      intro σ t
      let _ := sch.round_markov σ t
      infer_instance
    round_born := by
      intro σ hσ t x
      exact sch.round_born σ hσ t (fun _ => default) }
  have hr : sch.round ρ.coefficients = frozen.round ρ.coefficients := by
    funext t
    apply Kernel.ext
    intro x
    change sch.round ρ.coefficients t x = sch.round ρ.coefficients t (fun _ => default)
    simpa only [sch.round_born _ ρ.density] using h t x (fun _ => default)
  calc
    transcriptLaw sch ρ.coefficients = transcriptLaw frozen ρ.coefficients :=
      congrArg (fun κ => sequentialLaw κ N le_rfl) hr
    _ = _ := LogLogJam.Supplement.nonadaptive_transcript_product frozen ρ (fun _ _ _ => rfl)

private theorem fixedSeedTranscript {n N : ℕ}
    (sch : AdaptiveScheme n N (EuclideanSpace ℝ (Fin n ⊕ Fin n)))
    (V : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (hV : ∀ t x, IsGaussianMeasurement (sch.povm t x) V)
    (ρ : State (Occupation (Fin n))) (μ : Fin n ⊕ Fin n → ℝ)
    (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (hρ : IsGaussianState ρ μ S) :
    transcriptLaw sch ρ.coefficients =
      Measure.pi (fun _ : Fin N => multivariateGaussian (WithLp.toLp 2 μ) (S + V)) := by
  have hround (i : Fin N) (x : Fin i → EuclideanSpace ℝ (Fin n ⊕ Fin n)) :=
    gaussian_measurement_law _ _ (hV i x) _ _ _ hρ
  rw [transcript_of_history_independent_laws sch ρ (fun t x y => (hround t x).trans (hround t y).symm)]
  simp_rw [hround]

private theorem sample_lower_of_kl {n N M : ℕ} {A B ε W : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hε : 0 < ε) (hW : 0 < W)
    (hM : 8 ≤ M) (hn : 0 < n) (hsize : A * (n : ℝ)^2 ≤ Real.log M)
    (htest : ENNReal.ofReal ((2/3) * Real.log M - Real.log 2) ≤
      (N : ℝ≥0∞) * ENNReal.ofReal (B * ε^2 / (W * n))) :
    (A / (3 * B)) * (W * (n : ℝ)^3 / ε^2) ≤ N := by
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  have hlogs : 3 * Real.log 2 ≤ Real.log M := by
    have h8 : (2 : ℝ)^3 ≤ M := by norm_num; exact_mod_cast hM
    simpa only [Real.log_pow, Nat.cast_ofNat] using
      (Real.log_le_log (by positivity : 0 < (2 : ℝ)^3) h8)
  have htest' : (2/3) * Real.log M - Real.log 2 ≤
      (N : ℝ) * (B * ε^2 / (W * n)) := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg N)]
    simpa using htest
  have hl : A * (n : ℝ)^2 ≤ 3 * ((N : ℝ) * (B * ε^2 / (W * n))) := by
    linarith only [htest', hlogs, hsize]
  have hden : 0 < W * (n : ℝ) := mul_pos hW hnr
  have ha : A * (n : ℝ)^2 * (W * n) ≤ 3 * (N : ℝ) * (B * ε^2) := by
    apply (le_div_iff₀ hden).mp
    calc A * (n : ℝ)^2 ≤ _ := hl
         _ = _ := by ring
  calc
    (A / (3 * B)) * (W * (n : ℝ)^3 / ε^2) =
        (A * (n : ℝ)^2 * (W * n)) / (3 * B * ε^2) := by field_simp
    _ ≤ (N : ℝ) := (div_le_iff₀ (by positivity)).mpr (by nlinarith only [ha])

theorem solution :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ ε : ℝ, 0 < ε → ε < 0.005 → ∀ E : ℝ, 1 < E →
      ∀ (N : ℕ) (Sch : AdaptiveScheme n N (EuclideanSpace ℝ (Fin n ⊕ Fin n)))
        (est : Kernel (Fin N → EuclideanSpace ℝ (Fin n ⊕ Fin n)) (State (Occupation (Fin n)))),
        IsMarkovKernel est →
        (∀ (t : Fin N) (x : Fin t → EuclideanSpace ℝ (Fin n ⊕ Fin n)),
          IsGaussianMeasurement (Sch.povm t x)
            ((1 / 2 : ℝ) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ))) →
        (∀ (ρ : State (Occupation (Fin n))) (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ),
          IsGaussianState ρ 0 S →
          (E • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) - S).PosSemidef →
          ENNReal.ofReal (2 / 3) ≤ successProb Sch est ρ.coefficients ε) →
        c * (E ^ 2 * (n : ℝ) ^ 3 / ε ^ 2) ≤ N := by
  obtain ⟨A, B, hA, hB, n₀, hpack⟩ := heterodyne_gaussian_packing
  refine ⟨A / (3 * B), by positivity, max n₀ 1, ?_⟩
  intro n hn ε hε hcut E hE N sch est hest hseed hsucc
  have hn' : n₀ ≤ n := (le_max_left _ _).trans hn
  have hnpos : 0 < n := (le_max_right n₀ 1).trans hn
  obtain ⟨M, ρ, S, hM, hsize, hparam, hsep, hkl⟩ := hpack n hn' ε hε hcut E hE
  let P (i : Fin M) := multivariateGaussian 0 (S i + (1 / 2 : ℝ) • 1)
  let balls (i : Fin M) := {σ : State (Occupation (Fin n)) |
    traceDist σ.coefficients (ρ i).coefficients ≤ ENNReal.ofReal ε}
  have hm : 0 < M := by omega
  let ref : Fin M := ⟨0, hm⟩
  let _ := hest
  have hmeas (i : Fin M) : MeasurableSet (balls i) := measurableSet_traceBall (ρ i) ε hε.le
  have hdis : Pairwise (fun i j => Disjoint (balls i) (balls j)) :=
    fun i j hij => disjoint_traceBalls ε hε.le (ρ i) (ρ j) (hsep i j hij)
  have hs (i : Fin M) : ENNReal.ofReal (2 / 3) ≤
      ((Measure.pi fun _ : Fin N => P i).bind est) (balls i) := by
    obtain ⟨hG, hS⟩ := hparam i
    rw [Measure.bind_apply (hmeas i) est.aemeasurable]
    have h := hsucc (ρ i) (S i) hG hS
    unfold successProb at h
    rw [fixedSeedTranscript sch _ hseed (ρ i) 0 (S i) hG] at h
    exact h
  have htest := StatisticalLearning.iid_packing_kl_converse hm N P (P ref) est balls hmeas hdis
    (2 / 3) (B * ε ^ 2 / (E ^ 2 * n)) (fun i => hkl i ref) hs
  exact sample_lower_of_kl hA hB hε (by positivity : 0 < E ^ 2) hM hnpos hsize htest
