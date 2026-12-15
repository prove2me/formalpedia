-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P33.monitoringInterference
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:52:27.753717+00:00
-- url     : https://prove2.me/submissions/ac24c24b-b21b-4ffc-b8e1-e4db443d6c25

import Definitions.hex_d3.hex_3e.Def_QAlgorithms_Papers_Independent_Intakethird100_P33

noncomputable section

open scoped BigOperators ENNReal

open QAlgorithms.Papers.Independent.Intakethird100.P33
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity rankOne)
open QAlgorithms.Papers.Independent.Dependency50.P39 (coherentCoefficient)
open QAlgorithms.Papers.Independent.Support50.P48 (vacuumAmplitude)
open QAlgorithms.Papers.Independent.Next46.P32 (FockPOVM realFockTracePair)
open QAlgorithms.Papers.Independent.Dependency50.P34
  (TwoModeFock fockKet photonMean)
open QAlgorithms.Papers.Independent.Frontier18.P14
  (coherentPair coherentPairCoefficients)

attribute [local instance] Classical.propDecidable

attribute [local instance] Classical.decEq

def pois (l : ℝ) (n : ℕ) : ℝ := Real.exp (-l) * (l ^ n / (n.factorial : ℝ))

lemma pois_nonneg {l : ℝ} (hl : 0 ≤ l) (n : ℕ) : 0 ≤ pois l n := by
  unfold pois; positivity

lemma pois_hasSum {l : ℝ} (hl : 0 ≤ l) : HasSum (pois l) 1 := by
  have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) l
  rw [← Real.exp_eq_exp_ℝ] at h
  have h2 := h.mul_left (Real.exp (-l))
  rw [← Real.exp_add] at h2
  rw [show -l + l = 0 by ring, Real.exp_zero] at h2
  exact h2

lemma pois_mean_hasSum {l : ℝ} (hl : 0 ≤ l) : HasSum (fun n : ℕ => (n : ℝ) * pois l n) l := by
  have h := (pois_hasSum hl).mul_left l
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
  have e : (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * pois l (n + 1)) = fun i => l * pois l i := by
    funext n
    simp only [pois, Nat.factorial_succ, pow_succ]
    push_cast
    have : (n.factorial : ℝ) ≠ 0 := by positivity
    have : ((n:ℝ) + 1) ≠ 0 := by positivity
    field_simp
  rw [e]
  simpa using h

lemma pois_pos_hasSum {l : ℝ} (hl : 0 ≤ l) :
    HasSum (fun n : ℕ => if 0 < n then pois l n else 0) (1 - Real.exp (-l)) := by
  have h := (pois_hasSum hl).sub (hasSum_ite_eq 0 (pois l 0))
  have e : (fun n : ℕ => if 0 < n then pois l n else 0) =
      fun b => pois l b - if b = 0 then pois l 0 else 0 := by
    funext n
    by_cases hn : n = 0 <;> simp [hn, Nat.pos_iff_ne_zero]
  rw [e]
  simpa [pois] using h

lemma prod_hasSum {f g : ℕ → ℝ} {s t : ℝ} (hf : HasSum f s) (hg : HasSum g t)
    (hf0 : ∀ n, 0 ≤ f n) (hg0 : ∀ n, 0 ≤ g n) :
    HasSum (fun nm : ℕ × ℕ => f nm.1 * g nm.2) (s * t) :=
  hf.mul hg (Summable.mul_of_nonneg hf.summable hg.summable (fun n => hf0 n) (fun n => hg0 n))

lemma normSq_cc (a : ℂ) (n : ℕ) :
    Complex.normSq (QAlgorithms.Papers.Independent.Frontier18.P14.coherentCoefficient a n)
      = pois (Complex.normSq a) n := by
  unfold QAlgorithms.Papers.Independent.Frontier18.P14.coherentCoefficient pois
  rw [map_div₀, map_mul, map_pow, Complex.normSq_ofReal, Complex.normSq_ofReal]
  have h1 : Real.exp (-Complex.normSq a / 2) * Real.exp (-Complex.normSq a / 2)
      = Real.exp (-Complex.normSq a) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : (Real.sqrt (n.factorial : ℝ)) * (Real.sqrt (n.factorial : ℝ)) = n.factorial :=
    Real.mul_self_sqrt (by positivity)
  rw [h1, h2]
  ring

lemma cpc_normSq (a b : ℂ) (nm : ℕ × ℕ) :
    Complex.normSq (coherentPairCoefficients a b nm) =
      pois (Complex.normSq a) nm.1 * pois (Complex.normSq b) nm.2 := by
  unfold coherentPairCoefficients
  rw [map_mul, normSq_cc, normSq_cc]

lemma cp_hasSum (a b : ℂ) :
    HasSum (fun nm : ℕ × ℕ => Complex.normSq (coherentPairCoefficients a b nm)) 1 := by
  have h := prod_hasSum (pois_hasSum (Complex.normSq_nonneg a)) (pois_hasSum (Complex.normSq_nonneg b))
    (pois_nonneg (Complex.normSq_nonneg a)) (pois_nonneg (Complex.normSq_nonneg b))
  simp only [mul_one] at h
  simpa [cpc_normSq] using h

lemma cp_mem (a b : ℂ) : Memℓp (coherentPairCoefficients a b) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  have := (cp_hasSum a b).summable
  simpa [Complex.sq_norm] using this

lemma cp_apply (a b : ℂ) (nm : ℕ × ℕ) : coherentPair a b nm = coherentPairCoefficients a b nm := by
  unfold coherentPair
  rw [dif_pos (cp_mem a b)]

lemma cp_norm (a b : ℂ) : ‖coherentPair a b‖ = 1 := by
  have h := lp.norm_rpow_eq_tsum (p := (2 : ENNReal)) (by norm_num) (coherentPair a b)
  have e : ∑' i, ‖coherentPair a b i‖ ^ (2:ℝ) = 1 := by
    have := (cp_hasSum a b).tsum_eq
    simpa [cp_apply, Complex.sq_norm, Real.rpow_two] using this
  norm_num only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  have h3 : ‖coherentPair a b‖ ^ 2 = 1 := by rw [h]; simpa [Real.rpow_two] using e
  have h4 := norm_nonneg (coherentPair a b)
  nlinarith

lemma cp_mean0_hasSum (a b : ℂ) :
    HasSum (fun nm : ℕ × ℕ => (nm.1 : ℝ) * Complex.normSq (coherentPair a b nm)) (Complex.normSq a) := by
  have h := prod_hasSum (pois_mean_hasSum (Complex.normSq_nonneg a)) (pois_hasSum (Complex.normSq_nonneg b))
    (fun n => mul_nonneg (Nat.cast_nonneg n) (pois_nonneg (Complex.normSq_nonneg a) n))
    (pois_nonneg (Complex.normSq_nonneg b))
  simp only [mul_one] at h
  convert h using 2 with nm
  rw [cp_apply, cpc_normSq]; ring

lemma cp_mean1_hasSum (a b : ℂ) :
    HasSum (fun nm : ℕ × ℕ => (nm.2 : ℝ) * Complex.normSq (coherentPair a b nm)) (Complex.normSq b) := by
  have h := prod_hasSum (pois_hasSum (Complex.normSq_nonneg a)) (pois_mean_hasSum (Complex.normSq_nonneg b))
    (pois_nonneg (Complex.normSq_nonneg a))
    (fun n => mul_nonneg (Nat.cast_nonneg n) (pois_nonneg (Complex.normSq_nonneg b) n))
  simp only [one_mul] at h
  convert h using 2 with nm
  rw [cp_apply, cpc_normSq]; ring

lemma cp_click0 (a b : ℂ) : opticalClick (coherentPair a b) 0 = 1 - Real.exp (-Complex.normSq a) := by
  have h := prod_hasSum (pois_pos_hasSum (Complex.normSq_nonneg a)) (pois_hasSum (Complex.normSq_nonneg b))
    (fun n => by by_cases h : 0 < n <;> simp [h, pois_nonneg (Complex.normSq_nonneg a) n])
    (pois_nonneg (Complex.normSq_nonneg b))
  simp only [mul_one] at h
  unfold opticalClick
  rw [← h.tsum_eq]
  congr 1
  funext nm
  simp only [if_true]
  rw [cp_apply, cpc_normSq]
  split_ifs <;> simp

lemma cp_click1 (a b : ℂ) : opticalClick (coherentPair a b) 1 = 1 - Real.exp (-Complex.normSq b) := by
  have h := prod_hasSum (pois_hasSum (Complex.normSq_nonneg a)) (pois_pos_hasSum (Complex.normSq_nonneg b))
    (pois_nonneg (Complex.normSq_nonneg a))
    (fun n => by by_cases h : 0 < n <;> simp [h, pois_nonneg (Complex.normSq_nonneg b) n])
  simp only [one_mul] at h
  unfold opticalClick
  rw [← h.tsum_eq]
  congr 1
  funext nm
  have : ¬ ((1 : Fin 2) = 0) := by decide
  simp only [this, if_false]
  rw [cp_apply, cpc_normSq]
  split_ifs <;> simp

lemma cp_photon0 (a b : ℂ) : photonMean (coherentPair a b) 0 = Complex.normSq a := by
  rw [← (cp_mean0_hasSum a b).tsum_eq]
  unfold photonMean QAlgorithms.Papers.Independent.Dependency50.P34.portOccupation
    QAlgorithms.Papers.Independent.Dependency50.P34.jointWeight
  simp

lemma cp_photon1 (a b : ℂ) : photonMean (coherentPair a b) 1 = Complex.normSq b := by
  rw [← (cp_mean1_hasSum a b).tsum_eq]
  unfold photonMean QAlgorithms.Papers.Independent.Dependency50.P34.portOccupation
    QAlgorithms.Papers.Independent.Dependency50.P34.jointWeight
  have : ¬ ((1 : Fin 2) = 0) := by decide
  simp [this]

theorem solution (mu t tB : ℝ) (hmu : 0 ≤ mu)
    (ht : t ∈ Set.Icc 0 1) (htB : tB ∈ Set.Icc 0 1) :
    let x := mu * t * (1 - tB)
    let a : ℂ := Real.sqrt x
    (∀ u v : Bool,
      let b := if u then a else 0
      let c := if v then a else 0
      let out := monitoringOutput b c
      ‖out‖ = 1 ∧
      (∀ nm, out nm = coherentPairCoefficients
        (Complex.I * (b + c) / 2) ((-b + c) / 2) nm) ∧
      (∀ port : Fin 2, Summable (fun nm : ℕ × ℕ =>
        ((if port = 0 then nm.1 else nm.2 : ℕ) : ℝ) * Complex.normSq (out nm))) ∧
      photonMean out 0 = Complex.normSq (Complex.I * (b + c) / 2) ∧
      photonMean out 1 = Complex.normSq ((-b + c) / 2) ∧
      opticalClick out 0 = 1 - Real.exp (-Complex.normSq (Complex.I * (b + c) / 2)) ∧
      opticalClick out 1 = 1 - Real.exp (-Complex.normSq ((-b + c) / 2))) ∧
    monitoringOutput a a = coherentPair (Complex.I * a) 0 ∧
    photonMean (monitoringOutput a a) 0 = x ∧
    photonMean (monitoringOutput a a) 1 = 0 ∧
    opticalClick (monitoringOutput a a) 1 = 0 ∧
    (∀ out ∈ ({monitoringOutput a 0, monitoringOutput 0 a} : Set TwoModeFock),
      photonMean out 0 = x / 4 ∧ photonMean out 1 = x / 4 ∧
      opticalClick out 0 = opticalClick out 1) := by
  intro x a
  have hx : 0 ≤ x := by
    have h1 := ht.1; have h2 := htB.2
    have : 0 ≤ 1 - tB := by linarith
    positivity
  have hna : Complex.normSq a = x := by
    simp only [a, Complex.normSq_ofReal]
    exact Real.mul_self_sqrt hx
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v b c out
    have hout : out = coherentPair (Complex.I * (b + c) / 2) ((-b + c) / 2) := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hout]; exact cp_norm _ _
    · intro nm; rw [hout]; exact cp_apply _ _ _
    · intro port
      rw [hout]
      by_cases hp : port = 0
      · simp only [hp, if_true]; exact (cp_mean0_hasSum _ _).summable
      · simp only [hp, if_false]; exact (cp_mean1_hasSum _ _).summable
    · rw [hout]; exact cp_photon0 _ _
    · rw [hout]; exact cp_photon1 _ _
    · rw [hout]; exact cp_click0 _ _
    · rw [hout]; exact cp_click1 _ _
  · unfold monitoringOutput
    congr 1
    · ring
    · ring
  · have e : monitoringOutput a a = coherentPair (Complex.I * a) 0 := by
      unfold monitoringOutput
      congr 1 <;> ring
    rw [e, cp_photon0]
    simp [hna]
  · have e : monitoringOutput a a = coherentPair (Complex.I * a) 0 := by
      unfold monitoringOutput
      congr 1 <;> ring
    rw [e, cp_photon1]; simp
  · have e : monitoringOutput a a = coherentPair (Complex.I * a) 0 := by
      unfold monitoringOutput
      congr 1 <;> ring
    rw [e, cp_click1]; simp
  · intro out hout
    have h1 : ∀ p q : ℂ, Complex.normSq p = x / 4 → Complex.normSq q = x / 4 →
        photonMean (coherentPair p q) 0 = x / 4 ∧ photonMean (coherentPair p q) 1 = x / 4 ∧
        opticalClick (coherentPair p q) 0 = opticalClick (coherentPair p q) 1 := by
      intro p q hp' hq'
      rw [cp_photon0, cp_photon1, cp_click0, cp_click1, hp', hq']
      exact ⟨rfl, rfl, rfl⟩
    have hI : Complex.normSq (Complex.I * a / 2) = x / 4 := by
      rw [map_div₀, map_mul, hna]; simp; ring
    have hm : Complex.normSq (-a / 2) = x / 4 := by
      rw [map_div₀, Complex.normSq_neg, hna]; simp; ring
    have hp : Complex.normSq (a / 2) = x / 4 := by
      rw [map_div₀, hna]; simp; ring
    rcases hout with h | h
    · rw [h]; unfold monitoringOutput
      have := h1 (Complex.I * (a + 0) / 2) ((-a + 0) / 2) (by simpa using hI) (by simpa using hm)
      exact this
    · rw [Set.mem_singleton_iff] at h
      rw [h]; unfold monitoringOutput
      have := h1 (Complex.I * (0 + a) / 2) ((-0 + a) / 2) (by simpa using hI) (by simpa using hp)
      exact this
