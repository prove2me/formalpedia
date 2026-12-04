-- Prove2me | solution 1 for OnlineListLabeling.theorem14_denseBound
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T22:31:53.014096+00:00
-- url     : https://prove2.me/submissions/76683296-46ed-436b-8428-506f1550b9ff
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_15.hex_de.Thm_OnlineListLabeling_observation8_symmetric
import Theorems.hex_51.hex_a8.Thm_OnlineListLabeling_lemma11_randomDelete
import Theorems.hex_f6.hex_bc.Thm_OnlineListLabeling_lemma13_rankShifting

open OnlineListLabeling

private def restrictCeiling {m big small : ℕ} (A : HistoryIndependent m big)
    (h : small ≤ big) : HistoryIndependent m small where
  marginal n hn := A.marginal n (hn.trans h)
  insertion n hn r := A.insertion n (hn.trans h) r
  deletion n hn r := A.deletion n (hn.trans h) r

private theorem expectationPush {α β : Type} [Fintype α] (p : PMF α) (g : α → β)
    (f : β → ℝ) (t : Finset β) (ht : ∀ a, g a ∈ t) :
    (∑ b ∈ t, ((p.map g) b).toReal * f b) = expectation p (f ∘ g) := by
  classical
  unfold expectation
  simp only [PMF.map_apply, tsum_fintype]
  have hfinite (b : β) (a : α) : (if b = g a then p a else 0) ≠ ⊤ := by
    split <;> simp [PMF.apply_ne_top]
  simp_rw [ENNReal.toReal_sum (fun a _ => hfinite _ a), Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp [apply_ite, Finset.sum_ite_eq', ht a]

private theorem uniformExpectation {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ) :
    expectation (PMF.uniformOfFintype α) f = mean f := by
  simp only [expectation, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ← Finset.mul_sum, mean, div_eq_mul_inv]
  exact mul_comm _ _

private theorem deletionCostOfZeno {m n ceiling : ℕ} {ε : ℝ}
    (A : HistoryIndependent m ceiling) (hsym : A.symmetric)
    (hlaw : Realizes A (fun k r => zenoLaw m k ε r))
    (hn : n + 1 ≤ ceiling) (r : Fin (n + 1)) :
    A.deleteCost hn r = zenoEditCost m n ε r := by
  classical
  let f : LayoutPair n → ℝ := fun a => editCost r a.1 a.2
  change expectation (A.deletion n hn r).joint (f ∘ toRawPair) = _
  rw [← hsym n hn r]
  let g := zenoPair m n ε r
  let p := (A.insertion n hn r).joint
  let q := PMF.uniformOfFintype (PriorityTable m (n + 1))
  let t := Finset.univ.image (toRawPair (m := m) (n := n)) ∪ Finset.univ.image g
  calc
    expectation p (f ∘ toRawPair) = ∑ b ∈ t, ((p.map toRawPair) b).toReal * f b :=
      (expectationPush p toRawPair f t (by intro a; simp [t])).symm
    _ = ∑ b ∈ t, ((q.map g) b).toReal * f b := by
      have h : p.map toRawPair = q.map g := hlaw n hn r
      rw [h]
    _ = expectation q (f ∘ g) :=
      expectationPush q g f t (by intro a; simp [t])
    _ = zenoEditCost m n ε r := uniformExpectation _

private theorem ceilingCapacity (m d : ℕ) (ε : ℝ) (hε : 0 < ε)
    (hd : d ≤ denseCeiling m ε) : (1 + ε) * (d : ℝ) ≤ m := by
  have hfloor : (denseCeiling m ε : ℝ) ≤ (m : ℝ) / (1 + ε) :=
    Nat.floor_le (by positivity)
  have h := (le_div_iff₀ (show 0 < 1 + ε by linarith)).1 ((Nat.cast_le.mpr hd).trans hfloor)
  simpa only [mul_comm] using h

private theorem shiftedCapacity (m d : ℕ) (ε : ℝ) (hε : 0 < ε)
    (hd : (1 + ε) * (d : ℝ) ≤ m) :
    (1 + ε / (2 + ε)) * ((m + d : ℕ) : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by
  have hden : 0 < 2 + ε := by linarith
  apply (mul_le_mul_iff_right₀ hden).mp
  push_cast
  have hidentity : (1 + ε / (2 + ε)) * (2 + ε) = 2 * (1 + ε) := by
    field_simp
    ring
  calc
    (2 + ε) * ((1 + ε / (2 + ε)) * ((m : ℝ) + d)) =
        (2 * (1 + ε)) * (m + d) := by
      rw [← hidentity]
      ring
    _ ≤ (2 + ε) * (2 * (m : ℝ)) := by nlinarith only [hd]

private theorem logOneLe {n : ℕ} (hn : 2 ≤ n) : 1 ≤ logCost n := by
  have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2)
    (show (2 : ℝ) ≤ n by exact_mod_cast hn)
  rwa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at h

private theorem logThreeHalvesDouble {m N : ℕ} (hm : 2 ≤ m) (hN : 2 ≤ N)
    (hdouble : N ≤ 2 * m) : logThreeHalves N ≤ 4 * logThreeHalves m := by
  have hb : (1 : ℝ) < 2 := by norm_num
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlog := Real.logb_le_logb_of_le hb hNpos
    (show (N : ℝ) ≤ 2 * m by exact_mod_cast hdouble)
  rw [Real.logb_mul (by norm_num : (2 : ℝ) ≠ 0) hmpos.ne', Real.logb_self_eq_one hb] at hlog
  have hlogBound : logCost N ≤ 2 * logCost m := by
    change logCost N ≤ 1 + logCost m at hlog
    linarith [logOneLe hm]
  have hmnonneg : 0 ≤ logCost m := by linarith [logOneLe hm]
  have hnnonneg : 0 ≤ logCost N := by linarith [logOneLe hN]
  have hsqrt : Real.sqrt (logCost N) ≤ 2 * Real.sqrt (logCost m) := by
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hmnonneg]
    linarith
  calc
    logThreeHalves N ≤ (2 * logCost m) * (2 * Real.sqrt (logCost m)) :=
      mul_le_mul hlogBound hsqrt (Real.sqrt_nonneg _) (by positivity)
    _ = 4 * logThreeHalves m := by unfold logThreeHalves; ring

theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 2 ≤ n₀ ∧
      ∀ (m : ℕ) (ε : ℝ), 0 < ε → ε < 1 →
        ∃ A : HistoryIndependent m (denseCeiling m ε), A.symmetric ∧
          Realizes A (fun n r => shiftedZenoLaw m n ε r) ∧
          ∀ (n : ℕ) (h : n + 1 ≤ denseCeiling m ε) (r : Fin (n + 1)), n₀ ≤ n + 1 →
            A.insertCost h r ≤ C / ε * logThreeHalves m ∧
            A.deleteCost h r ≤ C / ε * logThreeHalves m := by
  obtain ⟨D, hD, n₀, hn₀, hdeletion⟩ := lemma11_randomDelete
  obtain ⟨S, hS, hshift⟩ := lemma13_rankShifting
  refine ⟨24 * S * D, by positivity, n₀, hn₀, ?_⟩
  intro m ε hε hε₁
  let d := denseCeiling m ε
  let η := ε / (2 + ε)
  have hη : 0 < η := by dsimp [η]; positivity
  have hη₁ : η < 1 := (div_lt_iff₀ (by linarith : 0 < 2 + ε)).2 (by linarith)
  have hcap : (1 + ε) * (d : ℝ) ≤ m := ceilingCapacity m d ε hε le_rfl
  have hbig : m + d ≤ denseCeiling (2 * m) η :=
    Nat.le_floor ((le_div_iff₀ (by positivity : 0 < 1 + η)).2
      (by simpa only [mul_comm] using shiftedCapacity m d ε hε hcap))
  have hdm : d ≤ m := by
    have hdnonneg : 0 ≤ (d : ℝ) := by positivity
    exact_mod_cast (show (d : ℝ) ≤ m by nlinarith [mul_nonneg hε.le hdnonneg])
  obtain ⟨A₀, hsym₀, hlaw₀⟩ := observation8_symmetric (2 * m) η hη hη₁
  let A := restrictCeiling A₀ hbig
  have hsymA : A.symmetric := fun n hn r => hsym₀ n (hn.trans hbig) r
  have hlawA : Realizes A (fun n r => zenoLaw (2 * m) n η r) :=
    fun n hn r => hlaw₀ n (hn.trans hbig) r
  obtain ⟨B, hsymB, hlawB, hcostB⟩ := hshift m d A hsymA
  refine ⟨B, hsymB, ?_, ?_⟩
  · intro n hn r
    rw [hlawB n hn r]
    unfold shiftedLawOf shiftedZenoLaw
    congr 1
    funext q
    let j := liftedRank q r
    have hnj : m + n + 1 ≤ m + d := by omega
    change (A.deletion (m + n) hnj j).joint.map (cropShift q ∘ toRawPair) =
      (zenoLaw (2 * m) (m + n) η j).map (cropShift q)
    rw [← PMF.map_comp, ← hsymA (m + n) hnj j, hlawA (m + n) hnj j]
  · intro n hn r hnlarge
    have hnm : n + 1 ≤ m := hn.trans hdm
    have hm2 : 2 ≤ m := hn₀.trans (hnlarge.trans hnm)
    have hM2 : 2 ≤ m + n + 1 := by omega
    have hM : m + n + 1 ≤ 2 * m := by omega
    have hηcap : (1 + η) * ((m + n + 1 : ℕ) : ℝ) ≤ ((2 * m : ℕ) : ℝ) :=
      shiftedCapacity m (n + 1) ε hε (ceilingCapacity m (n + 1) ε hε hn)
    have hcost := hcostB n hn r
    have hnj : m + n + 1 ≤ m + d := by omega
    have hsumLaw (j : Fin (m + n + 1)) :
        A.deleteCost hnj j = zenoEditCost (2 * m) (m + n) η j :=
      deletionCostOfZeno A hsymA hlawA hnj j
    simp only [hsumLaw] at hcost
    let F := D / η * logThreeHalves (m + n + 1)
    have hF : 0 ≤ F := by
      have : 0 ≤ logCost (m + n + 1) := by linarith [logOneLe hM2]
      unfold F logThreeHalves
      positivity
    have hav : mean (zenoEditCost (2 * m) (m + n) η) ≤ F :=
      hdeletion (2 * m) (m + n) η (by omega) hη hη₁ hηcap
    simp only [mean, Fintype.card_fin] at hav
    have hsum : (∑ j : Fin (m + n + 1), zenoEditCost (2 * m) (m + n) η j) ≤
        F * ((m + n + 1 : ℕ) : ℝ) := (div_le_iff₀ (by positivity)).1 hav
    have hreal : ((m + n + 1 : ℕ) : ℝ) ≤ 2 * ((m : ℝ) + 1) := by
      have h : m + n + 1 ≤ 2 * (m + 1) := by omega
      exact_mod_cast h
    have hlogm : 0 ≤ logCost m := by linarith [logOneLe hm2]
    have hηbound : D / η ≤ 3 * D / ε := by
      change D / (ε / (2 + ε)) ≤ _
      rw [div_div_eq_mul_div]
      apply div_le_div_of_nonneg_right _ hε.le
      nlinarith [mul_nonneg hD.le (show 0 ≤ 1 - ε by linarith)]
    have hFbound : F ≤ (3 * D / ε) * (4 * logThreeHalves m) :=
      mul_le_mul hηbound (logThreeHalvesDouble hm2 hM2 hM)
        (by
          have : 0 ≤ logCost (m + n + 1) := by linarith [logOneLe hM2]
          unfold logThreeHalves
          positivity) (by positivity)
    have hdel : B.deleteCost hn r ≤ (24 * S * D) / ε * logThreeHalves m := by
      calc
        _ ≤ S * (∑ j : Fin (m + n + 1), zenoEditCost (2 * m) (m + n) η j) / (m + 1) :=
          hcost
        _ ≤ S * (F * ((m + n + 1 : ℕ) : ℝ)) / (m + 1) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hS.le) (by positivity)
        _ ≤ 2 * S * F := by
          apply (div_le_iff₀ (show 0 < (m : ℝ) + 1 by positivity)).2
          calc
            S * (F * ((m + n + 1 : ℕ) : ℝ)) ≤ S * (F * (2 * ((m : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hreal hF) hS.le
            _ = _ := by ring
        _ ≤ (2 * S) * ((3 * D / ε) * (4 * logThreeHalves m)) :=
          mul_le_mul_of_nonneg_left hFbound (by positivity)
        _ = _ := by ring
    refine ⟨?_, hdel⟩
    unfold HistoryIndependent.insertCost
    rw [hsymB n hn r]
    exact hdel
