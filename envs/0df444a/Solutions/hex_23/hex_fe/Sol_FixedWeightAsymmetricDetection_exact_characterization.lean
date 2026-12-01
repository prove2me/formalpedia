-- Prove2me | solution 1 for FixedWeightAsymmetricDetection.exact_characterization
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T22:43:28.874059+00:00
-- url     : https://prove2.me/submissions/b59b34db-0338-4a59-bf08-477715d0677a

import Definitions.hex_a4.hex_db.Def_T69P02FixedWeight
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card


-- LowerBoundProof.lean

namespace FixedWeightAsymmetricDetection

/-- The coordinates queried along the all-zero continuation from a history. -/
def zeroQueries {N : ℕ} (alg : Algorithm N) : ℕ → List (Fin N × Bool) → List (Fin N)
  | 0, _ => []
  | fuel + 1, history =>
      match alg.next history with
      | none => []
      | some i => i :: zeroQueries alg fuel (history ++ [(i, false)])

/-- A marked set avoiding every query on the all-zero continuation leaves the
policy's output unchanged. The history is arbitrary; `zeroQueries` concerns
only the future continuation. -/
theorem run_eq_of_avoids_zeroQueries
    {N : ℕ} (alg : Algorithm N) (marked : Finset (Fin N)) :
    ∀ fuel history,
      (∀ i ∈ zeroQueries alg fuel history, i ∉ marked) →
      run alg (fixedWeightOracle marked) fuel history =
        run alg emptyOracle fuel history := by
  intro fuel
  induction fuel with
  | zero => intro history havoid; rfl
  | succ fuel ih =>
      intro history havoid
      cases hnext : alg.next history with
      | none => simp [run, hnext]
      | some i =>
          have hi : i ∉ marked := havoid i (by simp [zeroQueries, hnext])
          have hanswer : fixedWeightOracle marked i = false := by
            simp [fixedWeightOracle, hi]
          simp only [run, hnext, hanswer, emptyOracle]
          exact ih (history ++ [(i, false)])
            (fun j hj => havoid j (by simp [zeroQueries, hnext, hj]))


theorem zeroQueries_length_le {N : ℕ} (alg : Algorithm N) :
    ∀ fuel history, (zeroQueries alg fuel history).length ≤ fuel := by
  intro fuel
  induction fuel with
  | zero => intro history; simp [zeroQueries]
  | succ fuel ih =>
      intro history
      cases hnext : alg.next history with
      | none => simp [zeroQueries, hnext]
      | some i =>
          simpa [zeroQueries, hnext] using
            Nat.succ_le_succ (ih (history ++ [(i, false)]))
/-- The r-subsets disjoint from a fixed query set are counted by choosing r
coordinates from its complement. -/
theorem card_rSubsets_disjoint
    {N r : ℕ} (Q : Finset (Fin N)) :
    ((Finset.powersetCard r (Finset.univ : Finset (Fin N))).filter
      (fun S => Disjoint S Q)).card = Nat.choose (N - Q.card) r := by
  have hset :
      (Finset.powersetCard r (Finset.univ : Finset (Fin N))).filter
        (fun S => Disjoint S Q) =
          Finset.powersetCard r ((Finset.univ : Finset (Fin N)) \ Q) := by
    ext S
    simp [Finset.disjoint_left, Finset.subset_iff, and_comm]
  rw [hset, Finset.card_powersetCard]
  simp [Finset.card_sdiff_of_subset (Finset.subset_univ Q), Fintype.card_fin]

theorem card_rSubsets_disjoint_lower
    {N r q : ℕ} (Q : Finset (Fin N)) (hQ : Q.card ≤ q) :
    Nat.choose (N - q) r ≤
      (((Finset.powersetCard r (Finset.univ : Finset (Fin N))).filter
        (fun S => Disjoint S Q)).card) := by
  rw [card_rSubsets_disjoint]
  exact Nat.choose_le_choose r (Nat.sub_le_sub_left hQ N)

/-- A left fold by addition is the corresponding list sum. -/
private theorem list_foldl_add_eq_sum {α : Type*} (xs : List α)
    (f : α → ℝ) (init : ℝ) :
    xs.foldl (fun acc x => acc + f x) init = init + (xs.map f).sum := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih (init + f x)]
      ring

/-- Finite summation over marked sets commutes with accumulation over a list,
without assuming the list has distinct elements. -/
private theorem sum_list_sum_comm {α : Type*} {β : Type*}
    [DecidableEq β] (xs : List α) (s : Finset β) (f : α → β → ℝ) :
    s.sum (fun b => (xs.map fun a => f a b).sum) =
      (xs.map fun a => s.sum (f a)).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
      rw [ih]



/-- A deterministic policy's total false-negative contribution over all
promised inputs dominates the number of inputs missed on its zero transcript,
unless that transcript is accepted. -/
theorem deterministic_false_negative_sum_lower
    {N r q : ℕ} (alg : Algorithm N) :
    (if run alg emptyOracle q [] then (0 : ℝ) else 1) *
        (Nat.choose (N - q) r : ℝ) ≤
      (Finset.powersetCard r (Finset.univ : Finset (Fin N))).sum
        (fun marked => if run alg (fixedWeightOracle marked) q [] then
          (0 : ℝ) else 1) := by
  let U := Finset.powersetCard r (Finset.univ : Finset (Fin N))
  let Q := (zeroQueries alg q []).toFinset
  have hQ : Q.card ≤ q := by
    dsimp [Q]
    exact (List.toFinset_card_le _).trans (zeroQueries_length_le alg q [])
  have hpoint : ∀ marked ∈ U,
      (if run alg emptyOracle q [] then (0 : ℝ) else 1) *
          (if Disjoint marked Q then (1 : ℝ) else 0) ≤
        (if run alg (fixedWeightOracle marked) q [] then (0 : ℝ) else 1) := by
    intro marked hmarked
    by_cases hz : run alg emptyOracle q [] = true
    · by_cases hm : run alg (fixedWeightOracle marked) q [] = true <;>
        simp [hz, hm]
    · have hzfalse : run alg emptyOracle q [] = false := by
        cases h : run alg emptyOracle q [] <;> simp_all
      by_cases hdisj : Disjoint marked Q
      · have havoid : ∀ i ∈ zeroQueries alg q [], i ∉ marked := by
          intro i hi himarked
          have hQmem : i ∈ Q := by
            dsimp [Q]
            exact List.mem_toFinset.mpr hi
          exact (Finset.disjoint_left.mp hdisj) himarked hQmem
        have heq := run_eq_of_avoids_zeroQueries alg marked q []
          havoid
        rw [hzfalse] at heq
        simp [hdisj, hzfalse, heq]
      · by_cases hm : run alg (fixedWeightOracle marked) q [] = true <;>
          simp [hdisj, hzfalse, hm]
  have hsum :
      U.sum (fun marked =>
        (if run alg emptyOracle q [] then (0 : ℝ) else 1) *
          (if Disjoint marked Q then (1 : ℝ) else 0)) ≤
      U.sum (fun marked =>
        if run alg (fixedWeightOracle marked) q [] then (0 : ℝ) else 1) :=
    Finset.sum_le_sum hpoint
  have hcount :
      U.sum (fun marked => if Disjoint marked Q then (1 : ℝ) else 0) =
        ((U.filter (fun marked => Disjoint marked Q)).card : ℝ) := by
    exact_mod_cast (Finset.card_filter (fun marked => Disjoint marked Q) U).symm
  have hchoose : Nat.choose (N - q) r ≤ Nat.choose (N - Q.card) r :=
    Nat.choose_le_choose r (Nat.sub_le_sub_left hQ N)
  have hδ : 0 ≤ (if run alg emptyOracle q [] then (0 : ℝ) else 1) := by
    split_ifs <;> norm_num
  have hleft :
      (if run alg emptyOracle q [] then (0 : ℝ) else 1) *
          (Nat.choose (N - q) r : ℝ) ≤
        U.sum (fun marked =>
          (if run alg emptyOracle q [] then (0 : ℝ) else 1) *
            (if Disjoint marked Q then (1 : ℝ) else 0)) := by
    calc
      _ ≤ (if run alg emptyOracle q [] then (0 : ℝ) else 1) *
          (Nat.choose (N - Q.card) r : ℝ) := by
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast hchoose) hδ
      _ = (if run alg emptyOracle q [] then (0 : ℝ) else 1) *
          (↑(U.filter (fun marked => Disjoint marked Q)).card : ℝ) := by
            congr 1
            rw [card_rSubsets_disjoint]
      _ = (if run alg emptyOracle q [] then (0 : ℝ) else 1) *
          U.sum (fun marked => if Disjoint marked Q then (1 : ℝ) else 0) := by
            rw [hcount]
      _ = U.sum (fun marked =>
          (if run alg emptyOracle q [] then (0 : ℝ) else 1) *
            (if Disjoint marked Q then (1 : ℝ) else 0)) := by
            rw [Finset.mul_sum]
  exact hleft.trans hsum

/-- Averaging the deterministic missed-input bound over randomized support
commutes the finite input sum with the arbitrary real-weight list fold. -/
theorem average_false_negative_lower
    {N r q : ℕ} (alg : RandomizedAlgorithm N) :
    (1 - falsePositiveProbability alg q) *
        (Nat.choose (N - q) r : ℝ) ≤
      (Finset.powersetCard r (Finset.univ : Finset (Fin N))).sum
        (fun marked => falseNegativeProbability alg q marked) := by
  let U := Finset.powersetCard r (Finset.univ : Finset (Fin N))
  let delta := fun entry : Algorithm N × ℝ =>
    if run entry.1 emptyOracle q [] then (0 : ℝ) else 1
  let miss := fun (entry : Algorithm N × ℝ) (marked : Finset (Fin N)) =>
    if run entry.1 (fixedWeightOracle marked) q [] then (0 : ℝ) else 1
  let pos := fun entry : Algorithm N × ℝ =>
    if run entry.1 emptyOracle q [] then (1 : ℝ) else 0
  have hterm : ∀ entry ∈ alg.support,
      entry.2 * (delta entry * (Nat.choose (N - q) r : ℝ)) ≤
        entry.2 * U.sum (miss entry) := by
    intro entry hentry
    have hdet := deterministic_false_negative_sum_lower (r := r) (q := q) entry.1
    have hnonneg := alg.nonnegative entry hentry
    have hm := mul_le_mul_of_nonneg_left hdet hnonneg
    simpa [delta, miss, mul_assoc] using hm
  have hsumEntries :
      (alg.support.map fun entry =>
        entry.2 * (delta entry * (Nat.choose (N - q) r : ℝ))).sum ≤
      (alg.support.map fun entry => entry.2 * U.sum (miss entry)).sum :=
    List.sum_le_sum hterm
  have hfactor :
      (alg.support.map fun entry =>
        entry.2 * (delta entry * (Nat.choose (N - q) r : ℝ))).sum =
      (Nat.choose (N - q) r : ℝ) *
        (alg.support.map fun entry => entry.2 * delta entry).sum := by
    induction alg.support with
    | nil => simp
    | cons entry entries ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [ih]
        ring
  have hexchange :
      U.sum (fun marked => falseNegativeProbability alg q marked) =
        (alg.support.map fun entry => entry.2 * U.sum (miss entry)).sum := by
    have hcomm := sum_list_sum_comm alg.support U
      (fun entry marked =>
        entry.2 * (if run entry.1 (fixedWeightOracle marked) q [] then
          (0 : ℝ) else 1))
    have hfactorEntry (entry : Algorithm N × ℝ) :
        U.sum (fun marked =>
          entry.2 * (if run entry.1 (fixedWeightOracle marked) q [] then
            (0 : ℝ) else 1)) =
        entry.2 * U.sum (fun marked =>
          if run entry.1 (fixedWeightOracle marked) q [] then
            (0 : ℝ) else 1) := by
      rw [Finset.mul_sum]
    have hmap :
        (alg.support.map fun entry =>
          U.sum (fun marked =>
            entry.2 * (if run entry.1 (fixedWeightOracle marked) q [] then
              (0 : ℝ) else 1))).sum =
        (alg.support.map fun entry => entry.2 * U.sum (miss entry)).sum := by
      induction alg.support with
      | nil => simp
      | cons entry entries ih =>
          simp only [List.map_cons, List.sum_cons]
          rw [hfactorEntry, ih]
    calc
      U.sum (fun marked => falseNegativeProbability alg q marked) =
          U.sum (fun marked =>
            (alg.support.map fun entry =>
              entry.2 * (if run entry.1 (fixedWeightOracle marked) q [] then
                (0 : ℝ) else 1)).sum) := by
          apply Finset.sum_congr rfl
          intro marked hmarked
          unfold falseNegativeProbability
          rw [list_foldl_add_eq_sum]
          simp
      _ = (alg.support.map fun entry =>
            U.sum (fun marked =>
              entry.2 * (if run entry.1 (fixedWeightOracle marked) q [] then
                (0 : ℝ) else 1))).sum := hcomm
      _ = (alg.support.map fun entry => entry.2 * U.sum (miss entry)).sum :=
        hmap
  have hD :
      (alg.support.map fun entry => entry.2 * delta entry).sum =
        1 - falsePositiveProbability alg q := by
    have hnorm := alg.normalized
    rw [list_foldl_add_eq_sum] at hnorm
    have hpartition :
        (alg.support.map fun entry => entry.2 * delta entry).sum +
          (alg.support.map fun entry => entry.2 * pos entry).sum =
        (alg.support.map fun entry => entry.2).sum := by
      induction alg.support with
      | nil => simp
      | cons entry entries ih =>
          simp only [List.map_cons, List.sum_cons]
          have hhead : entry.2 * delta entry + entry.2 * pos entry = entry.2 := by
            simp [delta, pos]
            split_ifs <;> ring
          nlinarith [ih, hhead]
    have hpos :
        (alg.support.map fun entry => entry.2 * pos entry).sum =
          falsePositiveProbability alg q := by
      unfold falsePositiveProbability positiveProbability
      rw [list_foldl_add_eq_sum]
      simp [pos]
    have hnorm' : (alg.support.map fun entry => entry.2).sum = 1 := by
      simpa using hnorm
    rw [hnorm', hpos] at hpartition
    linarith
  calc
    (1 - falsePositiveProbability alg q) *
        (Nat.choose (N - q) r : ℝ) =
      (alg.support.map fun entry =>
        entry.2 * (delta entry * (Nat.choose (N - q) r : ℝ))).sum := by
          rw [hfactor, hD]
          ring
    _ ≤ (alg.support.map fun entry => entry.2 * U.sum (miss entry)).sum :=
      hsumEntries
    _ = U.sum (fun marked => falseNegativeProbability alg q marked) :=
      hexchange.symm

/-- Any feasible randomized algorithm obeys the necessary exact
characterization inequality. This argument includes both q ≤ N and q > N;
in the latter regime `N - q = 0` and the binomial numerator vanishes. -/
theorem necessary_inequality_of_feasible
    {N r q : ℕ} {α β : ℝ} (hrN : r ≤ N)
    (hfeasible : Feasible (N := N) (r := r) q α β) :
    (1 - α) * ((Nat.choose (N - q) r : ℝ) / (Nat.choose N r : ℝ)) ≤ β := by
  obtain ⟨alg, hvalid, hfp, hfn⟩ := hfeasible
  let U := Finset.powersetCard r (Finset.univ : Finset (Fin N))
  have havg := average_false_negative_lower (r := r) (q := q) alg
  have hupper :
      U.sum (fun marked => falseNegativeProbability alg q marked) ≤
        (Nat.choose N r : ℝ) * β := by
    calc
      U.sum (fun marked => falseNegativeProbability alg q marked) ≤
          U.sum (fun _ => β) := by
            apply Finset.sum_le_sum
            intro marked hmarked
            exact hfn marked (Finset.mem_powersetCard.mp hmarked).2
      _ = (Nat.choose N r : ℝ) * β := by
            simp [U, Finset.card_powersetCard, Fintype.card_fin, mul_comm]
  have hmiss_nonneg : 0 ≤ (Nat.choose (N - q) r : ℝ) :=
    Nat.cast_nonneg _
  have hcoeff :
      (1 - α) * (Nat.choose (N - q) r : ℝ) ≤
        (Nat.choose N r : ℝ) * β := by
    calc
      (1 - α) * (Nat.choose (N - q) r : ℝ) ≤
          (1 - falsePositiveProbability alg q) *
            (Nat.choose (N - q) r : ℝ) := by
              exact mul_le_mul_of_nonneg_right (by linarith [hfp]) hmiss_nonneg
      _ ≤ U.sum (fun marked => falseNegativeProbability alg q marked) := by
            simpa [U] using havg
      _ ≤ (Nat.choose N r : ℝ) * β := hupper
  have hden : 0 < (Nat.choose N r : ℝ) := by
    exact_mod_cast Nat.choose_pos hrN
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hden).2
  nlinarith [hcoeff]

end FixedWeightAsymmetricDetection


-- HypergeometricProof.lean

namespace FixedWeightAsymmetricDetection

/-- Counting disjoint marked and sampled sets in either order yields the
same integer number of pairs. -/
theorem disjoint_choose_cross (N r t : ℕ) (hr : r ≤ N) (ht : t ≤ N) :
    Nat.choose (N - r) t * Nat.choose N r =
      Nat.choose (N - t) r * Nat.choose N t := by
  by_cases h : r + t ≤ N
  · have h1 := Nat.choose_mul (n := N) (k := r + t) (s := r) (by omega)
    have h2 := Nat.choose_mul (n := N) (k := r + t) (s := t) (by omega)
    have hsym : Nat.choose (r + t) r = Nat.choose (r + t) t := by
      have hsym' := Nat.choose_symm (n := r + t) (k := r) (by omega)
      have hs : r + t - r = t := by omega
      simpa only [hs] using hsym'.symm
    have hrt : r + t - r = t := by omega
    have htr : r + t - t = r := by omega
    rw [hrt] at h1
    rw [htr] at h2
    rw [hsym] at h1
    calc
      Nat.choose (N - r) t * Nat.choose N r =
          Nat.choose N r * Nat.choose (N - r) t := Nat.mul_comm _ _
      _ = Nat.choose N (r + t) * Nat.choose (r + t) t := h1.symm
      _ = Nat.choose N t * Nat.choose (N - t) r := h2
      _ = Nat.choose (N - t) r * Nat.choose N t := Nat.mul_comm _ _
  · have h1 : Nat.choose (N - r) t = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h2 : Nat.choose (N - t) r = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h1, h2]

/-- The same identity normalized as sampling-without-replacement probabilities. -/
theorem disjoint_choose_ratio (N r t : ℕ) (hr : r ≤ N) (ht : t ≤ N) :
    (Nat.choose (N - r) t : ℝ) / (Nat.choose N t : ℝ) =
      (Nat.choose (N - t) r : ℝ) / (Nat.choose N r : ℝ) := by
  have ht0 : (Nat.choose N t : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.choose_pos ht))
  have hr0 : (Nat.choose N r : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.choose_pos hr))
  apply (div_eq_div_iff ht0 hr0).2
  exact_mod_cast disjoint_choose_cross N r t hr ht

end FixedWeightAsymmetricDetection


-- StrategyCountingProof.lean

namespace FixedWeightAsymmetricDetection

/-- The uniform weight of the samples disjoint from a marked set, summed over
all samples of size `t`. -/
theorem uniform_sample_disjoint_weight_sum
    {N t : ℕ} (marked : Finset (Fin N)) (a : ℝ) (ht : t ≤ N) :
    (((Finset.powersetCard t (Finset.univ : Finset (Fin N))).toList.map
      (fun sample =>
        a / ((Finset.powersetCard t (Finset.univ : Finset (Fin N))).toList.length : ℝ) *
          if Disjoint sample marked then (1 : ℝ) else 0)).sum) =
      a * ((Nat.choose (N - marked.card) t : ℝ) /
        (Nat.choose N t : ℝ)) := by
  classical
  let samples := Finset.powersetCard t (Finset.univ : Finset (Fin N))
  have hmarked : marked.card ≤ N := by
    simpa [Fintype.card_fin] using Finset.card_le_univ marked
  have hcount :
      ((samples.filter (fun sample => Disjoint sample marked)).card : ℝ) =
        (Nat.choose (N - marked.card) t : ℝ) := by
    exact_mod_cast card_rSubsets_disjoint marked
  have hsampleCount : (samples.card : ℝ) = (Nat.choose N t : ℝ) := by
    simp [samples, Finset.card_powersetCard, Fintype.card_fin]
  have hlen : (samples.toList.length : ℝ) = (samples.card : ℝ) := by
    simp
  have hsumList (f : Finset (Fin N) → ℝ) :
      (samples.toList.map f).sum = samples.sum f := by
    calc
      (samples.toList.map f).sum = samples.toList.toFinset.sum f :=
        (List.sum_toFinset f samples.nodup_toList).symm
      _ = samples.sum f := by rw [samples.toList_toFinset]
  calc
    (samples.toList.map (fun sample =>
      a / (samples.toList.length : ℝ) *
        (if Disjoint sample marked then (1 : ℝ) else 0))).sum =
      samples.sum (fun sample =>
        a / (samples.toList.length : ℝ) *
          (if Disjoint sample marked then (1 : ℝ) else 0)) := by
            exact hsumList _
    _ = (a / (samples.toList.length : ℝ)) *
        (samples.sum (fun sample =>
          if Disjoint sample marked then (1 : ℝ) else 0)) := by
            rw [Finset.mul_sum]
    _ = (a / (samples.toList.length : ℝ)) *
        ((samples.filter (fun sample => Disjoint sample marked)).card : ℝ) := by
            congr 1
            exact_mod_cast (Finset.card_filter (fun sample => Disjoint sample marked) samples).symm
    _ = a * ((Nat.choose (N - marked.card) t : ℝ) /
        (Nat.choose N t : ℝ)) := by
            rw [hlen, hsampleCount, hcount]
            ring

/-- The same sample weight may be expressed by counting marked sets after
fixing the sample size. -/
theorem uniform_sample_disjoint_weight_sum_complementary
    {N t : ℕ} (marked : Finset (Fin N)) (a : ℝ) (ht : t ≤ N) :
    (((Finset.powersetCard t (Finset.univ : Finset (Fin N))).toList.map
      (fun sample =>
        a / ((Finset.powersetCard t (Finset.univ : Finset (Fin N))).toList.length : ℝ) *
          if Disjoint sample marked then (1 : ℝ) else 0)).sum) =
      a * ((Nat.choose (N - t) marked.card : ℝ) /
        (Nat.choose N marked.card : ℝ)) := by
  have hmarked : marked.card ≤ N := by
    simpa [Fintype.card_fin] using Finset.card_le_univ marked
  rw [uniform_sample_disjoint_weight_sum marked a ht]
  rw [disjoint_choose_ratio N marked.card t hmarked ht]
end FixedWeightAsymmetricDetection


-- UpperBoundProof.lean

namespace FixedWeightAsymmetricDetection

def queryCount (N q : ℕ) : ℕ := min N q

def scanPolicy {N : ℕ} (q : ℕ) (coords : List (Fin N)) : Algorithm N where
  next history :=
    if history.length = q then none
    else coords.find? fun i => i ∉ history.map Prod.fst
  output history := history.any Prod.snd

def immediateAccept {N : ℕ} : Algorithm N where
  next := fun _ => none
  output := fun _ => true

theorem scanPolicy_valid {N : ℕ} {q : ℕ} {coords : List (Fin N)} :
    ValidAlgorithm q (scanPolicy q coords) := by
  intro history hhistory hlen
  simp only [ValidAlgorithm, scanPolicy]
  by_cases hq : history.length = q
  · simp [hq]
  · simp only [hq, ↓reduceIte]
    split
    · trivial
    · rename_i i hi
      have hp : i ∉ history.map Prod.fst := by
        simpa using List.find?_some hi
      simpa using hp

def scanSubsets (N q : ℕ) [Fintype (Fin N)] : Finset (Finset (Fin N)) :=
  Finset.univ.powersetCard (queryCount N q)

theorem scanSubsets_card (N q : ℕ) [Fintype (Fin N)]
    (hcard : Fintype.card (Fin N) = N) :
    (scanSubsets N q).card = Nat.choose N (queryCount N q) := by
  simp only [scanSubsets, Finset.card_powersetCard, Finset.card_univ]
  rw [hcard]

theorem scanSamples_length (N q : ℕ) [Fintype (Fin N)]
    (hcard : Fintype.card (Fin N) = N) :
    ((scanSubsets N q).toList).length = Nat.choose N (queryCount N q) := by
  rw [Finset.length_toList, scanSubsets_card N q hcard]

private theorem foldl_map_weight {α β : Type} (xs : List α) (f : α → β)
    (w : ℝ) (a : ℝ) :
    (xs.map fun x => (f x, w)).foldl
      (fun total entry => total + entry.2) a =
        a + (xs.length : ℝ) * w := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.foldl_cons, List.length_cons, Prod.snd,
        Nat.cast_succ]
      rw [ih]
      simp [add_mul, Nat.cast_add, add_assoc, add_comm, add_left_comm]

noncomputable def upperBoundStrategy {N : ℕ} [Fintype (Fin N)]
    (q : ℕ) (α : ℝ) (hα : 0 ≤ α) (hα1 : α < 1)
    (hcard : Fintype.card (Fin N) = N) :
    RandomizedAlgorithm N where
  support :=
    let samples : List (Finset (Fin N)) := (scanSubsets N q).toList
    [(immediateAccept, α)] ++
      samples.map (fun (s : Finset (Fin N)) =>
        (scanPolicy q s.toList, (1 - α) / (samples.length : ℝ)))
  nonnegative := by
    let samples : List (Finset (Fin N)) := (scanSubsets N q).toList
    intro entry hentry
    change entry ∈ [(immediateAccept, α)] ++
      samples.map (fun (s : Finset (Fin N)) =>
        (scanPolicy q s.toList, (1 - α) / (samples.length : ℝ))) at hentry
    simp only [List.mem_append, List.mem_cons, List.mem_nil_iff,
      List.mem_map] at hentry
    rcases hentry with h | h
    · rcases h with h | h
      · rw [h]
        exact hα
      · simp at h
    · rcases h with ⟨s, hs, he⟩
      rw [← he]
      apply div_nonneg
      · exact sub_nonneg.mpr (le_of_lt hα1)
      · exact_mod_cast (Nat.zero_le _)
  normalized := by
    let samples : List (Finset (Fin N)) := (scanSubsets N q).toList
    have hlen : samples.length = Nat.choose N (queryCount N q) := by
      dsimp [samples]
      exact scanSamples_length N q hcard
    have hpositive : 0 < samples.length := by
      rw [hlen]
      exact Nat.choose_pos (by simp [queryCount])
    change ([(immediateAccept, α)] ++
      samples.map (fun (s : Finset (Fin N)) =>
        (scanPolicy q s.toList, (1 - α) / (samples.length : ℝ)))).foldl
          (fun (total : ℝ) (entry : Algorithm N × ℝ) => total + entry.2) 0 = 1
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [foldl_map_weight]
    have hdn : (samples.length : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hpositive)
    rw [mul_comm, div_mul_cancel₀ (1 - α) hdn]
    simp

private theorem allFalse_any {N : ℕ} (history : List (Fin N × Bool))
    (h : ∀ observation ∈ history, observation.2 = false) :
    history.any Prod.snd = false := by
  induction history with
  | nil => simp
  | cons observation history ih =>
      have hhead := h observation (by simp)
      have htail : ∀ p ∈ history, p.2 = false := by
        intro p hp
        exact h p (by simp [hp])
      simp [hhead, ih htail]

private theorem scan_empty_run {N : ℕ} (q : ℕ) (coords : List (Fin N)) :
    ∀ (fuel : ℕ) (history : List (Fin N × Bool)),
      (∀ observation ∈ history, observation.2 = false) →
      run (scanPolicy q coords) emptyOracle fuel history = false := by
  intro fuel
  induction fuel with
  | zero =>
      intro history hhistory
      simp [run, scanPolicy, allFalse_any history hhistory]
  | succ fuel ih =>
      intro history hhistory
      by_cases hq : history.length = q
      · simp [run, scanPolicy, hq, allFalse_any history hhistory]
      · simp only [run, scanPolicy, hq, ↓reduceIte]
        cases hnext : coords.find? (fun i => i ∉ history.map Prod.fst) with
        | none => simp [hnext, allFalse_any history hhistory]
        | some i =>
            simp only [hnext]
            apply ih
            intro observation hmem
            rcases List.mem_append.mp hmem with hmem | hmem
            · exact hhistory observation hmem
            · simp only [List.mem_singleton] at hmem
              subst observation
              simp [emptyOracle]

private theorem foldl_false_samples {N : ℕ} (q : ℕ)
    (samples : List (Finset (Fin N))) (w : ℝ) (a : ℝ)
    (hrun : ∀ sample ∈ samples,
      run (scanPolicy q sample.toList) emptyOracle q [] = false) :
    (samples.map (fun sample => (scanPolicy q sample.toList, w))).foldl
      (fun total entry => total + entry.2 *
        (if run entry.1 emptyOracle q [] then 1 else 0)) a = a := by
  induction samples generalizing a with
  | nil => simp
  | cons sample samples ih =>
      have hs : run (scanPolicy q sample.toList) emptyOracle q [] = false :=
        hrun sample (by simp)
      have htail : ∀ s ∈ samples,
          run (scanPolicy q s.toList) emptyOracle q [] = false := by
        intro s hs
        exact hrun s (by simp [hs])
      simp only [List.map_cons, List.foldl_cons]
      simp only [hs, Bool.false_eq_true, if_false, mul_zero, add_zero]
      exact ih a htail

theorem upperBound_falsePositive {N : ℕ} [Fintype (Fin N)]
    (q : ℕ) (α : ℝ) (hα : 0 ≤ α) (hα1 : α < 1)
    (hcard : Fintype.card (Fin N) = N) :
    falsePositiveProbability (upperBoundStrategy q α hα hα1 hcard) q = α := by
  let samples : List (Finset (Fin N)) := (scanSubsets N q).toList
  have hrun : ∀ (sample : Finset (Fin N)), sample ∈ samples →
      run (scanPolicy q sample.toList) emptyOracle q [] = false := by
    intro sample hs
    exact scan_empty_run q sample.toList q [] (by simp)
  change ([(immediateAccept, α)] ++
    samples.map (fun (sample : Finset (Fin N)) =>
      (scanPolicy q sample.toList, (1 - α) / (samples.length : ℝ)))).foldl
        (fun (total : ℝ) (entry : Algorithm N × ℝ) =>
          total + entry.2 * (if run entry.1 emptyOracle q [] then 1 else 0)) 0 = α
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
  have himm : run (immediateAccept (N := N)) emptyOracle q [] = true := by
    cases q <;> simp [run, immediateAccept]
  rw [himm]
  simp only [if_true, mul_one, zero_add]
  exact foldl_false_samples q samples ((1 - α) / (samples.length : ℝ)) α hrun

def remainingCoords {N : ℕ} (coords : List (Fin N))
    (history : List (Fin N × Bool)) : List (Fin N) :=
  coords.filter (fun i => i ∉ history.map Prod.fst)

theorem find_eq_remaining_head {N : ℕ} (coords : List (Fin N))
    (history : List (Fin N × Bool)) :
    coords.find? (fun i => i ∉ history.map Prod.fst) =
      (remainingCoords coords history).head? := by
  simp [remainingCoords, List.head?_filter]

theorem remaining_after_append {N : ℕ} (coords : List (Fin N))
    (history : List (Fin N × Bool)) (i : Fin N) (answer : Bool) :
    remainingCoords coords (history ++ [(i, answer)]) =
      (remainingCoords coords history).filter (fun j => j != i) := by
  unfold remainingCoords
  rw [List.filter_filter]
  congr 1
  funext j
  by_cases hji : j = i <;> simp [hji, List.mem_map, List.mem_append, and_comm]

theorem remaining_after_append_length {N : ℕ} (coords : List (Fin N))
    (history : List (Fin N × Bool)) (i : Fin N) (answer : Bool)
    (hnodup : coords.Nodup)
    (hi : i ∈ remainingCoords coords history) :
    (remainingCoords coords (history ++ [(i, answer)])).length + 1 =
      (remainingCoords coords history).length := by
  rw [remaining_after_append]
  let rem := remainingCoords coords history
  have hrem : rem.Nodup := by
    dsimp [rem, remainingCoords]
    exact hnodup.filter _
  rw [← hrem.erase_eq_filter i]
  rw [List.length_erase_of_mem hi]
  exact Nat.sub_add_cancel (Nat.succ_le_of_lt (List.length_pos_of_mem hi))

private theorem scan_true_history {N : ℕ} (q : ℕ) (coords : List (Fin N))
    (oracle : Fin N → Bool) :
    ∀ fuel history, history.any Prod.snd = true →
      run (scanPolicy q coords) oracle fuel history = true := by
  intro fuel
  induction fuel with
  | zero =>
      intro history hhistory
      simp [run, scanPolicy, hhistory]
  | succ fuel ih =>
      intro history hhistory
      by_cases hq : history.length = q
      · simp [run, scanPolicy, hq, hhistory]
      · simp only [run, scanPolicy, hq, ↓reduceIte]
        cases hnext : coords.find? (fun i => i ∉ history.map Prod.fst) with
        | none => simp [hnext, hhistory]
        | some i =>
            apply ih
            simp [List.any_append, hhistory]

private theorem scan_run_remaining {N : ℕ} (q : ℕ) (coords : List (Fin N))
    (oracle : Fin N → Bool) :
    ∀ fuel (history : List (Fin N × Bool)),
      coords.Nodup →
      history.length + (remainingCoords coords history).length ≤ q →
      (remainingCoords coords history).length ≤ fuel →
      run (scanPolicy q coords) oracle fuel history =
        (history.any Prod.snd || (remainingCoords coords history).any oracle) := by
  intro fuel
  induction fuel with
  | zero =>
      intro history hcoords hbudget hremaining
      have hnil : remainingCoords coords history = [] :=
        List.eq_nil_iff_length_eq_zero.mpr (Nat.eq_zero_of_le_zero hremaining)
      simp [run, scanPolicy, hnil]
  | succ fuel ih =>
      intro history hcoords hbudget hremaining
      by_cases hnil : remainingCoords coords history = []
      · have hfind : coords.find? (fun i => i ∉ history.map Prod.fst) = none := by
          rw [find_eq_remaining_head, hnil]
          rfl
        have hfind' : coords.find? (fun i =>
            !decide ((i, false) ∈ history) &&
              !decide ((i, true) ∈ history)) = none := by
          simpa [List.mem_map] using hfind
        by_cases hq : history.length = q
        · simp [run, scanPolicy, hq, hnil]
        · rw [run]
          simp only [scanPolicy, hq, ↓reduceIte]
          rw [hfind]
          simp [hnil]
      · let rem := remainingCoords coords history
        cases hrem : rem with
        | nil => exact (hnil hrem).elim
        | cons i tail =>
            have hremEq : remainingCoords coords history = i :: tail := hrem
            have hi : i ∈ remainingCoords coords history := by
              rw [hremEq]
              simp
            have hfind : coords.find? (fun j => j ∉ history.map Prod.fst) = some i := by
              rw [find_eq_remaining_head, hremEq]
              rfl
            have hfind' : coords.find? (fun j =>
                !decide ((j, false) ∈ history) &&
                  !decide ((j, true) ∈ history)) = some i := by
              simpa [List.mem_map] using hfind
            have hbudgetPlus : history.length + 1 ≤ q := by
              calc
                history.length + 1 ≤ history.length +
                    (remainingCoords coords history).length :=
                      Nat.add_le_add_left (Nat.succ_le_of_lt
                        (List.length_pos_of_mem hi)) _
                _ ≤ q := hbudget
            have hq : history.length ≠ q :=
              Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hbudgetPlus)
            have hremNodup : (i :: tail).Nodup := by
              rw [← hremEq]
              exact hcoords.filter _
            have hnotTail : i ∉ tail := (List.nodup_cons.mp hremNodup).1
            have hnewRemaining :
                remainingCoords coords (history ++ [(i, oracle i)]) = tail := by
              rw [remaining_after_append, hremEq]
              have htailFilter : tail.filter (fun j => j != i) = tail := by
                apply List.filter_eq_self.mpr
                intro a ha
                have hne : a ≠ i := by
                  intro hai
                  apply hnotTail
                  simpa [hai] using ha
                simp [hne]
              simp [htailFilter]
            have hdrop := remaining_after_append_length coords history i
              (oracle i) hcoords hi
            have hnewFuel :
                (remainingCoords coords (history ++ [(i, oracle i)])).length ≤ fuel := by
              have hs : Nat.succ
                  (remainingCoords coords (history ++ [(i, oracle i)])).length ≤
                  Nat.succ fuel := by
                calc
                  Nat.succ
                      (remainingCoords coords (history ++ [(i, oracle i)])).length =
                      (remainingCoords coords history).length := by
                        simpa using hdrop
                  _ ≤ Nat.succ fuel := hremaining
              exact Nat.succ_le_succ_iff.mp hs
            have hnewBudget :
                (history ++ [(i, oracle i)]).length +
                  (remainingCoords coords (history ++ [(i, oracle i)])).length ≤ q := by
              rw [List.length_append, hnewRemaining]
              simp only [List.length_singleton]
              calc
                history.length + 1 + tail.length =
                    history.length + (tail.length + 1) := by omega
                _ = history.length + (remainingCoords coords history).length := by
                      rw [hremEq]
                      simp [Nat.add_comm]
                _ ≤ q := hbudget
            rw [run]
            simp only [scanPolicy, hq, ↓reduceIte]
            rw [hfind]
            change run (scanPolicy q coords) oracle fuel
              (history ++ [(i, oracle i)]) = _
            rw [ih (history ++ [(i, oracle i)]) hcoords hnewBudget hnewFuel]
            rw [hnewRemaining, hremEq]
            simp [List.any_append, Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]

/-- A sample scan accepts exactly when the sample contains a marked coordinate. -/
theorem scan_run_sample_hit {N : ℕ} (q : ℕ) (coords : List (Fin N))
    (marked : Finset (Fin N)) (hnodup : coords.Nodup)
    (hlen : coords.length ≤ q) :
    (run (scanPolicy q coords) (fixedWeightOracle marked) q [] = true) ↔
      ∃ i ∈ coords, i ∈ marked := by
  have hrem : remainingCoords coords [] = coords := by
    simp [remainingCoords]
  have hrun := scan_run_remaining q coords (fixedWeightOracle marked)
    q [] hnodup (by simpa [hrem] using hlen) (by simpa [hrem] using hlen)
  rw [hrun]
  simp [hrem, fixedWeightOracle, List.any_eq_true]

/-- A finite-set sample scan misses exactly when the sample and marked set
are disjoint. -/
theorem scan_run_sample_disjoint {N : ℕ} (q : ℕ)
    (sample marked : Finset (Fin N))
    (hsample : sample.card = queryCount N q) :
    run (scanPolicy q sample.toList) (fixedWeightOracle marked) q [] = false
      ↔ Disjoint sample marked := by
  have hlen : sample.toList.length ≤ q := by
    rw [Finset.length_toList, hsample]
    exact min_le_right N q
  have hhit := scan_run_sample_hit q sample.toList marked
    sample.nodup_toList hlen
  constructor
  · intro hrun
    apply Finset.disjoint_left.mpr
    intro i hi hmarked
    have hmem : i ∈ sample.toList := Finset.mem_toList.mpr hi
    have htrue := hhit.mpr ⟨i, hmem, hmarked⟩
    simp [hrun] at htrue
  · intro hdisjoint
    cases hrun : run (scanPolicy q sample.toList)
        (fixedWeightOracle marked) q [] with
    | false => rfl
    | true =>
        have hhit' := hhit.mp hrun
        rcases hhit' with ⟨i, hi, hmarked⟩
        exact False.elim ((Finset.disjoint_left.mp hdisjoint)
          (Finset.mem_toList.mp hi) hmarked)

end FixedWeightAsymmetricDetection




namespace FixedWeightAsymmetricDetection

private theorem list_foldl_add_sum {α : Type*} (xs : List α)
    (f : α → ℝ) (init : ℝ) :
    xs.foldl (fun acc x => acc + f x) init = init + (xs.map f).sum := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih (init + f x)]
      ring

/-- Assuming the sample/run equivalence, the constructed strategy has exactly
the hypergeometric false-negative probability on every marked input. -/
theorem upperBound_falseNegative_exact
    {N r q : ℕ} (α : ℝ) (hα : 0 ≤ α) (hα1 : α < 1)
    (hcard : Fintype.card (Fin N) = N) (marked : Finset (Fin N))
    (hmarked : marked.card = r)
    (hr : 1 ≤ r) (hrN : r ≤ N)
    (hrun : ∀ sample : Finset (Fin N),
      sample.card = queryCount N q →
        (run (scanPolicy q sample.toList) (fixedWeightOracle marked) q [] = false ↔
          Disjoint sample marked)) :
    falseNegativeProbability (upperBoundStrategy q α hα hα1 hcard) q marked =
      (1 - α) * ((Nat.choose (N - q) r : ℝ) / (Nat.choose N r : ℝ)) := by
  let samples : List (Finset (Fin N)) := (scanSubsets N q).toList
  let weight : ℝ := (1 - α) / (samples.length : ℝ)
  have hsample_size (sample : Finset (Fin N)) (hsample : sample ∈ samples) :
      sample.card = queryCount N q := by
    have hmem : sample ∈ scanSubsets N q := by
      simpa [samples] using (Finset.mem_toList.mp hsample)
    simpa [scanSubsets] using hmem
  have hindicator (sample : Finset (Fin N)) (hsample : sample ∈ samples) :
      (if run (scanPolicy q sample.toList) (fixedWeightOracle marked) q []
        then (0 : ℝ) else 1) =
      (if Disjoint sample marked then (1 : ℝ) else 0) := by
    have hrun' := hrun sample (hsample_size sample hsample)
    cases hruns : run (scanPolicy q sample.toList) (fixedWeightOracle marked) q [] with
    | false =>
        have hdisj := hrun'.mp hruns
        simp [hdisj]
    | true =>
        have hnot : ¬ Disjoint sample marked := by
          intro hdisj
          have := hrun'.mpr hdisj
          simp [hruns] at this
        simp [hnot]
  have himmediate :
      run (immediateAccept (N := N)) (fixedWeightOracle marked) q [] = true := by
    cases q <;> simp [run, immediateAccept]
  have hfold :
      (samples.map (fun sample => (scanPolicy q sample.toList, weight))).foldl
        (fun total entry => total + entry.2 *
          (if run entry.1 (fixedWeightOracle marked) q [] then (0 : ℝ) else 1)) 0 =
      (samples.map (fun sample => weight *
        (if run (scanPolicy q sample.toList) (fixedWeightOracle marked) q []
          then (0 : ℝ) else 1))).sum := by
    rw [list_foldl_add_sum]
    simp [List.map_map, Function.comp_def]
  have hmap :
      (samples.map (fun sample => weight *
        (if run (scanPolicy q sample.toList) (fixedWeightOracle marked) q []
          then (0 : ℝ) else 1))).sum =
      (samples.map (fun sample => weight *
        (if Disjoint sample marked then (1 : ℝ) else 0))).sum := by
    congr 1
    apply List.map_congr_left
    intro sample hsample
    simp [hindicator sample hsample]
  have hcount := uniform_sample_disjoint_weight_sum
    (t := queryCount N q) marked (1 - α) (by simp [queryCount])
  have hscanfn :
      falseNegativeProbability (upperBoundStrategy q α hα hα1 hcard) q marked =
        (1 - α) * ((Nat.choose (N - marked.card) (queryCount N q) : ℝ) /
          (Nat.choose N (queryCount N q) : ℝ)) := by
    change ([(immediateAccept, α)] ++
      samples.map (fun (sample : Finset (Fin N)) =>
        (scanPolicy q sample.toList, weight))).foldl
        (fun (total : ℝ) (entry : Algorithm N × ℝ) => total + entry.2 *
          (if run entry.1 (fixedWeightOracle marked) q [] then (0 : ℝ) else 1)) 0 = _
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil,
      himmediate, if_true, mul_zero, zero_add]
    rw [hfold, hmap]
    simpa [samples, scanSubsets, weight, hcard] using hcount
  by_cases hqN : q ≤ N
  · have hquery : queryCount N q = q := by
      simp [queryCount, Nat.min_eq_right hqN]
    have hratio := disjoint_choose_ratio N r q hrN hqN
    rw [hscanfn, hmarked, hquery]
    exact congrArg (fun x : ℝ => (1 - α) * x) hratio
  · have hNq : N ≤ q := by omega
    have hquery : queryCount N q = N := by
      simp [queryCount, Nat.min_eq_left hNq]
    have hsub : N - q = 0 := Nat.sub_eq_zero_of_le hNq
    have hzeroSample : Nat.choose (N - r) N = 0 :=
      Nat.choose_eq_zero_of_lt (by omega)
    rw [hscanfn, hmarked, hquery, hzeroSample]
    have hzeroTarget : Nat.choose (N - q) r = 0 := by
      rw [hsub]
      exact Nat.choose_eq_zero_of_lt (by omega)
    rw [hzeroTarget]
    simp

/-- The exact characterization follows from the lower bound and the explicit
uniform-sampling strategy, provided the indicated run/sample fact holds. -/
theorem exactCharacterization_of_runFact
    (hrun : ∀ {N q : ℕ} (marked sample : Finset (Fin N)),
      sample.card = queryCount N q →
        (run (scanPolicy q sample.toList) (fixedWeightOracle marked) q [] = false ↔
          Disjoint sample marked)) :
    ExactCharacterization := by
  intro N r q hr hrN α β hα hα1 hβ hβ1
  constructor
  · exact necessary_inequality_of_feasible hrN
  · intro hbound
    let alg : RandomizedAlgorithm N :=
      upperBoundStrategy q α hα hα1 (Fintype.card_fin N)
    have hvalid : ∀ entry ∈ alg.support, ValidAlgorithm q entry.1 := by
      intro entry hentry
      let samples : List (Finset (Fin N)) := (scanSubsets N q).toList
      change entry ∈ [(immediateAccept, α)] ++
        samples.map (fun sample =>
          (scanPolicy q sample.toList, (1 - α) / (samples.length : ℝ))) at hentry
      simp only [List.mem_append, List.mem_cons, List.mem_nil_iff,
        List.mem_map] at hentry
      rcases hentry with h | h
      · rcases h with heq | hfalse
        · rw [heq]
          simp [ValidAlgorithm, immediateAccept]
        · simp at hfalse
      · rcases h with ⟨sample, hsample, heq⟩
        rw [← heq]
        exact scanPolicy_valid
    have hfp : falsePositiveProbability alg q ≤ α := by
      change falsePositiveProbability
        (upperBoundStrategy q α hα hα1 (Fintype.card_fin N)) q ≤ α
      rw [upperBound_falsePositive q α hα hα1 (Fintype.card_fin N)]
    have hfn : ∀ marked : Finset (Fin N), marked.card = r →
        falseNegativeProbability alg q marked ≤ β := by
      intro marked hmarked
      rw [upperBound_falseNegative_exact α hα hα1 (Fintype.card_fin N)
        marked hmarked hr hrN (hrun (N := N) (q := q) marked)]
      exact hbound
    exact ⟨alg, hvalid, hfp, hfn⟩

/-- The concrete finite-set sample scan supplies the run fact needed by the
integration theorem. -/
theorem exactCharacterization_of_scan_run_sample_disjoint :
    ExactCharacterization := by
  apply exactCharacterization_of_runFact
  intro N q marked sample hsample
  exact scan_run_sample_disjoint q sample marked hsample

end FixedWeightAsymmetricDetection

theorem solution :
    FixedWeightAsymmetricDetection.ExactCharacterization :=
  FixedWeightAsymmetricDetection.exactCharacterization_of_scan_run_sample_disjoint
