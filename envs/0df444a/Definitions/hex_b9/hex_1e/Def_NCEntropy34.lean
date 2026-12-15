-- Prove2me | Definitions.hex_b9.hex_1e.Def_NCEntropy34
-- name    : NCEntropy34
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T08:15:43.719713+00:00
-- url     : https://prove2.me/theorems/b91e2076-d0f7-58a8-84c0-fb86c1f2aa01
-- title:
--   Adaptive matching and the penalty for mismatched types
-- statement:
--   The entropy bounds for the sampled arrays yield a single matching valid for every subtuple, even when its positions depend on both arrays. Marked symbols can be restored in two stages using the matched observations on the other side. With type-dependent deletion rates, the mean loss falls below the within-type value by a term controlled by the number of mismatches, up to the recovery error.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Theorem 1 and its Lean formalization. Lean modules include Noncomputability.JointFloor, Noncomputability.ScoreMask, Noncomputability.ScoreAverage, Noncomputability.Adaptive.

import Definitions.hex_6c.hex_3f.Def_NCEntropy33

/- Noncomputability.JointFloor -/
section
/-! # Lower bounds for the joint entropy of two sampled arrays -/

namespace Noncomputability.Sampling
open Control Finset

/-- The hashed observation interpolates between a full report and an
omission. Each endpoint incurs at most the original marginal deficit. -/
theorem joint_floor {b n : ℕ} (q : Arrays b n → ℝ) (pos : ∀ z, 0 ≤ q z)
    (one : ∑ z, q z = 1) (even : 2 ∣ b) (a u err : ℝ) (ha : 0 ≤ a) (_hu : 0 ≤ u)
    (h : a+u ≤ 1) (dx : (n : ℝ)*b - bits (law q Prod.fst) ≤ err)
    (dy : (n : ℝ)*b - bits (law q Prod.snd) ≤ err) (C : Masks n) :
    let Z := fun z : Arrays b n => retain z.2 C
    (0 ≤ arrayCost q C + err) ∧
    (u*(arrayCost q C + err) + (a+u/2)*n*b + (1-(a+u/2))*(C.card : ℝ)*b - err ≤
      bits (law q Z) + (a * given q Prod.fst Z + u * arrayMean q Prod.fst Z)) := by
  intro Z
  have joint : (n : ℝ)*b - err ≤ bits (law q Z) + given q Prod.fst Z := by
    have recov := recover_bits q pos one Prod.fst Prod.fst Z (fun _ _ _ e => e)
    linarith only [dx, recov]
  have sampled : (C.card : ℝ)*b - err ≤ bits (law q Z) := by
    let Y := fun z : Arrays b n => retain z.2 Cᶜ
    have recov := recover_bits q pos one Prod.snd Y Z (by
      intro z v h1 h2
      have eq := retain_union_eq _ _ _ _ _ _ h1 h2
      funext i
      simpa [retain, union_compl] using congrFun eq i)
    have upper := (given_bits q pos one Y Z).trans (fixed_bits q pos one Prod.snd Cᶜ)
    have width : (C.card : ℝ)*b + (Cᶜ.card : ℝ)*b = (n : ℝ)*b := by
      rw [← add_mul, ← Nat.cast_add, card_add_card_compl, Fintype.card_fin]
    linarith only [recov, dy, upper, width]
  have half := (reveal_half q pos one Prod.fst Z).trans
    (reveal_le_hash q pos one even Prod.fst Z)
  have omitted : 0 ≤ 1-a-u := by linarith only [h]
  unfold arrayCost
  constructor
  · linarith only [half, joint, sampled]
  · linarith only [mul_le_mul_of_nonneg_left joint ha, mul_le_mul_of_nonneg_left sampled omitted]

end Noncomputability.Sampling
end

/- Noncomputability.ScoreMask -/
section
/-! # Bounding the hash cost by the score deficit, mask by mask -/

namespace Noncomputability.Sampling
open Control Finset
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

/-- The nonnegative shifted cost is submodular in C. The upper bound
keeps the factor u in front of the entire shifted cost. -/
theorem score_mask {b n : ℕ} (q : Arrays b n → ℝ) (pos : ∀ z, 0 ≤ q z)
    (one : ∑ z, q z = 1) (even : 2 ∣ b) (a u err : ℝ) (ha : 0 ≤ a) (hu : 0 ≤ u)
    (h : a+u ≤ 1) (dx : (n : ℝ)*b - bits (law q Prod.fst) ≤ err)
    (dy : (n : ℝ)*b - bits (law q Prod.snd) ≤ err) (C : Masks n) :
    (0 ≤ arrayCost q C + err) ∧ (u * (arrayCost q C + err) +
      (∑ d, drawLaw a u d * ((b : ℝ)*C.card -
        given q (tuple C ∘ Prod.snd) (message d ∘ Prod.fst))) ≤
      (a+u/2)*C.card*b + err) := by
  obtain ⟨nn,floor⟩ := joint_floor q pos one even a u err ha hu h dx dy C
  refine ⟨nn,?_⟩
  have lo := draw_lower q pos one a u ha hu h Prod.fst (fun z => retain z.2 C)
  have hi := draw_score q pos one even a u ha hu h C
  dsimp only [Function.comp_def] at hi ⊢
  linarith only [floor,lo,hi]

end Noncomputability.Sampling
end

/- Noncomputability.ScoreAverage -/
section
/-! # Using the score hypothesis at its stated sampling probability -/

namespace Noncomputability.Sampling
open Finset
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

/-- Exchanging the two finite sums recovers exactly the score in Tests.
Only the mean cardinality of the second sample enters the linear term. -/
theorem score_average {b n : ℕ} (q : Arrays b n → ℝ) (a u p err : ℝ)
    (hp : 0 < p) (hp1 : p < 1) (tests : Tests q a u p err)
    (fixed : ∀ C : Masks n, u * (arrayCost q C + err) +
      (∑ d, drawLaw a u d * ((b : ℝ)*C.card -
        given q (tuple C ∘ Prod.snd) (message d ∘ Prod.fst))) ≤
      (a+u/2)*C.card*b + err) :
    u * (∑ S, maskMass p S * (arrayCost q S + err)) ≤ 2 * err := by
  let f (C : Masks n) (d : Fin n → Draw b) :=
    (b : ℝ)*C.card - given q (tuple C ∘ Prod.snd) (message d ∘ Prod.fst)
  have score_eq : (∑ S, maskMass p S * ∑ d, drawLaw a u d * f S d) =
      ∑ d, drawLaw a u d * score q p d := by
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun d _ => ?_
    change _ = drawLaw a u d * ∑ S, maskMass p S * f S d
    rw [mul_sum]
    exact sum_congr rfl fun S _ => mul_left_comm _ _ _
  obtain ⟨pos,one,_⟩ := mask_law n p hp.le hp1.le
  have avg := sum_le_sum (s := univ) fun S _ => mul_le_mul_of_nonneg_left (fixed S) (pos S)
  conv at avg => lhs; arg 2; ext; rw [mul_add]
  conv at avg => rhs; arg 2; ext; rw [mul_add]
  rw [sum_add_distrib,sum_add_distrib] at avg
  have cost : (∑ S : Masks n, maskMass p S * ((a+u/2)*S.card*b)) =
      (a+u/2)*(p*n)*b := by
    rw [← mask_width n p hp.le hp1.le, mul_sum, sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  have main : (∑ S, maskMass p S * (u * (arrayCost q S + err))) =
      u * ∑ S, maskMass p S * (arrayCost q S + err) := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  change (∑ S, maskMass p S * (u * (arrayCost q S + err))) +
    (∑ S, maskMass p S * ∑ d, drawLaw a u d * f S d) ≤ _ at avg
  rw [main,score_eq,cost,← sum_mul,one,one_mul] at avg
  unfold drawLaw at avg
  linarith only [avg,tests.2.2.2.2]

end Noncomputability.Sampling
end

/- Noncomputability.Adaptive -/
section
/-! # The adaptive sampling lemma of Appendix A -/

namespace Noncomputability.Sampling
open Finset
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1300000

/-- Use the score at p once. The chord for a nonnegative submodular
function transfers its mean to any of the cell samples. -/
theorem array_bounds : ArrayBounds 2 := by
  intro b n q a u p err even ha hu h hp hp1 hn tests c
  have fixed := score_mask q tests.1 tests.2.1 even a u err ha hu.le h
    tests.2.2.1 tests.2.2.2.1
  have avg := score_average q a u p err hp hp1 tests (fun C => (fixed C).2)
  let F := fun C => arrayCost q C + err
  have sub (S T : Masks n) : F (S ∩ T) + F (S ∪ T) ≤ F S + F T := by
    unfold F
    linarith only [array_submodular q tests.1 tests.2.1 S T]
  have transfer := rate_transfer F (fun S => (fixed S).1) sub p hp hp1 c
  have hd : 0 < min p (1-p) := lt_min hp (sub_pos.mpr hp1)
  have he := (Nat.cast_nonneg _).trans hn
  have drop : (∑ t : Frame n, arrayCost q (sample c t)) ≤ ∑ t : Frame n, F (sample c t) :=
    sum_le_sum fun _ _ => le_add_of_nonneg_right he
  refine drop.trans ?_
  rw [← mul_div_assoc, le_div_iff₀ (mul_pos hu hd), mul_comm _ (u * _), mul_assoc]
  refine (mul_le_mul_of_nonneg_left transfer hu.le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left avg (by positivity)

/-- An explicit absolute constant. No effort is made to optimize it. -/
theorem adaptive_explicit : Adaptive 35607808 := by
  rw [show (35607808:ℝ) = 17803904*2 by norm_num]
  exact adaptive_of_array (by norm_num) array_bounds

/-- Choose the permutation before the auxiliary probability space and
the data-dependent set are specified. -/
theorem adaptive : ∃ K : ℝ, 0 < K ∧ Adaptive K :=
  ⟨35607808, by norm_num, adaptive_explicit⟩

end Noncomputability.Sampling
end

/- Noncomputability.AdaptiveTransfer -/
section
/-! # The loss in (8) under the classical adaptive sampling lemma -/
namespace Noncomputability.Sampling
open Survival Finset

/-- The factor in front of the formal excess is absolute. One factor p
comes from the frequency of hashes and one from the sampled second set. -/
theorem physical_rate {b n : ℕ} {K : ℝ} (adaptive : Adaptive K)
    (q : Rows b n × Rows b n → ℝ) (p Ξ : ℝ) (even : 2 ∣ b) (hp : 0 < p)
    (small : p ≤ 1/(20*(1+17090328))) (size : 8*(n : ℝ) ≤ Ξ) :
    let u := p * (2:ℝ)^(-60 : ℤ)/5
    Tests q u u p ((18*17090328+132)*Ξ) →
    Matched q (K * (18*17090328+132) * 5 * (2:ℝ)^60 * Ξ / p^2) := by
  intro u tests
  have half : p ≤ 1/2 := small.trans (by norm_num)
  have hu : 0 < u := by unfold u; positivity
  have few : u+u ≤ 1 := by
    unfold u
    norm_num
    linarith only [half]
  have h := adaptive q u u p _ even hu.le hu few hp (by linarith only [half])
    (by linarith only [size, Nat.cast_nonneg (α := ℝ) n]) tests
  rw [min_eq_left (by linarith only [half] : p ≤ 1-p)] at h
  refine Eq.mp (congrArg (Matched q) ?_) h
  unfold u
  norm_num
  field_simp

end Noncomputability.Sampling

namespace Noncomputability.Layout.Ports
open Graph Control Sharing Switching RealPauli Finset Nonadditivity Channels FlagEntropy
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 3500000

/-- Conditional only on the classical sampling step for the measurement
estimate. The permutation can be selected before the auxiliary randomness. -/
theorem match_arrays {b : ℕ} {K : ℝ} (adaptive : Sampling.Adaptive K)
    (C : Ports b) (p : ℝ) (valid : C.Valid p) (hp : 0 < p)
    (small : p ≤ 1/(20*(1+17090328))) (even : 2 ∣ b) (n : ℕ) :
    let d := Mask.portWidths (widths b) n
    let e := Mask.flatEquiv (widths b) (physical C.control C.helper) n
    ∃ (A : Mask.Dual d → unitary (Register (total b*n) 1))
      (up : Law n (3/5)) (w : Law n p),
      Mask.ActsBySigns d e A ∧
      (∀ S, up.mass S = ∏ j, if j ∈ S then (3:ℝ)/5 else 1-3/5) ∧
      (∀ S, w.mass S = ∏ j, if j ∈ S then p else 1-p) ∧
      ∀ (v : Mask.PairRows (total b*n) 1 → ℂ) (hv : ∑ i, Complex.normSq (v i) = 1),
        let ρ := toState (pureState v hv)
        let f := Mask.switchProfile (widths b) n p C.R A ρ
        ∃ (B : Type) (_ : Fintype B) (_ : DecidableEq B)
          (E : QIT.Ensemble (Survival.Rows b n) (PortWord b n))
          (R : Readouts b n (Assignment b n) (Word b) B (Survival.Rows b n)), C.Reads ρ E ∧
          R.q = assignmentMass up ∧ R.width = (fun t i => (reportWidth t i : ℝ)) ∧ R.LocalReadout C f ∧
          let V := (∑ S, ∑ U, up.mass U * f (S ∪ (U ×ˢ univ))) / Fintype.card (Finset (Fin n × Site))
          let Ξ := V + p*(meanFraction p * n * b) - R.mean w R.loss + 246*n
          let q := fun z : Survival.Rows b n × Survival.Rows b n => C.arrayLaw E z.1 z.2
          8*(n : ℝ) ≤ Ξ ∧ Sampling.Matched q (K * (18*17090328+132) * 5 * (2:ℝ)^60 * Ξ / p^2) := by
  intro d e
  obtain ⟨A,act,main⟩ := C.sampling_tests p valid hp.le small even n
  obtain ⟨up,hu⟩ := independent_law n (3/5) (by norm_num) (by norm_num)
  obtain ⟨w,hw⟩ := independent_law n p hp.le (small.trans (by norm_num))
  refine ⟨A,up,w,act,hu,hw,?_⟩
  intro v hv ρ f
  obtain ⟨B,fb,db,E,R,read,mass,width,link,all⟩ := main v hv up hu
  obtain ⟨size,tests⟩ := all w hw
  refine ⟨B,fb,db,E,R,read,mass,width,link,?_⟩
  intro V Ξ q
  exact ⟨size,Sampling.physical_rate adaptive q p Ξ even hp small size tests⟩

end Noncomputability.Layout.Ports
end

/- Noncomputability.PhysicalReliability -/
section
/-! # Simultaneous costs for matching and false positives at the physical rates -/

namespace Noncomputability.Sampling
open Finset
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

/-- The same cost that controls the adaptive conditional entropies
controls spurious equalities up to a factor of four. -/
theorem physical_reliability {b n : ℕ} (q : Arrays b n → ℝ) (p Ξ : ℝ) (even : 2 ∣ b)
    (hp : 0 < p) (small : p ≤ 1/(20*(1+17090328))) (size : 8*(n : ℝ) ≤ Ξ) :
    let u := p * (2:ℝ)^(-60 : ℤ)/5
    let K := 35607808 * (18*17090328+132) * 5 * (2:ℝ)^60 * Ξ / p^2
    Tests q u u p ((18*17090328+132)*Ξ) → Reliable q K (4*K) := by
  intro u K tests
  have mat : Matched q K := physical_rate adaptive_explicit q p Ξ even hp small size tests
  obtain ⟨π,ok,bound⟩ := matched_reliable q tests.1 tests.2.1 K _ mat tests.2.2.1
  refine ⟨π,ok,bound.trans ?_⟩
  have hx : 0 ≤ Ξ := by linarith only [size,Nat.cast_nonneg (α := ℝ) n]
  have small' : p ≤ 1 := small.trans (by norm_num)
  have low : 35607808 * (18*17090328+132) * 5 * (2:ℝ)^60 * Ξ ≤ K :=
    le_div_iff₀ (by positivity : 0 < p^2) |>.mpr
      (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hp.le small'))
  linarith only [low,size,hx]

end Noncomputability.Sampling
end

/- Noncomputability.SampleCost -/
section
/-! # One cost for the matching and the two marginal deficits -/

namespace Noncomputability.Sampling.Pivot.Test
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

theorem sample_cost {D : Type} [Fintype D] {b n Δ : ℕ} (T : Test D b n Δ) {p X : ℝ}
    (even : 2 ∣ b) (hp : 0 < p) (small : p ≤ 1/(20*(1+17090328))) (size : 8*(n:ℝ) ≤ X) :
    let μ := law T.base (fun d => (T.X d,T.Y d))
    let a := p*(2:ℝ)^(-60:ℤ)/5
    let c := 35607808 * (18*17090328+132) * 5 * (2:ℝ)^60
    let K := c*X/p^2
    Tests μ a a p ((18*17090328+132)*X) → Reliable μ K (4*K) ∧ T.defect*p^2 ≤ c*X := by
  intro μ a c K tests
  refine ⟨physical_reliability μ p X even hp small size tests, ?_⟩
  have costs := max_le tests.2.2.1 tests.2.2.2.1
  dsimp only [μ] at costs
  rw [observe_twice, observe_twice] at costs
  have bound : T.defect ≤ (18*17090328+132)*X := costs
  have hx : 0 ≤ X := le_trans (by positivity) size
  have hp1 : p ≤ 1 := small.trans (by norm_num)
  calc
    _ ≤ ((18*17090328+132)*X)*p^2 := mul_le_mul_of_nonneg_right bound (sq_nonneg _)
    _ ≤ (18*17090328+132)*X := mul_le_of_le_one_right (by positivity) (pow_le_one₀ hp.le hp1)
    _ ≤ c*X := mul_le_mul_of_nonneg_right (by norm_num [c]) hx

end Noncomputability.Sampling.Pivot.Test
end

/- Noncomputability.RepairedEquality -/
section
/-! # Equality tests after repair of the matching -/

namespace Noncomputability.Sampling
open Finset

variable {b N n : ℕ} {V : Type}

/-- Choose a typed repair for every realized pair of arrays. -/
theorem exists_repaired (π : Rule b N) (e : Repair.Port n V ≃ Fin N) :
    ∃ σ : Arrays b N → V → PermutationTest.Perm n,
      ∀ z, Repair.Repairs ((e.trans (π z)).trans e.symm) (σ z) :=
  ⟨fun z => Repair.repair ((e.trans (π z)).trans e.symm), fun _ => Repair.repair_spec _⟩

/-- Each false positive at a measured type is an equality at an index
moved by the original rule. This comparison holds for each array pair
before averaging, including when the matching depends on the arrays. -/
theorem repaired_equality [Fintype V] [DecidableEq V]
    (q : Arrays b N → ℝ) (pos : ∀ z, 0 ≤ q z) (π : Rule b N)
    (e : Repair.Port n V ≃ Fin N) (σ : Arrays b N → V → PermutationTest.Perm n)
    (ok : ∀ z, Repair.Repairs ((e.trans (π z)).trans e.symm) (σ z)) (U : Finset V) :
    let E := fun (z : Arrays b N) (i : Repair.Port n V) => decide (z.1 (e i) = z.2 (e i))
    (∑ z, q z * (((Repair.extra U (E z) (Repair.fixed (σ z))).card : ℝ) * b)) ≤
      volume q (movedEqual π) := by
  intro E
  refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg b)) (pos z)
  refine card_le_card_of_injOn e ?_ e.injective.injOn
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _, of_decide_eq_true (mem_filter.mp hi).2.1, ?_⟩
  intro fixed
  apply (ok z).false_positive hi
  change e.symm ((π z).symm (e i)) = i
  rw [fixed, e.symm_apply_apply]

end Noncomputability.Sampling
end

/- Noncomputability.ReliableRepair -/
section
/-! # Using one adaptive witness for all representative sets -/

namespace Noncomputability.Sampling
open Finset
set_option synthInstance.maxSize 8192

/-- The repair can be fixed before the representative set is chosen.
The same original permutation keeps the full matching guarantee. -/
theorem reliable_repair {b N n : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (q : Arrays b N → ℝ) (pos : ∀ z, 0 ≤ q z) (K L : ℝ) (h : Reliable q K L)
    (e : Repair.Port n V ≃ Fin N) :
    ∃ (π : Rule b N) (σ : Arrays b N → V → PermutationTest.Perm n),
      Routes q π K ∧ (∀ z, Repair.Repairs ((e.trans (π z)).trans e.symm) (σ z)) ∧
      ∀ U : Finset V,
        let E := fun (z : Arrays b N) (i : Repair.Port n V) => decide (z.1 (e i) = z.2 (e i))
        (∑ z, q z * (((Repair.extra U (E z) (Repair.fixed (σ z))).card : ℝ) * b)) ≤ L := by
  obtain ⟨π,routes,vol⟩ := h
  obtain ⟨σ,ok⟩ := exists_repaired π e
  exact ⟨π,σ,routes,ok,fun U => (repaired_equality q pos π e σ ok U).trans vol⟩

end Noncomputability.Sampling
end

/- Noncomputability.ErasedLoss -/
section
/-! # The erased records are determined by the marked tuples -/

namespace Noncomputability.Sampling
open Control Survival Finset
open scoped Classical
set_option synthInstance.maxSize 8192

theorem erased_loss {Ω W : Type} [Fintype Ω] [Fintype W] [DecidableEq W]
    {b N : ℕ} (w : Ω → ℝ) (pos : ∀ t, 0 ≤ w t) (one : ∑ t, w t = 1)
    (z : Ω → Arrays b N) (D E : Ω → Plan b N) (I J : Masks N) (Z : Ω → W) :
    given w (fun t => erased (D t) (E t) I J (z t)) Z ≤
      given w (fun t => (retain (z t).2 (E t).2,retain (z t).1 (D t).2)) Z := by
  have recover (x : Rows b N) (S T : Masks N) :
      retain x (S \ T) = retain (retain x S) Tᶜ := by
    funext i
    by_cases hi : i ∈ T <;> simp [retain,hi]
  apply given_le w pos one _ _ _ _ (fun _ _ e => e)
  intro s t _ e
  obtain ⟨h,g⟩ := Prod.mk.inj e
  simp only [erased,recover,h,g]

end Noncomputability.Sampling
end

/- Noncomputability.ReadoutLoss -/
section
/-! # Conditional entropy after a local readout of the reference -/

namespace Noncomputability.Sampling
open Control Finset

/-- Measuring the reference can only increase conditional entropy. Only the
observed joint law needs to come from the specified quantum state. -/
theorem readout_loss {Ω A B W : Type} [Fintype Ω] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype W] [DecidableEq W]
    (w : Ω → ℝ) (X : Ω → A) (Z : Ω → W) (ρ : QIT.State (A × B)) (Φ : QIT.Channel B W)
    (joint : (((QIT.Channel.idChannel A).prod Φ).applyState ρ).matrix =
      Matrix.diagonal (fun z => (law w (fun t => (X t,Z t)) z : ℂ))) :
    ρ.conditionalEntropy ≤ given w X Z := by
  have dpi := measured_dpi w X Z ρ (QIT.Channel.idChannel A) Φ joint
  have diag : ρ.marginalA.matrix = Matrix.diagonal (fun x => (law w X x : ℂ)) := by
    rw [← QIT.State.marginalA_applyState_id_prod ρ Φ, QIT.State.marginalA_matrix, joint]
    ext x y : 1
    by_cases h : x = y
    · subst y
      simp only [QIT.partialTraceB, Matrix.diagonal_apply_eq,
        ← Complex.ofReal_sum, law]
      rw [sum_comm]
      simp [Prod.mk.injEq, ite_and]
    · simp [QIT.partialTraceB, h]
  have swap : bits (law w (fun u => (Z u,X u))) = bits (law w (fun u => (X u,Z u))) := by
    rw [bits, bits, Fintype.sum_prod_type, Fintype.sum_prod_type, sum_comm]
    simp [law, and_comm]
  rw [mutualBits, QIT.mutualInformation,
    QIT.State.vonNeumann_eq_neg_sum_xlog2_of_diagonal _ _ diag] at dpi
  rw [QIT.State.conditionalEntropy_eq, given, swap]
  unfold bits at *
  linarith only [dpi]

end Noncomputability.Sampling
end

/- Noncomputability.DeletionChain -/
section
/-! # Restoring the two marked tuples in sequence -/

namespace Noncomputability.Sampling
open Survival Finset
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000

variable {b n : ℕ}

/-- The surviving marked values can be read off because each marked
coordinate was passed through in full before deletion. -/
private theorem marked_survivors {D E : Plan b n} {x y : Rows b n} (I : Masks n)
    (raw : markedRaw D) (same : D = E) (obs : kept D I x = kept E I y) :
    retain (retain x D.2) I = retain (retain y E.2) I := by
  subst E
  funext i
  by_cases hi : i ∈ I
  · by_cases hd : i ∈ D.2
    · simpa [retain, hi, hd, kept, message, surviving, raw i hd] using
        congrArg Prod.fst (congrFun obs i)
    · simp [retain,hd]
  · simp [retain,hi]

/-- Once the marked tuple is known, the entire original message is
determined by it and the surviving reports. -/
private theorem original_message {D E : Plan b n} {x y : Rows b n} (I : Masks n)
    (same : D = E) (obs : kept D I x = kept E I y)
    (marked : retain x D.2 = retain y E.2) :
    message D.1 x = message E.1 y := by
  subst E
  funext i
  by_cases hi : i ∈ D.2
  · have eq : x i = y i := by simpa [retain,hi] using congrFun marked i
    simp [message, eq]
  · simpa [kept, surviving, message, hi] using congrFun obs i

variable {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (pos : ∀ t, 0 ≤ w t) (one : ∑ t, w t = 1)
include pos one

private theorem fixed_masks (z : Ω → Arrays b n) (D E : Ω → Plan b n)
    (rawD : ∀ t, markedRaw (D t)) (rawE : ∀ t, markedRaw (E t)) (I J : Masks n) :
    let X := fun t => retain (z t).1 (D t).2
    let Y := fun t => retain (z t).2 (E t).2
    given w (fun t => (Y t,X t)) (fun t => remaining (D t) (E t) I J (z t)) ≤
      given w Y (fun t => (retain (Y t) J,surviving (D t) I,kept (D t) I (z t).1)) +
      given w X (fun t => (retain (X t) I,(E t).1,message (E t).1 (z t).2)) := by
  intro X Y
  rw [given_chain w pos one Y X]
  apply add_le_add
  · refine given_le w pos one _ _ _ _ ?_ (fun _ _ _ e => e)
    intro s t h
    simp only [remaining, Prod.mk.injEq] at h
    obtain ⟨d,e,hx,hy⟩ := h
    exact Prod.ext (marked_survivors J (rawE s) e hy)
      (Prod.ext (congrArg (fun A => surviving A I) d) hx)
  · refine given_le w pos one _ _ _ _ ?_ (fun _ _ _ e => e)
    intro s t h
    simp only [remaining, Prod.mk.injEq] at h
    obtain ⟨marked,d,e,hx,hy⟩ := h
    exact Prod.ext (marked_survivors I (rawD s) d hx)
      (Prod.ext (congrArg (fun A : Plan b n => A.1) e) (original_message J e hy marked))

/-- Restore the second marked tuple first. In the second step its
original message is available, regardless of its survival mask. -/
theorem deletion_chain (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) (z : Ω → Arrays b n)
    (D E : Ω → Plan b n) (rawD : ∀ t, markedRaw (D t)) (rawE : ∀ t, markedRaw (E t)) :
    deletionLoss w r z D E ≤
      (∑ I : Masks n, maskMass (1-r) I * restoreLoss w r (fun t => retain (z t).2 (E t).2)
        (fun t => (surviving (D t) I, kept (D t) I (z t).1))) +
      restoreLoss w r (fun t => retain (z t).1 (D t).2)
        (fun t => ((E t).1,message (E t).1 (z t).2)) := by
  obtain ⟨nn,mass,_⟩ := mask_law n (1-r) (sub_nonneg.mpr hr1) (sub_le_self _ hr)
  unfold deletionLoss restoreLoss
  rw [← sum_add_distrib]
  refine sum_le_sum fun I _ => ?_
  have step := sum_le_sum (s := univ) fun J _ =>
    mul_le_mul_of_nonneg_left (fixed_masks w pos one z D E rawD rawE I J) (nn J)
  simp only [mul_add, sum_add_distrib, ← sum_mul, mass, one_mul] at step
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left step (nn I)

end Noncomputability.Sampling
end

/- Noncomputability.DrawCompletion -/
section
/-! # Completing the observed words on a selected set of ports -/

namespace Noncomputability.Sampling
open Sharing Switching Survival Finset

variable {b n : ℕ}

/-- In suitable input coordinates the hash is projection onto the first
half of the bits. The remaining coordinates complete it, also for odd b. -/
private theorem hash_completion (h : Hash b) :
    ∃ f : Word b → Word (b - b/2),
      ∀ x y, h.map x = h.map y → f x = f y → x = y := by
  let idx : (Fin (b/2) ⊕ Fin (b - b/2)) ≃ Fin b :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (Nat.div_le_self b 2)))
  let first : Word b →ₗ[ZMod 2] Word (b/2) :=
    { toFun := fun x j => x (idx (.inl j))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have onto : Function.Surjective first := by
    intro y
    refine ⟨fun i => Sum.elim y (fun _ => 0) (idx.symm i), ?_⟩
    funext j
    change Sum.elim y (fun _ => 0) (idx.symm (idx (.inl j))) = _
    rw [idx.symm_apply_apply]
    rfl
  obtain ⟨e,he⟩ := hash_transitive ⟨first,onto⟩ h
  refine ⟨fun x j => (e x) (idx (.inr j)), ?_⟩
  intro x y front back
  rw [← he, ← he] at front
  apply e.injective
  funext i
  obtain ⟨j,rfl⟩ := idx.surjective i
  cases j with
  | inl j => exact congrFun front j
  | inr j => exact congrFun back j

private theorem word_completion (d : Draw b) :
    ∃ f : Word b → Word (missing b d), ∀ x y,
      (d.1 = some true → x = y) →
      (d.1 = some false → d.2.map x = d.2.map y) → f x = f y → x = y := by
  rcases d with ⟨_|⟨_|_⟩,h⟩
  · exact ⟨id, fun _ _ _ _ e => e⟩
  · obtain ⟨f,hf⟩ := hash_completion h
    exact ⟨f, fun x y _ e => hf x y (e rfl)⟩
  · exact ⟨fun _ => 0, fun _ _ e _ _ => e rfl⟩

/-- Given the reported message, supply exactly the missing bits on A.
No additional information about positions outside A is required. -/
theorem draw_completion (d : Fin n → Draw b) (A : Masks n) :
    ∃ f : Rows b n → (∀ i : ↥A, Word (missing b (d i.val))),
      ∀ x y, message d x = message d y → f x = f y → retain x A = retain y A := by
  choose g hg using fun i => word_completion (d i)
  refine ⟨fun x i => g i.val (x i.val), ?_⟩
  intro x y report extra
  funext i
  by_cases hi : i ∈ A
  · rw [retain, retain, if_pos hi, if_pos hi]
    refine hg i (x i) (y i) ?_ ?_ (congrFun extra ⟨i,hi⟩)
    · intro raw
      simpa [message,raw] using congrArg Prod.fst (congrFun report i)
    · intro hashed
      simpa [message,hashed] using congrArg Prod.snd (congrFun report i)
  · simp [retain,hi]

end Noncomputability.Sampling
end

/- Noncomputability.MissingCost -/
section
/-! # Entropy cost of completing selected words -/

namespace Noncomputability.Sampling
open Sharing Survival Finset Function

private theorem completion_size {b n : ℕ} (d : Fin n → Draw b) (A : Masks n) :
    QIT.log2 (Fintype.card (∀ i : ↥A, Word (missing b (d i.val)))) =
      ∑ i ∈ A, (missing b (d i) : ℝ) := by
  have size : Fintype.card (∀ i : ↥A, Word (missing b (d i.val))) =
      2 ^ (∑ i ∈ A, missing b (d i)) := by
    rw [Fintype.card_pi, ← sum_coe_sort, ← prod_pow_eq_pow_sum]
    simp [Word, ZMod.card]
  rw [size, Nat.cast_pow, Nat.cast_ofNat, QIT.log2, Real.log_pow,
    mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne', Nat.cast_sum]

/-- On a public observation, encode just the bits that its draw leaves
undetermined in the selected words. -/
theorem missing_cost {Ω W : Type} [Fintype Ω] [Fintype W] [DecidableEq W] {b n : ℕ}
    (w : Ω → ℝ) (pos : ∀ z, 0 ≤ w z) (one : ∑ z, w z = 1)
    (X : Ω → Rows b n) (d : Ω → Fin n → Draw b) (Z : Ω → W)
    (read : ReadsDraw X d Z) (A : Ω → Masks n) («public» : ∀ s t, Z s = Z t → A s = A t) :
    given w (fun z => retain (X z) (A z)) Z ≤ missingCost w d A := by
  classical
  haveI : Nonempty Ω := by
    by_contra h
    letI := not_nonempty_iff.mp h
    simp at one
  let r := invFun Z
  have label (z) : Z (r (Z z)) = Z z := invFun_eq ⟨z, rfl⟩
  let D (y) := d (r y)
  let T (y) := A (r y)
  have draws (z) : D (Z z) = d z := (read _ _ (label z)).1
  have sets (z) : T (Z z) = A z := «public» _ _ (label z)
  let C (y : W) := ∀ i : ↥(T y), Word (missing b (D y i.val))
  choose f recover using fun y => draw_completion (D y) (T y)
  let pair (y : W) (x : Rows b n) := (message (D y) x, f y x)
  let encode (z) : C (Z z) := f (Z z) (X z)
  let decode (y : W) (c : C y) :=
    retain (invFun (pair y) (message (D y) (X (r y)), c)) (T y)
  have ok (z) : decode (Z z) (encode z) = retain (X z) (A z) := by
    have same : message (D (Z z)) (X (r (Z z))) = message (D (Z z)) (X z) :=
      (read _ _ (label z)).2.trans (congrArg (fun d => message d (X z)) (draws z).symm)
    have eq : pair (Z z) (invFun (pair (Z z)) (pair (Z z) (X z))) = pair (Z z) (X z) :=
      invFun_eq ⟨X z,rfl⟩
    unfold decode encode
    rw [same, ← sets z]
    exact recover _ _ _ (Prod.mk.inj eq).1 (Prod.mk.inj eq).2
  refine (given_alphabet w pos one _ Z C encode decode ok).trans_eq ?_
  refine sum_congr rfl fun z _ => congrArg (w z * ·) ?_
  unfold C
  rw [completion_size, draws, sets]

end Noncomputability.Sampling
end

/- Noncomputability.RestoreLoss -/
section
/-! # Entropy cost of restoring independently erased readouts -/

namespace Noncomputability.Sampling
open Control Survival Finset

variable {Ω W : Type} [Fintype Ω] [Fintype W] [DecidableEq W] {b n : ℕ}
    (w : Ω → ℝ) (pos : ∀ z, 0 ≤ w z) (one : ∑ z, w z = 1)
    (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) (Y : Ω → Rows b n) (Z : Ω → W)
include pos one hr hr1

/-- The survivors retain at least a fraction 1-r of the conditional
entropy. The chain rule assigns the rest to the deleted coordinates. -/
theorem restore_loss : restoreLoss w r Y Z ≤ r * given w Y Z := by
  obtain ⟨nn, mass, marg⟩ := mask_law n (1-r) (sub_nonneg.mpr hr1) (sub_le_self _ hr)
  have kept := retain_chord w pos one Y Z (maskMass (1-r)) nn mass id (1-r) marg
  have split (S : Masks n) := given_factor w pos one Y (fun z => retain (Y z) S) Z
    (fun _ _ _ e => congrArg (fun y => retain y S) e)
  have total :
      (∑ S : Masks n, maskMass (1-r) S * given w (fun z => retain (Y z) S) Z) +
        restoreLoss w r Y Z = given w Y Z := by
    unfold restoreLoss
    rw [← sum_add_distrib]
    simp_rw [← mul_add, ← split, ← sum_mul, mass, one_mul]
  simp only [id_eq] at kept
  linarith only [kept, total]

/-- Auxiliary labels used only in the restoration estimate are charged
at the deletion rate as well. -/
theorem restore_loss_aux {I : Type} [Fintype I] [DecidableEq I] (M : Ω → I) :
    restoreLoss w r Y Z ≤ r * (given w Y (fun z => (Z z,M z)) + bits (law w M)) :=
  (restore_loss w pos one r hr hr1 Y Z).trans
    (mul_le_mul_of_nonneg_left (forget_aux w pos one Y Z M) hr)

end Noncomputability.Sampling
end

/- Noncomputability.RestoreMatched -/
section
/-! # Restoring a marked tuple by completing its matched partners -/

namespace Noncomputability.Sampling
open Control Survival Finset
set_option synthInstance.maxSize 8192

/-- Describe the two matched sets, complete the source symbols and
then use the matching. The observation Z need not determine the sets. -/
theorem restore_matched {Ω W : Type} [Fintype Ω] [Fintype W] [DecidableEq W] {b n : ℕ}
    (w : Ω → ℝ) (pos : ∀ t, 0 ≤ w t) (one : ∑ t, w t = 1)
    (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) (X Y : Ω → Rows b n) (A B : Ω → Masks n)
    (d : Ω → Fin n → Draw b) (Z : Ω → W) (read : ReadsDraw X d Z) (K : ℝ)
    (predict : given w (fun t => retain (Y t) (B t))
      (fun t => (retain (X t) (A t),A t,B t)) ≤ K) :
    restoreLoss w r (fun t => retain (Y t) (B t)) Z ≤
      r * (missingCost w d A + K + 2*n) := by
  let M := fun t => (A t,B t)
  let W' := fun t => (Z t,M t)
  let U := fun t => retain (X t) (A t)
  let V := fun t => retain (Y t) (B t)
  have masks : bits (law w M) ≤ 2*n :=
    (observed_pair w pos one A B).trans (by
      linarith only [mask_bits w pos one A, mask_bits w pos one B])
  have width : given w U W' ≤ missingCost w d A := missing_cost w pos one X d W'
    (fun s t h => read s t (Prod.mk.inj h).1) A (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).1)
  have cost : given w V (fun t => (U t,W' t)) ≤ K := by
    refine le_trans ?_ predict
    apply given_le w pos one
    · intro s t e
      exact Prod.ext (Prod.mk.inj e).1 (Prod.mk.inj (Prod.mk.inj e).2).2
    · exact fun _ _ _ e => e
  have joint : given w V W' ≤ given w (fun t => (U t,V t)) W' :=
    given_le w pos one _ _ _ _ (fun _ _ e => e) (fun _ _ _ e => (Prod.mk.inj e).2)
  rw [given_chain w pos one] at joint
  refine (restore_loss_aux w pos one r hr hr1 V Z M).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add (joint.trans (add_le_add width cost)) masks) hr

end Noncomputability.Sampling
end

/- Noncomputability.PartnerCosts -/
section
/-! # Restoration in either direction with the same matching rule -/

namespace Noncomputability.Sampling
open Control Finset
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1100000

variable {Ω : Type} [Fintype Ω] {b n : ℕ} (w : Ω → ℝ) (pos : ∀ t, 0 ≤ w t)
    (one : ∑ t, w t = 1) (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) (z : Ω → Arrays b n)
    (D E : Ω → Plan b n) (π : Rule b n) (K : ℝ) (h : Routes (law w z) π K)

include pos one hr hr1 h

theorem restore_second (I : Masks n) :
    restoreLoss w r (fun t => retain (z t).2 (E t).2)
      (fun t => (surviving (D t) I, kept (D t) I (z t).1)) ≤
    r * (missingCost w (fun t => surviving (D t) I)
      (fun t => (E t).2.image (π (z t)).symm) + K + 2*n) := by
  refine restore_matched w pos one r hr hr1 (fun t => (z t).1) (fun t => (z t).2)
    _ _ _ _ (fun _ _ e => Prod.mk.inj e) K ?_
  have both := h Ω w z pos one rfl (fun t => (E t).2)
  refine le_trans (le_add_of_nonneg_left ?_) both
  rw [given, sub_nonneg]
  exact determined_bits w pos one _ _ (fun _ _ e => (Prod.mk.inj e).1)

theorem restore_first :
    restoreLoss w r (fun t => retain (z t).1 (D t).2)
      (fun t => ((E t).1,message (E t).1 (z t).2)) ≤
    r * (missingCost w (fun t => (E t).1) (fun t => (D t).2.image (π (z t))) +
      K + 2*n) := by
  let A := fun t => (D t).2
  let B := fun t => (A t).image (π (z t))
  have eq (t) : (B t).image (π (z t)).symm = A t := by
    simp [B,image_image,Function.comp_def]
  have both := h Ω w z pos one rfl B
  dsimp only at both
  simp only [eq] at both
  refine restore_matched w pos one r hr hr1 (fun t => (z t).2) (fun t => (z t).1)
    B A _ _ (fun _ _ e => Prod.mk.inj e) K ?_
  refine le_trans ?_ ((le_add_of_nonneg_right ?_).trans both)
  · apply given_le w pos one
    · intro s t e
      obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
      exact Prod.ext e₁ (congrArg Prod.swap e₂)
    · exact fun _ _ _ e => e
  · rw [given, sub_nonneg]
    exact determined_bits w pos one _ _ (fun _ _ e => (Prod.mk.inj e).1)

end Noncomputability.Sampling
end

/- Noncomputability.MeanMissing -/
section
/-! # Expected missing width after deleting marked raw symbols -/

namespace Noncomputability.Sampling
open Finset

/-- A marked observation is raw, so deletion increases its expected
missing width by exactly r times the entire word width. -/
theorem surviving_cost {b n : ℕ} (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (D : Plan b n) (raw : markedRaw D) (i : Fin n) :
    (∑ I : Masks n, maskMass (1-r) I * (missing b (surviving D I i) : ℝ)) =
      meanMissing r D i := by
  obtain ⟨_, mass, marg⟩ := mask_law n (1-r) (sub_nonneg.mpr hr1) (sub_le_self _ hr)
  by_cases mark : i ∈ D.2
  · have term (I : Masks n) :
        maskMass (1-r) I * (missing b (surviving D I i) : ℝ) =
          (maskMass (1-r) I - (if i ∈ I then maskMass (1-r) I else 0)) * b := by
      by_cases keep : i ∈ I <;> simp [surviving, mark, keep, missing, raw i mark]
    simp_rw [term, ← sum_mul, sum_sub_distrib, mass, marg]
    simp [meanMissing, mark, missing, raw i mark]
  · simp [surviving, mark, meanMissing, ← sum_mul, mass]

/-- The data, the plan, and the set requiring restoration can be
correlated. Only the deletion coins are sampled separately. -/
theorem mean_missing {Ω : Type} [Fintype Ω] {b n : ℕ} (w : Ω → ℝ)
    (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) (D : Ω → Plan b n)
    (raw : ∀ t, markedRaw (D t)) (A : Ω → Masks n) :
    (∑ I : Masks n, maskMass (1-r) I * missingCost w (fun t => surviving (D t) I) A) =
      ∑ t, w t * ∑ i ∈ A t, meanMissing r (D t) i := by
  simp only [missingCost, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← surviving_cost r hr hr1 (D t) (raw t) i, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

end Noncomputability.Sampling
end

/- Noncomputability.ChargeSum -/
section
/-! # Charging the two restoration costs to matched pairs -/

namespace Noncomputability.Sampling
open Finset

/-- Index each matched pair by its first position. The second marked set
pulls back under the matching and the first marked set pushes forward.
The identity holds before averaging and requires no independence. -/
theorem charge_sum {Ω : Type} [Fintype Ω] {b n : ℕ} (w : Ω → ℝ) (r : ℝ)
    (D E : Ω → Plan b n) (π : Ω → Equiv.Perm (Fin n)) :
    (∑ t, w t * ∑ i ∈ (E t).2.image (π t).symm, meanMissing r (D t) i) +
      missingCost w (fun t => (E t).1) (fun t => (D t).2.image (π t)) =
    ∑ t, w t * ∑ i, pairCharge r (D t) (E t) i (π t i) := by
  rw [missingCost, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  have pull : (E t).2.image (π t).symm = univ.filter (fun i => π t i ∈ (E t).2) := by
    ext i
    simp [Equiv.symm_apply_eq]
  rw [← mul_add, pull, sum_image (π t).injective.injOn]
  simp only [pairCharge, sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter]

end Noncomputability.Sampling
end

/- Noncomputability.DeletionCharge -/
section
/-! # Two restorations under the same adaptive rule -/

namespace Noncomputability.Sampling
open Control Finset
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

/-- The two plans may depend on the arrays. Only the final deletion
coins need to be fresh. Charge the description of both matched sets
separately in each restoration. -/
theorem deletion_charge {Ω : Type} [Fintype Ω] {b n : ℕ} (w : Ω → ℝ)
    (pos : ∀ t, 0 ≤ w t) (one : ∑ t, w t = 1) (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (z : Ω → Arrays b n) (D E : Ω → Plan b n)
    (rawD : ∀ t, markedRaw (D t)) (rawE : ∀ t, markedRaw (E t))
    (π : Rule b n) (K : ℝ) (h : Routes (law w z) π K) :
    deletionLoss w r z D E ≤
      r * (∑ t, w t * ∑ i, pairCharge r (D t) (E t) i (π (z t) i)) + 2*r*(K + 2*n) := by
  obtain ⟨nn,mass,_⟩ := mask_law n (1-r) (sub_nonneg.mpr hr1) (sub_le_self _ hr)
  have other := restore_first w pos one r hr hr1 z D E π K h
  have avg := sum_le_sum (s := univ) fun I _ => mul_le_mul_of_nonneg_left
    (restore_second w pos one r hr hr1 z D E π K h I) (nn I)
  refine (deletion_chain w pos one r hr hr1 z D E rawD rawE).trans
    ((add_le_add avg other).trans_eq ?_)
  let A := fun t => (E t).2.image (π (z t)).symm
  let c := fun I => missingCost w (fun t => surviving (D t) I) A
  have reduce : (∑ I, maskMass (1-r) I * (r * (c I + K + 2*n))) =
      r * ((∑ t, w t * ∑ i ∈ A t, meanMissing r (D t) i) + K + 2*n) := by
    rw [← mean_missing w r hr hr1 D rawD A]
    simp only [c, mul_add, sum_add_distrib, ← sum_mul, mass, one_mul,
      mul_left_comm (maskMass (1-r) _) r, ← mul_sum]
  rw [reduce, ← charge_sum w r D E (fun t => π (z t))]
  unfold A
  ring

end Noncomputability.Sampling
end

/- Noncomputability.PlanLaw -/
section
/-! # The joint law of the arrays and two independent plans -/

namespace Noncomputability.Sampling
open Control Finset

variable {I J : Type} [Fintype I] [Fintype J] {b N : ℕ}

/-- Drawing the two public plans preserves the law of the arrays. -/
theorem plan_law (q : Arrays b N → ℝ) (pos : ∀ z, 0 ≤ q z) (one : ∑ z, q z = 1)
    (v : I → ℝ) (w : J → ℝ) (pv : ∀ s, 0 ≤ v s) (ov : ∑ s, v s = 1)
    (pw : ∀ t, 0 ≤ w t) (ow : ∑ t, w t = 1) :
    (∀ t, 0 ≤ planLaw q v w t) ∧ (∑ t, planLaw q v w t) = 1 ∧
      law (planLaw q v w) Prod.fst = q := by
  have row (z) : (∑ t : I × J, planLaw q v w (z,t)) = q z := by
    simp only [Fintype.sum_prod_type, planLaw, ← mul_sum, ow, ov, mul_one]
  refine ⟨fun _ => mul_nonneg (pos _) (mul_nonneg (pv _) (pw _)), ?_, ?_⟩
  · rw [Fintype.sum_prod_type]
    simpa only [row] using one
  · funext z
    rw [law, Fintype.sum_prod_type, sum_eq_single_of_mem z (mem_univ z)]
    · simpa only [if_true] using row z
    · intro y _ hy
      simp [hy]

/-- Evaluate a weighted cost first over the plans at a fixed array pair. -/
theorem plan_average (q : Arrays b N → ℝ) (v : I → ℝ) (w : J → ℝ) (r : ℝ)
    (f : Arrays b N → I → J → ℝ) :
    r * (∑ t, planLaw q v w t * f t.1 t.2.1 t.2.2) =
      ∑ z, q z * (r * (∑ s, v s * ∑ t, w t * f z s t)) := by
  rw [Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [Fintype.sum_prod_type, mul_left_comm (q z) r]
  simp only [planLaw, mul_sum, mul_assoc]

end Noncomputability.Sampling
end

/- Noncomputability.PairCharge -/
section
/-! # Expected two-stage restoration cost for a fixed matching -/

namespace Noncomputability.Sampling
open Finset

variable {I J : Type} [Fintype I] [Fintype J] {b N k : ℕ}
    {v : I → ℝ} {w : J → ℝ} {D : I → Plan b N} {E : J → Plan b N}
    {τ : Fin N → Fin k} {x a p : ℝ}

/-- The first report is used after deletions, whereas the second report
is used after restoration. Independence separates the two expectations. -/
theorem pair_charge (plans : PublicPlans v w D E τ x a p) (i j : Fin N) :
    p^3 * (∑ s, v s * ∑ t, w t * pairCharge (p^3) (D s) (E t) i j) =
      (b : ℝ) * Repair.deletionCost x a p (Repair.rate p (τ i)) (Repair.rate p (τ j)) := by
  have first : (∑ s, v s * meanMissing (p^3) (D s) i) =
      b * (1-x) + (a * (((τ i).val + 1 : ℝ) / k)) * (p^3*b) := by
    rw [← plans.first_width i, ← plans.first_mark i, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    simp only [meanMissing, mul_add, mul_ite, ite_mul, mul_zero, zero_mul]
  have row (s : I) :
      v s * (∑ t, w t * pairCharge (p^3) (D s) (E t) i j) =
        (v s * meanMissing (p^3) (D s) i) * (p * (((τ j).val + 1 : ℝ) / k)) +
        (if i ∈ (D s).2 then v s else 0) * (b * (1-p)) := by
    rw [← plans.second_mark j, ← plans.second_width j]
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    by_cases hi : i ∈ (D s).2 <;> by_cases hj : j ∈ (E t).2 <;>
      simp [pairCharge, hi, hj] <;> ring
  simp_rw [row]
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, first, plans.first_mark]
  unfold Repair.deletionCost Repair.firstWidth Repair.rate
  ring

/-- Number the ports by their site and type. The matching may depend
on the arrays, which are held fixed in this average over public plans. -/
theorem total_charge {n : ℕ} (e : Repair.Port n (Fin k) ≃ Fin N)
    (plans : PublicPlans v w D E (fun i => (e.symm i).2) x a p)
    (π : Rule b N) (z : Arrays b N) :
    p^3 * (∑ s, v s * ∑ t, w t * ∑ i, pairCharge (p^3) (D s) (E t) i (π z i)) =
      (b : ℝ) * Repair.totalCost x a p (Repair.rate p) (typedRule e π z) := by
  calc
    _ = ∑ i, p^3 * (∑ s, v s * ∑ t, w t * pairCharge (p^3) (D s) (E t) i (π z i)) := by
      rw [← mul_sum]
      apply congrArg (p^3 * ·)
      simp only [mul_sum]
      conv_rhs => rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      rw [← e.sum_comp, Repair.totalCost, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [pair_charge plans, e.symm_apply_apply]
      rfl

end Noncomputability.Sampling
end

/- Noncomputability.PlanDeletion -/
section
/-! # The deletion penalty for independent public plans -/

namespace Noncomputability.Sampling
open Control Finset
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

/-- The same permutation occurs in the adaptive bound and the expected
mismatch penalty. No assumption on the distribution of that permutation
is needed. The number of sites in Repair is n+1. -/
theorem plan_deletion {I J : Type} [Fintype I] [Fintype J] {b N n k : ℕ}
    (q : Arrays b N → ℝ) (pos : ∀ z, 0 ≤ q z) (one : ∑ z, q z = 1)
    (e : Repair.Port n (Fin k) ≃ Fin N) {v : I → ℝ} {w : J → ℝ}
    {D : I → Plan b N} {E : J → Plan b N} {x a p : ℝ}
    (plans : PublicPlans v w D E (fun i => (e.symm i).2) x a p)
    (ha : 0 ≤ a) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (π : Rule b N) (K : ℝ) (h : Routes q π K) :
    planLoss q v w D E p ≤
      (n + 1 : ℝ) * b * Repair.Tdel x a p (Repair.rate (k := k) p) -
        (a * p ^ 7 * b / (2 * (k : ℝ) ^ 2)) * ∑ z, q z * Repair.mismatches (typedRule e π z) +
        2*p^3*(K + 2*N) := by
  obtain ⟨nn,mass,marg⟩ := plan_law q pos one v w plans.first_nn plans.first_one
    plans.second_nn plans.second_one
  have routes : Routes (law (planLaw q v w) Prod.fst) π K := marg.symm ▸ h
  have loss := deletion_charge (planLaw q v w) nn mass (p^3) (by positivity)
    (pow_le_one₀ hp hp1) Prod.fst (fun t => D t.2.1) (fun t => E t.2.2)
    (fun t => plans.first_raw _) (fun t => plans.second_raw _) π K routes
  refine loss.trans (add_le_add ?_ le_rfl)
  have avg := plan_average q v w (p^3)
    (fun z s t => ∑ i, pairCharge (p^3) (D s) (E t) i (π z i))
  refine avg.le.trans ?_
  simp only [total_charge e plans π]
  exact Repair.expected_cost_le x a p b ha hp (by positivity) q pos one (typedRule e π)

end Noncomputability.Sampling
end

/- Noncomputability.MarkMass -/
section
/-! # One-coordinate law of the marked draws -/

namespace Noncomputability.Sampling
open Switching Finset

/-- For statistics of the mode and mark, summing over the public hash
cancels the uniform normalization. -/
private theorem mark_average (b : ℕ) (θ a u t : ℝ) (f : Option Bool → Bool → ℝ) :
    (∑ d : MarkedDraw b, markMass θ a u t d * f d.1.1 d.2) =
      a*t * f (some true) true + (θ + a*(1-t)) * f (some true) false +
      u * f (some false) false + (1-θ-a-u) * f none false := by
  letI := hash_nonempty b
  have nz : (Fintype.card (Hash b) : ℝ) ≠ 0 := by positivity
  simp only [Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_bool,
    markMass, sum_const, card_univ, nsmul_eq_mul]
  field_simp
  ring

/-- Only the marked raw branch contributes to the deletion rate. The
missing width averages zero on raw words, b/2 on hashes and b on omissions. -/
theorem mark_mass (b : ℕ) (even : 2 ∣ b) (θ a u t : ℝ)
    (hθ : 0 ≤ θ) (ha : 0 ≤ a) (hu : 0 ≤ u) (total : θ+a+u ≤ 1)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    (∀ d : MarkedDraw b, 0 ≤ markMass θ a u t d) ∧
    (∑ d : MarkedDraw b, markMass θ a u t d) = 1 ∧
    (∑ d : MarkedDraw b, if isMarked d then markMass θ a u t d else 0) = a*t ∧
    (∑ d : MarkedDraw b, markMass θ a u t d * (missing b d.1 : ℝ)) =
      b * (1-(θ+a+u/2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨mode,_⟩,flag⟩
    have rest : 0 ≤ 1-θ-a-u := by linarith only [total]
    have raw := add_nonneg hθ (mul_nonneg ha (sub_nonneg.mpr ht1))
    have marked := mul_nonneg ha ht
    rcases mode with _ | ⟨_|_⟩ <;> cases flag <;> unfold markMass <;>
      refine div_nonneg ?_ (Nat.cast_nonneg _)
    · exact rest
    · exact le_rfl
    · exact hu
    · exact le_rfl
    · exact raw
    · exact marked
  · have avg := mark_average b θ a u t (fun _ _ => 1)
    simp only [mul_one] at avg
    rw [avg]
    ring
  · simpa [isMarked, mul_ite] using
      mark_average b θ a u t (fun mode flag => if (mode == some true) && flag then 1 else 0)
  · let width : Option Bool → Bool → ℝ := fun mode _ =>
      match mode with
      | none => b
      | some true => 0
      | some false => (↑(b - b/2 : ℕ) : ℝ)
    have eq (d : MarkedDraw b) : (missing b d.1 : ℝ) = width d.1.1 d.2 := by
      rcases d with ⟨⟨_|⟨_|_⟩,_⟩,_⟩ <;> simp [missing, width]
    simp_rw [eq]
    rw [mark_average]
    have half : 2 * ((b/2 : ℕ) : ℝ) = b := by exact_mod_cast Nat.mul_div_cancel' even
    simp only [width, Nat.cast_sub (Nat.div_le_self b 2)]
    linear_combination -u/2 * half

end Noncomputability.Sampling
end

/- Noncomputability.MarkLaw -/
section
/-! # Marked plans with type-dependent deletion rates -/

namespace Noncomputability.Sampling
open Finset

variable {N k : ℕ}

private theorem share_le_one (i : Fin k) : typeShare i ≤ 1 := by
  rw [typeShare, div_le_iff₀ (Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)), one_mul]
  exact_mod_cast Nat.succ_le_of_lt i.isLt

/-- The product law retains the appropriate mark rate and mean missing
width at each coordinate, even when the types differ across positions. -/
theorem mark_law (b : ℕ) (even : 2 ∣ b) (τ : Fin N → Fin k) (θ a u : ℝ)
    (hθ : 0 ≤ θ) (ha : 0 ≤ a) (hu : 0 ≤ u) (total : θ+a+u ≤ 1) :
    (∀ s : Marks b N, 0 ≤ markLaw τ θ a u s) ∧
    (∑ s : Marks b N, markLaw τ θ a u s) = 1 ∧
    (∀ s : Marks b N, markedRaw (markPlan s)) ∧
    (∀ i, (∑ s : Marks b N, if i ∈ (markPlan s).2 then markLaw τ θ a u s else 0) =
      a * typeShare (τ i)) ∧
    (∀ i, (∑ s : Marks b N, markLaw τ θ a u s * (missing b ((markPlan s).1 i) : ℝ)) =
      b * (1-(θ+a+u/2))) := by
  let f (i : Fin N) := markMass (b := b) θ a u (typeShare (τ i))
  have localLaw (i) := mark_mass b even θ a u (typeShare (τ i)) hθ ha hu total
    (by unfold typeShare; positivity) (share_le_one _)
  have one (i) : ∑ d, f i d = 1 := (localLaw i).2.1
  refine ⟨fun _ => prod_nonneg fun i _ => (localLaw i).1 _, product_mass f one, ?_, ?_, ?_⟩
  · intro s i hi
    have hit := (mem_filter.mp hi).2
    simp only [isMarked, Bool.and_eq_true, beq_iff_eq] at hit
    exact hit.1
  · intro i
    have eq := product_coordinate f one i (fun d => if isMarked d then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero] at eq
    simp only [markPlan, mem_filter, mem_univ, true_and]
    exact eq.trans (localLaw i).2.2.1
  · intro i
    exact (product_coordinate f one i (fun d => (missing b d.1 : ℝ))).trans (localLaw i).2.2.2

/-- The first array combines unmarked raw words, activations and hashes.
The second observes only raw words at the switching rate. -/
theorem independent_plans (b : ℕ) (even : 2 ∣ b) (τ : Fin N → Fin k) (θ a u : ℝ)
    (hθ : 0 ≤ θ) (ha : 0 ≤ a) (hu : 0 ≤ u) (total : θ+a+u ≤ 1)
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    PublicPlans (markLaw (b := b) τ θ a u) (markLaw τ 0 p 0)
      markPlan markPlan τ (θ+a+u/2) a p := by
  obtain ⟨pos, one, raw, mark, width⟩ := mark_law b even τ θ a u hθ ha hu total
  obtain ⟨pos', one', raw', mark', width'⟩ :=
    mark_law b even τ 0 p 0 le_rfl hp le_rfl (by simpa using hp1)
  refine ⟨pos, one, pos', one', raw, raw', mark, mark', width, ?_⟩
  simpa only [zero_add, zero_div, add_zero] using width'

end Noncomputability.Sampling
end

/- Noncomputability.TypedDeletion -/
section
/-! # Equation (9) for the classical readout experiment -/

namespace Noncomputability.Sampling
open Control Finset
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1100000

/-- At fixed assignment of types the loss is the typed baseline less
the mismatch penalty, up to the explicit restoration error. -/
theorem typed_deletion {b N n k : ℕ} (q : Arrays b N → ℝ) (pos : ∀ z, 0 ≤ q z)
    (one : ∑ z, q z = 1) (even : 2 ∣ b) (e : Repair.Port n (Fin k) ≃ Fin N)
    (θ a u p : ℝ) (hθ : 0 ≤ θ) (ha : 0 ≤ a) (hu : 0 ≤ u) (total : θ+a+u ≤ 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (π : Rule b N) (K : ℝ) (h : Routes q π K) :
    typedLoss q (fun i => (e.symm i).2) θ a u p ≤
      (n + 1 : ℝ) * b * Repair.Tdel (θ+a+u/2) a p (Repair.rate (k := k) p) -
        (a * p ^ 7 * b / (2 * (k : ℝ) ^ 2)) *
          (∑ z, q z * Repair.mismatches (typedRule e π z)) +
        2*p^3*(K + 2*N) := by
  have plans := independent_plans b even (fun i => (e.symm i).2) θ a u hθ ha hu total p hp hp1
  exact plan_deletion q pos one e plans ha hp hp1 π K h

/-- At the physical rates, the factor p³ from the deletion coins
reduces the matching error from order Ξ/p² to order pΞ. -/
theorem deletion_rate {b N n k : ℕ} (q : Arrays b N → ℝ) (pos : ∀ z, 0 ≤ q z)
    (one : ∑ z, q z = 1) (even : 2 ∣ b) (e : Repair.Port n (Fin k) ≃ Fin N)
    (p Ξ : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (π : Rule b N) :
    let a := p * (2:ℝ)^(-60 : ℤ)/5
    let c := 35607808 * (18*17090328+132) * 5 * (2:ℝ)^60
    Routes q π (c * Ξ / p^2) →
    typedLoss q (fun i => (e.symm i).2) (4/5) a a p ≤
      (n + 1 : ℝ) * b * Repair.Tdel (4/5+a+a/2) a p (Repair.rate (k := k) p) -
        (a * p ^ 7 * b / (2 * (k : ℝ) ^ 2)) *
          (∑ z, q z * Repair.mismatches (typedRule e π z)) +
        (2*c*p*Ξ + 4*N) := by
  intro a c h
  have ha : 0 ≤ a := by unfold a; positivity
  have total : 4/5 + a + a ≤ 1 := by unfold a; norm_num; linarith only [hp1]
  refine (typed_deletion q pos one even e (4/5) a a p (by norm_num) ha ha total hp.le hp1 π _ h).trans
    (add_le_add le_rfl ?_)
  have eq : 2*p^3*(c * Ξ / p^2) = 2*c*p*Ξ := by field_simp
  rw [mul_add,eq]
  have low := mul_le_mul_of_nonneg_right (pow_le_one₀ hp.le hp1 (n := 3))
    (Nat.cast_nonneg (α := ℝ) N)
  linarith only [low]

end Noncomputability.Sampling
end

/- Noncomputability.QuantumDeletion -/
section
/-! # A quantum loss bound from the joint measurement law -/

namespace Noncomputability.Sampling
open Control Finset
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

variable {b N k : ℕ} {B : Type} [Fintype B] [DecidableEq B]

/-- Apply local data processing at each fixed pair of survival masks.
The remaining systems can be arbitrarily correlated across ports. -/
theorem quantum_loss_le (q : Arrays b N → ℝ) (pos : ∀ z, 0 ≤ q z) (one : ∑ z, q z = 1)
    (even : 2 ∣ b) (τ : Fin N → Fin k) (θ a u p : ℝ)
    (hθ : 0 ≤ θ) (ha : 0 ≤ a) (hu : 0 ≤ u) (total : θ+a+u ≤ 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (ρ : Masks N → Masks N → QIT.State (Arrays b N × B))
    (Φ : Masks N → Masks N → QIT.Channel B (Survivors b N))
    (joint : MeasuresDeletion q τ θ a u p ρ Φ) :
    quantumLoss p ρ ≤ typedLoss q τ θ a u p := by
  let v := markLaw (b := b) τ θ a u
  let w := markLaw (b := b) τ 0 p 0
  have plans := independent_plans b even τ θ a u hθ ha hu total p hp hp1
  obtain ⟨nn,mass,_⟩ := plan_law q pos one v w plans.first_nn plans.first_one
    plans.second_nn plans.second_one
  have prob := (mask_law N (1-p^3) (sub_nonneg.mpr (pow_le_one₀ hp hp1))
    (sub_le_self _ (by positivity))).1
  refine sum_le_sum fun I _ => mul_le_mul_of_nonneg_left (sum_le_sum fun J _ =>
    mul_le_mul_of_nonneg_left ?_ (prob J)) (prob I)
  let D := fun t : Arrays b N × Marks b N × Marks b N => markPlan t.2.1
  let E := fun t : Arrays b N × Marks b N × Marks b N => markPlan t.2.2
  let Z := fun t => remaining (D t) (E t) I J t.1
  have step := readout_loss (planLaw q v w) (fun t => erased (D t) (E t) I J t.1)
    Z (ρ I J) (Φ I J) (joint I J)
  exact step.trans (erased_loss (planLaw q v w) nn mass Prod.fst D E I J Z)

/-- At the specified rates, a realizing measurement suffices for (9).
This theorem leaves construction of that measurement explicit. -/
theorem quantum_deletion {n : ℕ} (q : Arrays b N → ℝ) (pos : ∀ z, 0 ≤ q z)
    (one : ∑ z, q z = 1) (even : 2 ∣ b) (e : Repair.Port n (Fin k) ≃ Fin N)
    (p Ξ : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (π : Rule b N)
    (ρ : Masks N → Masks N → QIT.State (Arrays b N × B))
    (Φ : Masks N → Masks N → QIT.Channel B (Survivors b N)) :
    let a := p * (2:ℝ)^(-60 : ℤ)/5
    let c := 35607808 * (18*17090328+132) * 5 * (2:ℝ)^60
    MeasuresDeletion q (fun i => (e.symm i).2) (4/5) a a p ρ Φ →
    Routes q π (c * Ξ / p^2) →
    quantumLoss p ρ ≤
      (n + 1 : ℝ) * b * Repair.Tdel (4/5+a+a/2) a p (Repair.rate (k := k) p) -
        (a * p ^ 7 * b / (2 * (k : ℝ) ^ 2)) *
          (∑ z, q z * Repair.mismatches (typedRule e π z)) +
        (2*c*p*Ξ + 4*N) := by
  intro a c joint routes
  have ha : 0 ≤ a := by unfold a; positivity
  have total : 4/5 + a + a ≤ 1 := by unfold a; norm_num; linarith only [hp1]
  exact (quantum_loss_le q pos one even _ _ _ _ _ (by norm_num) ha ha total hp.le hp1
    ρ Φ joint).trans (deletion_rate q pos one even e p Ξ hp hp1 π routes)

end Noncomputability.Sampling
end

/- Noncomputability.FreshCount -/
section
/-! # Mean number of fresh symbols over flags and data -/

namespace Noncomputability.Sampling.Pivot.Test
open Control Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768

variable {D : Type} [Fintype D] {n b Δ m k : ℕ} (T : Test D b n Δ)
    {q κ : ℝ} (v : T.Valid q κ) (e : Repair.Port m (Fin k) ≃ Fin n)
    (U : Finset (Fin k)) (h : T.ExactChecks (representatives e U) q)
include v h

/-- The two nominations have joint probability q⁶ independently of
the arrays. The equality decision is evaluated on those same arrays. -/
theorem fresh_mean (γ : Fin k → ℝ) :
    (∑ t, T.w t * T.freshCount e U γ t) =
      q^6 * (∑ z, law T.base (fun d => (T.X d,T.Y d)) z * freshSymbols U γ (agrees e z)) := by
  let A (d : D) : Arrays b n := (T.X d,T.Y d)
  let F (z : Arrays b n) := freshSymbols U γ (agrees e z)
  have hitMass (i : Repair.Port m (Fin k)) (hi : i ∈ univ ×ˢ U) :
      (∑ w : Flags n, if e i ∈ checks (representatives e U) w then T.flagMass w else 0) =
        q^6 := by
    have hr : e i ∈ representatives e U := mem_image_of_mem e hi
    simpa only [empty_sdiff, prod_empty, mul_one] using T.check_miss v h (e i) hr ∅ ∅
  have atBase (d : D) :
      (∑ w : Flags n, T.flagMass w * T.freshCount e U γ (d,w)) = q^6 * F (A d) := by
    simp only [freshCount, F, A, freshSymbols, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    rw [← hitMass i hi, sum_mul]
    refine sum_congr rfl fun w _ => ?_
    by_cases hit : e i ∈ checks (representatives e U) w
    · simp only [if_pos hit]
    · simp only [if_neg hit, mul_zero, zero_mul]
  have push : (∑ d, T.base d * F (A d)) = ∑ z, law T.base A z * F z := by
    simp only [law, sum_mul, ite_mul, zero_mul]
    rw [sum_comm (s := (univ : Finset (Arrays b n)))]
    simp
  change _ = q^6 * (∑ z, law T.base A z * F z)
  rw [← push, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [mul_left_comm (q^6) (T.base d), ← atBase d, mul_sum]
  exact sum_congr rfl fun w _ =>
    mul_assoc (T.base d) (T.flagMass w) (T.freshCount e U γ (d,w))

end Noncomputability.Sampling.Pivot.Test
end

/- Noncomputability.FreshGain -/
section
/-! # Only the mean number of uniform words is needed -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

namespace Test
open scoped Kronecker
section
variable {D : Type} [Fintype D] {n b Δ m k : ℕ} (T : Test D b n Δ)
    (e : Repair.Port m (Fin k) ≃ Fin n) (U : Finset (Fin k))

/-- A label stored in a quantum register can select the uniform words.
The only distributional premise is its diagonal law after grouping the
labels that select the same set of registers. -/
theorem prepared {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (p : Noncomputability.Sampling.Nomination.Trial D n → Coins m k → ℝ) (ρ : QIT.State (A × B))
    (f : A → Finset (Slot m k))
    (weights : ∀ S, (∑ a, if f a = S then (ρ.marginalA.matrix a a).re else 0) =
      ∑ t, ∑ c, if T.liveSlots e U t c = S then p t c else 0) :
    Nonempty (T.Appends e U p ρ.marginalB
      (((QIT.Channel.prepare fun a => freshWords (f a) b).prod
        (QIT.Channel.idChannel B)).applyState ρ)) := by
  haveI : Nonempty B := ρ.marginalB.nonempty
  obtain ⟨E,before,prob,blocks⟩ := ReferencePurity.coarse_blocks ρ f
  refine ⟨⟨E,before,fun S => (prob S).trans (weights S),?_⟩⟩
  rw [prepare_blocks]
  have one (S : Finset (Slot m k)) :
      (E.probs S : ℝ) • ((freshWords S b).prod (E.states S)).matrix =
      ∑ a, if f a = S then (freshWords (f a) b).matrix ⊗ₖ
        ReferencePurity.block ρ.matrix a a else 0 := by
    change (E.probs S : ℝ) • ((freshWords S b).matrix ⊗ₖ (E.states S).matrix) = _
    rw [← Matrix.kronecker_smul,blocks]
    ext ⟨i,x⟩ ⟨j,y⟩ : 1
    simp only [Matrix.kroneckerMap_apply,Matrix.sum_apply,mul_sum]
    refine sum_congr rfl fun a _ => ?_
    by_cases h : f a = S <;> simp [h,Matrix.kroneckerMap_apply]
  simp_rw [one]
  rw [sum_comm]
  simp

end

theorem live_count {D : Type} [Fintype D] {n b Δ m k : ℕ} (T : Test D b n Δ)
    (e : Repair.Port m (Fin k) ≃ Fin n) (U : Finset (Fin k))
    (γ : Fin k → ℝ) (p : Noncomputability.Sampling.Nomination.Trial D n → Coins m k → ℝ) (coins : T.CoinLaw e U γ p)
    (t : Noncomputability.Sampling.Nomination.Trial D n) :
    (∑ c, p t c * ((T.liveSlots e U t c).card : ℝ)) =
      T.w t * T.freshCount e U γ t := by
  let J : Finset (Repair.Port m (Fin k)) := univ ×ˢ U
  let fire (i : Repair.Port m (Fin k)) := e i ∈ checks (representatives e U) t.2
  let same := agrees e (T.X t.1,T.Y t.1)
  have each (c : Coins m k) : ((T.liveSlots e U t c).card : ℝ) =
      ∑ i ∈ J, if fire i then
        (1 + if c i = true ∧ same i = false then (1:ℝ) else 0) else 0 := by
    rw [liveSlots,← sum_boole,sum_product]
    refine sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool]
    by_cases yes : fire i
    · simp only [fire] at yes
      simp [fire,same,yes,add_comm]
    · simp only [fire] at yes
      simp [fire,yes]
  simp_rw [each,mul_sum]
  rw [sum_comm,freshCount,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  by_cases yes : e i ∈ checks (representatives e U) t.2
  · cases eq : agrees e (T.X t.1,T.Y t.1) i
    · have success := coins.success t i hi yes
      simp only [fire,yes,if_true,same,eq,and_true,mul_add,mul_one,mul_ite,
        mul_zero,sum_add_distrib,coins.mass,success]
      simp
    · simp [fire,same,yes,eq,coins.mass]
  · simp [fire,yes]

variable {D : Type} [Fintype D] {n b Δ m k : ℕ} (T : Test D b n Δ)
    (e : Repair.Port m (Fin k) ≃ Fin n) (U : Finset (Fin k))
    (γ : Fin k → ℝ) (p : Noncomputability.Sampling.Nomination.Trial D n → Coins m k → ℝ) (coins : T.CoinLaw e U γ p)
include coins

/-- Entropy gained from the output strings while keeping only
the residual state and omitting the hidden selection. -/
theorem fresh_gain {q κ : ℝ} (v : T.Valid q κ)
    (h : T.ExactChecks (representatives e U) q)
    {B : Type} [Fintype B] [DecidableEq B]
    (ρ : QIT.State B) (ω : QIT.State (Strings m k b × B))
    (data : T.Appends e U p ρ ω) :
    b*q^6 * (∑ z, law T.base (fun d => (T.X d,T.Y d)) z * freshSymbols U γ (agrees e z)) ≤
      ω.vonNeumann - ρ.vonNeumann := by
  have gain := fresh_ensemble data.side (fun S => freshWords S b) ω data.after
  rw [data.before] at gain
  have count : (∑ S, (data.side.probs S : ℝ) * (S.card : ℝ)) =
      ∑ t, T.w t * T.freshCount e U γ t := by
    simp only [data.weights,sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_comm,← T.live_count e U γ p coins t]
    simp
  rw [T.fresh_mean v e U h γ] at count
  simp only [fresh_words_entropy,← mul_assoc,← sum_mul,count] at gain
  exact (le_of_eq (by ring)).trans gain

end Test

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.RepairChecks -/
section
/-! # Signed correction after type repair -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

open PermutationTest

variable {m k N : ℕ} (e : Repair.Port m (Fin k) ≃ Fin N) (U : Finset (Fin k))

variable (x y : Fin N → ℝ) (s t γ : Fin k → ℝ)
    (ax : ∀ i, x (e i) = s i.2) (ay : ∀ i, y (e i) = t i.2)
    (nx : ∀ i, 0 ≤ x i) (ny : ∀ i, 0 ≤ y i)
    (rate : ∀ a ∈ U, γ a = 1 - s a - t a)
    (bias : ∀ a ∈ U, 1/12 ≤ γ a ∧ γ a ≤ 1)
include ax ay nx ny rate bias

/-- Charge only positions with a changed image or preimage. On
every other position the signed correction is exact. -/
theorem repair_checks (π : Equiv.Perm (Fin N)) (σ : Fin k → Perm m)
    (fix : Repair.Repairs ((e.trans π).trans e.symm) σ)
    (E : Repair.Port m (Fin k) → Bool) :
    (∑ i ∈ representatives e U, checkCost π x y i) - freshSymbols U γ E ≤
      ((Repair.extra U E (Repair.fixed σ)).card : ℝ) -
        1/12 * (Repair.extra U (Repair.fixed σ) E).card +
        2 * Repair.mismatches ((e.trans π).trans e.symm) := by
  let τ := (e.trans π).trans e.symm
  let B := univ.filter fun i => Repair.typed σ i ≠ τ i ∨ (Repair.typed σ).symm i ≠ τ.symm i
  let A : Finset (Repair.Port m (Fin k)) := univ ×ˢ U
  let err (i : Repair.Port m (Fin k)) : ℝ := if i ∈ B then 1 else 0
  have charge : (∑ i ∈ A, err i) ≤ 2 * Repair.mismatches τ := by
    have h : (A.filter fun i => i ∈ B).card ≤ 2 * Repair.mismatches τ :=
      (card_le_card fun _ hi => (mem_filter.mp hi).2).trans fix.affected_le
    unfold err
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast h
  have cost (i) (hi : i ∈ A) :
      checkCost π x y (e i) ≤ 1 + γ i.2 * (1 - ((Repair.fixed σ i).toNat : ℝ)) + err i := by
    have hu := (mem_product.mp hi).2
    by_cases bad : i ∈ B
    · have unit : checkCost π x y (e i) ≤ 2 := by
        unfold checkCost
        split
        · norm_num
        · linarith only [ny (π (e i)),nx (π.symm (e i))]
      simp only [err,if_pos bad]
      cases Repair.fixed σ i <;> norm_num <;> linarith only [unit,(bias i.2 hu).1]
    have good : Repair.typed σ i = τ i ∧ (Repair.typed σ).symm i = τ.symm i := by
      simpa [B] using bad
    have a : π (e i) = e (Repair.typed σ i) := by
      rw [good.1]
      simp [τ]
    have c : π.symm (e i) = e ((Repair.typed σ).symm i) := by
      rw [good.2]
      simp [τ]
    have idiff : π (e i) = e i ↔ σ i.2 i.1 = i.1 := by
      rw [a,e.apply_eq_iff_eq]
      change ((σ i.2).symm i.1,i.2) = (i.1,i.2) ↔ _
      rw [Prod.mk.injEq,Equiv.symm_apply_eq]
      exact ⟨fun h => h.1.symm, fun h => ⟨h.symm,rfl⟩⟩
    rw [checkCost,if_congr idiff rfl rfl,show err i = 0 from if_neg bad,add_zero,Repair.fixed]
    by_cases fixed : σ i.2 i.1 = i.1
    · simp [fixed]
    · rw [if_neg fixed,c,a,ax,ay,rate _ hu]
      simp [Repair.typed,fixed]
      linarith
  rw [representatives,sum_image e.injective.injOn,freshSymbols,← sum_sub_distrib]
  refine le_trans ?_ (add_le_add (Repair.correction_le U E (Repair.fixed σ) γ bias) charge)
  rw [← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  linarith only [cost i hi]

/-- The correction in (15) in bits, allowing equality tests to
depend on the observed arrays. No independence of the matching is used. -/
theorem expected_correction {b : ℕ} (μ : Arrays b N → ℝ) (nn : ∀ z, 0 ≤ μ z)
    (π : Rule b N) (σ : Arrays b N → Fin k → Perm m)
    (fix : ∀ z, Repair.Repairs (typedRule e π z) (σ z))
    (K : ℝ) (positive : (∑ z, μ z *
      (((Repair.extra U (agrees e z) (Repair.fixed (σ z))).card : ℝ) * b)) ≤ 4*K)
    (q : ℝ) :
    (b:ℝ) * q^6 * (∑ z, μ z * ((∑ i ∈ representatives e U, checkCost (π z) x y i) -
        freshSymbols U γ (agrees e z))) ≤
      4*q^6*K - b*q^6/12 * (∑ z, μ z *
        (Repair.extra U (Repair.fixed (σ z)) (agrees e z)).card) +
      2*b*q^6 * (∑ z, μ z * Repair.mismatches (typedRule e π z)) := by
  have point (z) := repair_checks e U x y s t γ ax ay nx ny rate bias
    (π z) (σ z) (fix z) (agrees e z)
  have all := sum_le_sum (s := univ) fun z _ =>
    mul_le_mul_of_nonneg_left (point z) (nn z)
  refine le_trans (mul_le_mul_of_nonneg_left all (by positivity)) ?_
  let P z := ((Repair.extra U (agrees e z) (Repair.fixed (σ z))).card : ℝ)
  let F z := ((Repair.extra U (Repair.fixed (σ z)) (agrees e z)).card : ℝ)
  let M z := ((Repair.mismatches (typedRule e π z)) : ℝ)
  change b*q^6 * (∑ z, μ z * (P z - 1/12 * F z + 2 * M z)) ≤
    4*q^6*K - b*q^6/12 * (∑ z, μ z * F z) + 2*b*q^6 * (∑ z, μ z * M z)
  have pos : (∑ z, μ z * P z) * b ≤ 4*K := by
    rw [sum_mul]
    simpa only [mul_assoc] using positive
  simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,
    show ∀ u v : ℝ, u*(1/12*v) = 1/12*(u*v) from fun _ _ => mul_left_comm _ _ _,
    show ∀ u v : ℝ, u*(2*v) = 2*(u*v) from fun _ _ => mul_left_comm _ _ _,← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left pos (show 0 ≤ q^6 by positivity)]

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.CompareRead -/
section
/-! # Quantum and classical losses for the difference comparison (B3) -/

namespace Noncomputability.Sampling
open Control Finset

variable {Ω A D B I : Type} [Fintype Ω] [Fintype A] [DecidableEq A]
    [Fintype D] [DecidableEq D] [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I]

/-- The ordinary readout may include public flags and tables. The retained
difference need only be determined given this readout and the erased tuple. -/
theorem compare_read (w : Ω → ℝ) (pos : ∀ t, 0 ≤ w t) (one : ∑ t, w t = 1)
    (V : Ω → A) (W : Ω → D) (O : Ω → I)
    (fixed : ∀ s t, O s = O t → V s = V t → W s = W t)
    (ρ : QIT.State (A × (D × B))) (Φ : QIT.Channel (D × B) (D × I))
    (joint : (((QIT.Channel.idChannel A).prod Φ).applyState ρ).matrix =
      Matrix.diagonal (fun z => (law w (fun t => (V t,W t,O t)) z : ℂ))) :
    ρ.vonNeumann - ρ.marginalB.vonNeumann ≤ given w V O - given w W O := by
  rw [← QIT.State.conditionalEntropy_eq, given_factor w pos one V W O fixed,
    add_sub_cancel_left]
  exact readout_loss w V (fun t => (W t,O t)) ρ Φ joint

private theorem copied_entry (ρ : QIT.State (A × B)) (f : A → D)
    (σ : QIT.State (A × (D × B))) (copy : CopiesRead ρ f σ) (Φ : QIT.Channel B I)
    (a a' : A) (d d' : D) (x y : I) :
    (((QIT.Channel.idChannel A).prod ((QIT.Channel.idChannel D).prod Φ)).applyState σ).matrix
        (a,d,x) (a',d',y) =
      if f a = d ∧ f a' = d' then
        (((QIT.Channel.idChannel A).prod Φ).applyState ρ).matrix (a,x) (a',y) else 0 := by
  change QIT.MatrixMap.kron (QIT.Channel.idChannel A).map
    (QIT.MatrixMap.kron (QIT.Channel.idChannel D).map Φ.map) σ.matrix
    (a,d,x) (a',d',y) = if f a = d ∧ f a' = d' then
      QIT.MatrixMap.kron (QIT.Channel.idChannel A).map Φ.map ρ.matrix (a,x) (a',y) else 0
  simp only [QIT.MatrixMap.kron_idChannel_left_apply_slice]
  have entry : (fun i j => σ.matrix (a,d,i) (a',d',j)) =
      if f a = d ∧ f a' = d' then (fun i j => ρ.matrix (a,i) (a',j)) else
        (0 : Matrix B B ℂ) := by
    funext i j
    rw [copy a a' d d' i j]
    by_cases h : f a = d ∧ f a' = d' <;> simp [h]
  erw [QIT.MatrixMap.kron_idChannel_left_apply_slice, entry]
  by_cases h : f a = d ∧ f a' = d' <;> simp [h]

/-- The original measurement of the reference also realizes the joint law
with the appended difference. It acts as the identity on that register. -/
theorem lift_read (w : Ω → ℝ) (V : Ω → A) (O : Ω → I)
    (ρ : QIT.State (A × B)) (f : A → D) (σ : QIT.State (A × (D × B)))
    (copy : CopiesRead ρ f σ) (Φ : QIT.Channel B I)
    (joint : (((QIT.Channel.idChannel A).prod Φ).applyState ρ).matrix =
      Matrix.diagonal (fun z => (law w (fun t => (V t,O t)) z : ℂ))) :
    (((QIT.Channel.idChannel A).prod ((QIT.Channel.idChannel D).prod Φ)).applyState σ).matrix =
      Matrix.diagonal (fun z => (law w (fun t => (V t,f (V t),O t)) z : ℂ)) := by
  ext ⟨a,d,x⟩ ⟨a',d',y⟩ : 1
  rw [copied_entry ρ f σ copy Φ, joint]
  by_cases h : (a,d,x) = (a',d',y)
  · obtain ⟨rfl,rfl,rfl⟩ := (show a = a' ∧ d = d' ∧ x = y by simpa using h)
    simp only [Matrix.diagonal_apply_eq, and_self]
    by_cases hd : f a = d
    · rw [if_pos hd]
      congr 1
      refine sum_congr rfl fun t _ => ?_
      by_cases ht : V t = a <;> simp [ht, hd]
    · rw [if_neg hd]
      have null : law w (fun t => (V t,f (V t),O t)) (a,d,x) = 0 := by
        refine sum_eq_zero fun t _ => ?_
        by_cases ht : V t = a <;> simp [ht, hd]
      rw [null, Complex.ofReal_zero]
  · rw [Matrix.diagonal_apply_ne _ h]
    split
    · next hf =>
      refine Matrix.diagonal_apply_ne _ fun e => h ?_
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      rw [← hf.1, ← hf.2]
    · rfl

/-- Fixed comparison functions work for arbitrary pre-comparison states
whenever the ordinary measurement has the prescribed classical law. -/
theorem comparison_loss (w : Ω → ℝ) (pos : ∀ t, 0 ≤ w t) (one : ∑ t, w t = 1)
    (V : Ω → A) (O : Ω → I) (ρ : QIT.State (A × B)) (f : A → D) (Φ : QIT.Channel B I)
    (joint : (((QIT.Channel.idChannel A).prod Φ).applyState ρ).matrix =
      Matrix.diagonal (fun z => (law w (fun t => (V t,O t)) z : ℂ))) :
    ∃ σ : QIT.State (A × (D × B)), CopiesRead ρ f σ ∧ ComparedRead ρ f σ.marginalB ∧
      ρ.vonNeumann - σ.marginalB.vonNeumann = σ.conditionalEntropy ∧
      σ.conditionalEntropy ≤ given w V O - given w (f ∘ V) O := by
  obtain ⟨_, σ, _, same, copy⟩ := append_read ρ f
  refine ⟨σ, copy, compared_read ρ f σ copy, ?_, ?_⟩
  · rw [QIT.State.conditionalEntropy_eq, same]
  · rw [QIT.State.conditionalEntropy_eq]
    exact compare_read w pos one V (f ∘ V) O (fun _ _ _ e => congrArg f e) σ
      ((QIT.Channel.idChannel D).prod Φ) (lift_read w V O ρ f σ copy Φ joint)

/-- The bound applies to any implementation with the specified output
blocks. In particular its conclusion does not involve the auxiliary copy. -/
theorem compared_loss (w : Ω → ℝ) (pos : ∀ t, 0 ≤ w t) (one : ∑ t, w t = 1)
    (V : Ω → A) (O : Ω → I) (ρ : QIT.State (A × B)) (f : A → D) (Φ : QIT.Channel B I)
    (joint : (((QIT.Channel.idChannel A).prod Φ).applyState ρ).matrix =
      Matrix.diagonal (fun z => (law w (fun t => (V t,O t)) z : ℂ)))
    (τ : QIT.State (D × B)) (post : ComparedRead ρ f τ) :
    ρ.vonNeumann - τ.vonNeumann ≤ given w V O - given w (f ∘ V) O := by
  obtain ⟨σ, _, out, eq, bound⟩ := comparison_loss w pos one V O ρ f Φ joint
  have same : τ = σ.marginalB := by
    apply QIT.State.ext
    ext ⟨d,x⟩ ⟨d',y⟩ : 1
    exact (post d d' x y).trans (out d d' x y).symm
  rw [same, eq]
  exact bound

end Noncomputability.Sampling
end

/- Noncomputability.NominalLaw -/
section
/-! # The base law and independent tables after the nomination draws -/

namespace Noncomputability.Sampling.Nomination
open Control Finset

variable {D A H : Type} [Fintype D] {n : ℕ}

omit [Fintype D] in
private theorem row_mass (base : D → ℝ) (p r : Fin n → Port n → ℝ)
    (hp : ∀ i, ∑ x, p i x = 1) (hr : ∀ j, ∑ x, r j x = 1) (d : D) :
    (∑ z : (Fin n → Port n) × (Fin n → Port n), mass base p r (d,z)) = base d := by
  rw [Fintype.sum_prod_type]
  simp only [mass, ← mul_sum, product_mass r hr, product_mass p hp, mul_one]

/-- Both vectors of port choices can be averaged out at each base point. -/
theorem nominal_one (base : D → ℝ) (one : ∑ d, base d = 1) (p r : Fin n → Port n → ℝ)
    (hp : ∀ i, ∑ x, p i x = 1) (hr : ∀ j, ∑ x, r j x = 1) :
    ∑ t, mass base p r t = 1 := by
  rw [Fintype.sum_prod_type]
  simpa only [row_mass base p r hp hr] using one

/-- Every base observation, including a joint observation of the arrays
and the public tables, keeps its original law. -/
theorem nominal_law [DecidableEq A] (base : D → ℝ) (_one : ∑ d, base d = 1)
    (p r : Fin n → Port n → ℝ) (hp : ∀ i, ∑ x, p i x = 1) (hr : ∀ j, ∑ x, r j x = 1)
    (X : D → A) : law (mass base p r) (fun t => X t.1) = law base X := by
  funext a
  unfold law
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun d _ => ?_
  by_cases h : X d = a <;> simp [h, row_mass base p r hp hr]

private theorem xlog_product (x y : ℝ) :
    QIT.xlog2 (x*y) = x * QIT.xlog2 y + QIT.xlog2 x * y := by
  by_cases hx : x = 0
  · simp [hx, QIT.xlog2]
  by_cases hy : y = 0
  · simp [hy, QIT.xlog2]
  simp only [QIT.xlog2, if_neg hx, if_neg hy, if_neg (mul_ne_zero hx hy), QIT.log2,
    Real.log_mul hx hy]
  ring

/-- Independent public tables leave the entropy of the observed array unchanged. -/
theorem nominal_given [Fintype A] [DecidableEq A] [Fintype H] [DecidableEq H]
    (base : D → ℝ) (one : ∑ d, base d = 1) (p r : Fin n → Port n → ℝ)
    (hp : ∀ i, ∑ x, p i x = 1) (hr : ∀ j, ∑ x, r j x = 1) (X : D → A) (h : D → H)
    (indep : ∀ a y, law base (fun t => (h t,X t)) (y,a) = law base h y * law base X a) :
    given (mass base p r) (fun t => X t.1) (fun t => h t.1) = bits (law base X) := by
  have total {B : Type} [Fintype B] [DecidableEq B] (f : D → B) : ∑ y, law base f y = 1 := by
    unfold law
    rw [sum_comm]
    simpa using one
  rw [given, nominal_law base one p r hp hr (fun t => (h t,X t)), nominal_law base one p r hp hr h]
  unfold bits
  rw [Fintype.sum_prod_type]
  simp only [indep, xlog_product, sum_add_distrib, ← mul_sum, ← sum_mul, total, mul_one, one_mul]
  ring

end Noncomputability.Sampling.Nomination
end


