-- Prove2me | solution 1 for PopRAM.theorem_5
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-12T17:15:00.359078+00:00
-- url     : https://prove2.me/submissions/66824fd5-86e3-4db8-95a0-89873e5e00e5

import Definitions.hex_00.hex_81.Def_PopRAM_Reductions
import Mathlib
import Definitions.hex_e5.hex_a7.Def_PopRAM_SimProtocol

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
namespace PopRAM.Drift

theorem pairCard (n : ℕ) : Fintype.card (Pair n) = n * (n - 1) := by
  classical
  let s := (Finset.univ : Finset (Fin n)).offDiag
  let e : Pair n ≃ ↥s := Equiv.subtypeEquivRight fun p => by simp [s, Finset.mem_offDiag]
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.offDiag_card]
  simp [Nat.mul_sub]

private def splice {X : Type*} (k : ℕ) (p : (ℕ → X) × (ℕ → X)) (i : ℕ) : X :=
  if i < k then p.1 i else p.2 i

private lemma spliceMeas {X : Type*} [MeasurableSpace X] (k : ℕ) : Measurable (splice (X := X) k) := by
  apply measurable_pi_lambda; intro i
  by_cases h : i < k <;> simp [splice,h] <;> fun_prop

private lemma spliceLaw {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (k : ℕ) :
    let P := Measure.infinitePi (fun _ : ℕ => μ)
    (P.prod P).map (splice k) = P := by
  dsimp only
  apply Measure.eq_infinitePi
  intro s t ht
  classical
  let l := s.filter (· < k)
  let r := s.filter (fun i => ¬ i < k)
  have pre : splice k ⁻¹' Set.pi (s : Set ℕ) t = (Set.pi (l : Set ℕ) t) ×ˢ (Set.pi (r : Set ℕ) t) := by
    ext p; simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, l,r, Finset.mem_filter]
    constructor
    · intro h; exact ⟨fun i hi => by simpa [splice,hi.2] using h i hi.1,
                       fun i hi => by simpa [splice,hi.2] using h i hi.1⟩
    · rintro ⟨hl,hr⟩ i hi
      by_cases hk : i < k
      · simpa [splice,hk] using hl i ⟨hi,hk⟩
      · simpa [splice,hk] using hr i ⟨hi,hk⟩
  have hmeas := (measurableSet_pi s.countable_toSet).2 (Or.inl fun i _ => ht i)
  rw [Measure.map_apply (spliceMeas k) hmeas, pre, Measure.prod_prod,
      Measure.infinitePi_pi _ (fun i _ => ht i), Measure.infinitePi_pi _ (fun i _ => ht i)]
  exact Finset.prod_filter_mul_prod_filter_not s (· < k) _


private def tail {X : Type*} (ω : ℕ → X) (i : ℕ) := ω (i+1)
private def block {X : Type*} (E : Set X) (U : Set (ℕ → X)) : Set (ℕ → X) :=
  {ω | ω 0 ∈ E ∧ tail ω ∈ U}

private lemma blockMeas {X : Type*} [MeasurableSpace X] {E : Set X} {U : Set (ℕ → X)}
    (hE : MeasurableSet E) (hU : MeasurableSet U) : MeasurableSet (block E U) :=
  ((measurable_pi_apply 0) hE).inter ((show Measurable (tail (X := X)) by unfold tail; fun_prop) hU)

private lemma blockLaw {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {E : Set X} {U : Set (ℕ → X)} (hE : MeasurableSet E) (hU : MeasurableSet U) :
    let P := Measure.infinitePi (fun _ : ℕ => μ)
    P (block E U) = μ E * P U := by
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  have hpre : splice 1 ⁻¹' block E U =
      ((fun (ω : ℕ → X) => ω 0) ⁻¹' E) ×ˢ (tail ⁻¹' U) := by
    ext p
    have ht : tail (splice 1 p) = tail p.2 := by funext i; simp [tail,splice]
    change (splice 1 p 0 ∈ E ∧ tail (splice 1 p) ∈ U) ↔ _
    simp [ht,splice]
  have law := spliceLaw μ 1
  change P (block E U) = μ E * P U
  calc
    _ = ((P.prod P).map (splice 1)) (block E U) := by rw [law]
    _ = _ := by
      rw [Measure.map_apply (spliceMeas _) (blockMeas hE hU),hpre,Measure.prod_prod,
        ← Measure.map_apply (measurable_pi_apply 0) hE,
        ← Measure.map_apply (show Measurable (tail (X := X)) by unfold tail; fun_prop) hU]
      have htail : P.map tail = P := Measure.map_infinitePi_infinitePi_of_inj (by intro i j (h : i+1=j+1); omega)
      rw [htail, Measure.infinitePi_map_eval]

private theorem countTails (x : ℕ∞) : (x : ℝ≥0∞) = ∑' k : ℕ, (if (k : ℕ∞) < x then 1 else 0) := by
  classical
  induction x using WithTop.recTopCoe with
  | top =>
    change ENat.toENNReal ⊤ = ∑' k : ℕ, (if (k : ℕ∞) < ⊤ then 1 else 0)
    simp
  | coe m =>
    change ENat.toENNReal (m : ℕ∞) = ∑' k : ℕ, (if (k : ℕ∞) < (m : ℕ∞) then 1 else 0)
    simp only [ENat.toENNReal_coe, Nat.cast_lt]
    rw [tsum_eq_sum (s := Finset.range m)]
    · symm
      calc
        _ = ∑ _k ∈ Finset.range m, (1 : ℝ≥0∞) := Finset.sum_congr rfl fun k hk => if_pos (Finset.mem_range.mp hk)
        _ = _ := by simp
    · intro k hk; simp_all


variable {Q : Type} {n : ℕ} (δ : Q → Q → Q × Q) (c : Fin n → Q) (S : Set (Fin n → Q))

lemma tailHit (ω : ℕ → Pair n) (k : ℕ) : (k : ℕ∞) < hit δ c S ω ↔ ∀ i ≤ k, run δ c ω i ∉ S := by
  rw [← ENat.natCast_add_one_le_iff, hit]; simp only [le_iInf_iff]
  constructor
  · intro h i hik hi; have hb : k+1 ≤ i := by exact_mod_cast h i hi
    omega
  · intro h i hi; have hki : k+1 ≤ i := by by_contra! lt; exact h i (by omega) hi
    exact_mod_cast hki

lemma hitBy (ω : ℕ → Pair n) (k : ℕ) : hit δ c S ω ≤ k ↔ ∃ i ≤ k, run δ c ω i ∈ S := by
  rw [← not_lt, tailHit]; push Not; rfl


def event (t : ℕ) := {ω | run δ c ω t ∈ S}

private theorem unroll (ω : ℕ → Pair n) (t : ℕ) :
    run δ c ω (t+1) = run δ (step δ c (ω 0)) (tail ω) t := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg (fun x => step δ x (ω (t+1))) ih

private theorem decomp (t : ℕ) :
    event δ c S (t+1) = ⋃ p : Pair n, block {p} (event δ (step δ c p) S t) := by
  ext ω; simp [event,block,unroll]

theorem measurableEvent (t : ℕ) : MeasurableSet (event δ c S t) := by
  induction t generalizing c with
  | zero => by_cases h : c ∈ S <;> simp [event,run,h]
  | succ t ih => rw [decomp]; exact MeasurableSet.iUnion fun p => blockMeas MeasurableSet.of_discrete (ih _)

noncomputable def prob (t : ℕ) := (sched n).real (event δ c S t)
noncomputable def denom (n : ℕ) : ℝ := Fintype.card (Pair n)

theorem capacity (hn : 2 ≤ n) : denom n = (n : ℝ)*(n-1) := by
  rw [denom,pairCard,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ n)]; norm_num

theorem positive (hn : 2 ≤ n) : 0 < denom n := by
  rw [capacity hn]; have : (2:ℝ) ≤ n := by exact_mod_cast hn
  exact mul_pos (by linarith) (by linarith)

theorem probability (hn : 2 ≤ n) : IsProbabilityMeasure (sched n) := by rw [sched,dif_pos hn]; infer_instance

theorem next (hn : 2 ≤ n) (t : ℕ) :
    prob δ c S (t+1) ≤ (∑ p : Pair n, prob δ (step δ c p) S t) / denom n := by
  classical
  let μ := (pairPMF n hn).toMeasure
  let M := Measure.infinitePi (fun _ : ℕ => μ)
  have law : sched n = M := dif_pos hn
  have atom (p : Pair n) : μ.real {p} = (denom n)⁻¹ := by
    let : Nonempty (Pair n) := ⟨p⟩
    simp only [measureReal_def,μ,pairPMF,PMF.toMeasure_uniformOfFintype_apply _ MeasurableSet.of_discrete]
    simp [denom]
  unfold prob; rw [law,decomp,div_eq_inv_mul,Finset.mul_sum]
  apply (measureReal_iUnion_fintype_le _).trans; apply Finset.sum_le_sum
  intro p _
  have eq : M.real (block {p} (event δ (step δ c p) S t)) = μ.real {p} * M.real (event δ (step δ c p) S t) := by
    simp only [measureReal_def,show M (block {p} (event δ (step δ c p) S t)) = _ from
      blockLaw μ MeasurableSet.of_discrete (measurableEvent ..),ENNReal.toReal_mul]; rfl
  rw [eq,atom]

end PopRAM.Drift

set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
namespace PopRAM.Drift

variable {Q : Type} {n : ℕ} {δ : Q → Q → Q × Q} {c : Fin n → Q} {S : Set (Fin n → Q)}
  {I : (Fin n → Q) → Prop} {V : (Fin n → Q) → ℝ}

theorem runInvariant (closed : ∀ c, I c → ∀ p, I (step δ c p)) (hc : I c) (ω : ℕ → Pair n) (t) :
    I (run δ c ω t) := by
  induction t with
  | zero => exact hc
  | succ t ih => exact closed _ ih _

theorem fixedTime (hn : 2 ≤ n) (closed : ∀ c, I c → ∀ p, I (step δ c p)) (hc : I c)
    (pos : ∀ c, I c → 0 ≤ V c) (high : ∀ c, I c → c ∈ S → 1 ≤ V c) (r : ℝ)
    (drift : ∀ c, I c → (∑ p : Pair n, V (step δ c p)) ≤ denom n * ((1+r) * V c)) (t : ℕ) :
    prob δ c S t ≤ Real.exp (t * r) * V c := by
  classical
  have inst := probability hn
  induction t generalizing c with
  | zero =>
    by_cases h : c ∈ S
    · simpa [prob,event,run,h] using high c hc h
    · simpa [prob,event,run,h] using pos c hc
  | succ t ih =>
    apply (next δ c S hn t).trans
    apply (div_le_iff₀ (positive hn)).mpr
    calc
      _ ≤ ∑ p : Pair n, Real.exp (t*r) * V (step δ c p) := Finset.sum_le_sum fun p _ => ih (closed c hc p)
      _ ≤ Real.exp (t*r) * (denom n * ((1+r) * V c)) := by
        rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (drift c hc) (Real.exp_pos _).le
      _ ≤ Real.exp (t*r) * (denom n * (Real.exp r * V c)) := by
        have := pos c hc; have := positive hn
        gcongr; simpa [add_comm] using Real.add_one_le_exp r
      _ = _ := by rw [Nat.cast_succ,add_mul,one_mul,Real.exp_add]; ring

open scoped Classical in
theorem expected (hn : 2 ≤ n) (closed : ∀ c, I c → ∀ p, I (step δ c p)) (hc : I c)
    (pos : ∀ c, I c → 0 ≤ V c)
    (drift : ∀ c, I c → (∑ p : Pair n, V (step δ c p)) ≤ denom n * (V c - if c ∈ S then 0 else 1)) :
    sched n {ω | hit δ c S ω = ⊤} = 0 ∧ ∫⁻ ω, (hit δ c S ω : ℝ≥0∞) ∂sched n ≤ ENNReal.ofReal (V c) := by
  classical
  have inst := probability hn
  have partialBound (t : ℕ) (c : Fin n → Q) (hc : I c) : (∑ k ∈ Finset.range t, prob δ c Sᶜ k) ≤ V c := by
    induction t generalizing c with
    | zero => simpa using pos c hc
    | succ t ih =>
      rw [Finset.sum_range_succ']
      have init : prob δ c Sᶜ 0 = if c ∈ S then 0 else 1 := by by_cases h : c ∈ S <;> simp [prob,event,run,h]
      rw [init,←le_sub_iff_add_le]
      calc
        _ ≤ ∑ k ∈ Finset.range t, (∑ p : Pair n, prob δ (step δ c p) Sᶜ k) / denom n :=
          Finset.sum_le_sum fun k _ => next δ c Sᶜ hn k
        _ ≤ _ := by
          rw [←Finset.sum_div,Finset.sum_comm,div_le_iff₀ (positive hn),mul_comm _ (denom n)]
          exact (Finset.sum_le_sum fun p _ => ih _ (closed c hc p)).trans (drift c hc)
  have bound : (∑' k, sched n (event δ c Sᶜ k)) ≤ ENNReal.ofReal (V c) := by
    apply ENNReal.tsum_le_of_sum_range_le; intro m
    have a := ENNReal.ofReal_le_ofReal (partialBound m c hc)
    unfold prob at a
    rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => measureReal_nonneg)] at a
    simpa only [prob,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using a
  constructor
  · let never := {ω | hit δ c S ω = ⊤}
    have le : (∑' _k : ℕ, sched n never) ≤ ENNReal.ofReal (V c) := by
      apply le_trans _ bound; apply ENNReal.tsum_le_tsum; intro k; apply measure_mono
      intro ω h; exact (tailHit δ c S ω k).mp (by rw [show hit δ c S ω = ⊤ from h]; simp) k le_rfl
    by_contra ne
    rw [ENNReal.tsum_const_eq_top_of_ne_zero ne] at le
    exact ENNReal.ofReal_ne_top (top_le_iff.mp le)
  · have hm := measurableEvent δ c Sᶜ
    calc
      _ ≤ ∫⁻ ω, ∑' k, (event δ c Sᶜ k).indicator (1 : (ℕ → Pair n) → ℝ≥0∞) ω ∂sched n := by
        apply lintegral_mono; intro ω; dsimp only; rw [countTails]; apply ENNReal.tsum_le_tsum; intro k
        split
        · rename_i h; rw [Set.indicator_of_mem (show ω ∈ event δ c Sᶜ k from (tailHit δ c S ω k).mp h k le_rfl)]; rfl
        · exact bot_le
      _ ≤ _ := by
        rw [lintegral_tsum (f := fun k => (event δ c Sᶜ k).indicator (1 : (ℕ → Pair n) → ℝ≥0∞))
          (fun k => (measurable_const.indicator (hm k)).aemeasurable)]
        simp only [lintegral_indicator_one (hm _)]; exact bound

end PopRAM.Drift

set_option autoImplicit false
namespace PopRAM.Drift
variable {n : ℕ} {Q : Type}

theorem effects {R : Type} [AddCommMonoid R] (δ : Q → Q → Q × Q) (c : Fin n → Q) (p : Pair n) (f : Q → R) :
    (∑ a, f (step δ c p a)) + (f (c p.1.1) + f (c p.1.2)) =
    (∑ a, f (c a)) + (f (δ (c p.1.1) (c p.1.2)).1 + f (δ (c p.1.1) (c p.1.2)).2) := by
  classical
  obtain ⟨⟨i,j⟩,hne⟩ := p
  change i ≠ j at hne
  let u (a : Fin n) := f (c a)
  let v (a : Fin n) := f (step δ c ⟨(i,j),hne⟩ a)
  have splitF (w : Fin n → R) : ∑ a, w a = (∑ a ∈ (Finset.univ.erase i).erase j, w a) + w j + w i := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hne.symm,Finset.mem_univ _⟩),
        Finset.sum_erase_add _ _ (Finset.mem_univ _)]
  have eq : ∑ a ∈ (Finset.univ.erase i).erase j, v a = ∑ a ∈ (Finset.univ.erase i).erase j, u a := by
    apply Finset.sum_congr rfl; intro a ha
    have hj := (Finset.mem_erase.mp ha).1
    have hi := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
    simp [u,v,step,hi,hj]
  change (∑ a, v a) + _ = (∑ a, u a) + _
  rw [splitF v,splitF u,eq]; simp [v,u,step,hne.symm]; ac_rfl

theorem changeCount (δ : Q → Q → Q × Q) (c : Fin n → Q) (p : Pair n) (A : Q → Prop) [DecidablePred A] :
    countIn (step δ c p) A + ((if A (c p.1.1) then 1 else 0) + (if A (c p.1.2) then 1 else 0)) =
    countIn c A + ((if A (δ (c p.1.1) (c p.1.2)).1 then 1 else 0) + (if A (δ (c p.1.1) (c p.1.2)).2 then 1 else 0)) := by
  simpa only [countIn,Finset.card_filter] using effects δ c p (fun x => if A x then 1 else (0 : ℕ))

theorem rectangle (A B : Finset (Fin n)) (disj : ∀ x ∈ A, x ∉ B) (weight : Fin n → ℝ) :
    (∑ p : Pair n, if p.1.1 ∈ A ∧ p.1.2 ∈ B then weight p.1.1 else 0) =
      (B.card : ℝ) * ∑ x ∈ A, weight x := by
  classical
  rw [← Finset.sum_filter]
  calc
    _ = ∑ z ∈ A ×ˢ B, weight z.1 := by
      apply Finset.sum_bij (fun p _ => p.val)
      · intro p hp; simpa using (Finset.mem_filter.mp hp).2
      · intro p _ q _ h; exact Subtype.ext h
      · rintro ⟨i,j⟩ h; obtain ⟨hi,hj⟩ := Finset.mem_product.mp h
        have ne : i ≠ j := by intro e; subst j; exact disj i hi hj
        exact ⟨⟨(i,j),ne⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,hj⟩,rfl⟩
      · intro _ _; rfl
    _ = _ := by rw [Finset.sum_product,Finset.mul_sum]; simp

theorem pairs (A B : Finset (Fin n)) (disj : ∀ x ∈ A, x ∉ B) (a : ℝ) :
    (∑ p : Pair n, if p.1.1 ∈ A ∧ p.1.2 ∈ B then a else 0) = (A.card : ℝ) * B.card * a := by
  rw [rectangle A B disj (fun _ => a),Finset.sum_const,nsmul_eq_mul]; ring

theorem duelPairs (A : Finset (Fin n)) (a : ℝ) :
    (∑ p : Pair n, if p.1.1 ∈ A ∧ p.1.2 ∈ A then a else 0) = ((A.card*(A.card-1) : ℕ) : ℝ) * a := by
  classical
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  have eq : (Finset.univ.filter (fun p : Pair n => p.1.1 ∈ A ∧ p.1.2 ∈ A)).card = A.offDiag.card := by
    apply Finset.card_bij (fun p _ => p.val)
    · intro p hp; obtain ⟨x,y⟩ := (Finset.mem_filter.mp hp).2; exact Finset.mem_offDiag.mpr ⟨x,y,p.property⟩
    · intro p _ q _ h; exact Subtype.ext h
    · rintro ⟨i,j⟩ h; obtain ⟨hi,hj,ne⟩ := Finset.mem_offDiag.mp h
      exact ⟨⟨(i,j),ne⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,hj⟩,rfl⟩
  rw [eq,Finset.offDiag_card]; simp [Nat.mul_sub]

end PopRAM.Drift

set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
namespace PopRAM.Slow
open Drift
variable {Q : Type} {n : ℕ} {δ : Q → Q → Q × Q} {S : Set (Fin n → Q)} {c : Fin n → Q} {k : ℕ}

/-- Count genuine changes only. A finite certificate controls every enabled choice. -/
inductive Work (δ : Q → Q → Q × Q) (S : Set (Fin n → Q)) : ℕ → (Fin n → Q) → Prop
  | done {k : ℕ} {c : Fin n → Q} : c ∈ S → Work δ S k c
  | next {k : ℕ} {c : Fin n → Q} : (∃ p, step δ c p ≠ c) → (∀ p, step δ c p ≠ c → Work δ S k (step δ c p)) → Work δ S (k+1) c

theorem Work.weaken (w : Work δ S k c) {l} (le : k ≤ l) : Work δ S l c := by
  induction w generalizing l with
  | done h => exact .done h
  | next e _ ih =>
    cases l with
    | zero => omega
    | succ l => exact .next e fun p hp => ih p hp (by omega)

def Ready (δ : Q → Q → Q × Q) (S : Set (Fin n → Q)) (c : Fin n → Q) := ∃ k, Work δ S k c

noncomputable def rank (δ : Q → Q → Q × Q) (S : Set (Fin n → Q)) (c : Fin n → Q) : ℕ := by
  classical
  exact if h : Ready δ S c then Nat.find (show ∃ k, Work δ S k c from h) else 0

theorem Work.bound (w : Work δ S k c) : rank δ S c ≤ k := by
  classical
  have r : Ready δ S c := ⟨k,w⟩
  rw [rank,dif_pos r]; exact Nat.find_min' _ w

theorem Ready.cert (r : Ready δ S c) : Work δ S (rank δ S c) c := by
  classical
  rw [rank,dif_pos r]; exact Nat.find_spec (show ∃ j, Work δ S j c from r)

private theorem advance (r : Ready δ S c) (bad : c ∉ S) :
    (∃ p, step δ c p ≠ c) ∧ ∀ p, step δ c p ≠ c → Ready δ S (step δ c p) ∧ rank δ S (step δ c p) < rank δ S c := by
  generalize e : rank δ S c = i
  have w := r.cert; rw [e] at w
  cases w with
  | done h => contradiction
  | next ex down => exact ⟨ex,fun p hp => ⟨⟨_,down p hp⟩,Nat.lt_succ_of_le (down p hp).bound⟩⟩

theorem Work.time (w : Work δ S k c) (hn : 2 ≤ n) (fixed : ∀ z ∈ S, ∀ p, step δ z p = z) :
    sched n {ω | hit δ c S ω = ⊤} = 0 ∧
      ∫⁻ ω, (hit δ c S ω : ℝ≥0∞) ∂sched n ≤ ((n*n*k : ℕ) : ℝ≥0∞) := by
  classical
  let V (z : Fin n → Q) := denom n * rank δ S z
  have dp := positive hn
  have closed (z) (hz : Ready δ S z) (p) : Ready δ S (step δ z p) := by
    by_cases e : step δ z p = z
    · rwa [e]
    · exact ((advance hz (fun h => e (fixed z h p))).2 p e).1
  have drop (z) (hz : Ready δ S z) :
      (∑ p, V (step δ z p)) ≤ denom n * (V z - if z ∈ S then 0 else 1) := by
    by_cases h : z ∈ S
    · simp [fixed z h,h,denom]
    rw [if_neg h,mul_sub,mul_one,le_sub_iff_add_le]
    obtain ⟨⟨q,hq⟩,all⟩ := advance hz h
    have cmp (p) : V (step δ z p) + (if p = q then denom n else 0) ≤ V z := by
      unfold V
      by_cases e : step δ z p = z
      · rw [if_neg (show p ≠ q from by rintro rfl; contradiction),e,add_zero]
      have lt : (rank δ S (step δ z p):ℝ)+1 ≤ rank δ S z := by exact_mod_cast (all p e).2
      have u := mul_le_mul_of_nonneg_left lt dp.le
      rw [mul_add,mul_one] at u; split <;> linarith
    have summed := Finset.sum_le_sum (s := Finset.univ) (fun p _ => cmp p)
    simpa only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,denom] using summed
  obtain ⟨ok,t⟩ := expected hn closed (show Ready δ S c from ⟨k,w⟩) (V := V) (fun _ _ => by unfold V; positivity) drop
  refine ⟨ok,t.trans ?_⟩
  have cap : V c ≤ ((n*n*k:ℕ):ℝ) := by
    unfold V; rw [capacity hn]; push_cast; gcongr
    · linarith
    · exact w.bound
  simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal cap

end PopRAM.Slow

set_option autoImplicit false
namespace PopRAM.Slow
open Finset

/-- A power of two, or an initial segment of the binary expansion of n. -/
def coins (n : ℕ) : Finset ℕ :=
  let I := range (Nat.log 2 n + 1)
  insert 0 (I.image (fun i => 2^i) ∪ I.image (fun i => n/2^i * 2^i))

theorem cardCoins (n : ℕ) : (coins n).card ≤ 2*(Nat.log 2 n+1)+1 := by
  unfold coins; dsimp only
  apply (card_insert_le _ _).trans
  rw [two_mul]; gcongr
  exact (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans (card_range _).le) (card_image_le.trans (card_range _).le))

theorem unitCoin (n : ℕ) : 1 ∈ coins n := by
  apply mem_insert_of_mem; apply mem_union_left; exact mem_image.mpr ⟨0,mem_range.mpr (by omega),by simp⟩

theorem topCoin (n : ℕ) : n ∈ coins n := by
  apply mem_insert_of_mem; apply mem_union_right; exact mem_image.mpr ⟨0,mem_range.mpr (by omega),by simp⟩

variable {n x y : ℕ}

private theorem powerCoin {i} (le : 2^i ≤ n) : 2^i ∈ coins n := by
  apply mem_insert_of_mem; apply mem_union_left
  exact mem_image.mpr ⟨i,mem_range.mpr (Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) le)),rfl⟩

private theorem shape (h : x ∈ coins n) (pos : 0 < x) :
    (∃ i : ℕ, x = 2^i) ∨ ∃ i : ℕ, 2^i ∣ x ∧ n < x+2^i := by
  simp only [coins,mem_insert,mem_union,mem_image] at h
  rcases h with e|⟨i,_,e⟩|⟨i,_,e⟩
  · omega
  · exact .inl ⟨i,e.symm⟩
  · subst x; refine .inr ⟨i,dvd_mul_left _ _,?_⟩
    rw [←Nat.succ_mul]; exact (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)

private theorem powerBelow (h : x ∈ coins n) (pos : 0 < x) (low : x+x ≤ n) : ∃ i : ℕ, x = 2^i := by
  rcases shape h pos with p|⟨i,d,lt⟩
  · exact p
  · have := Nat.le_of_dvd pos d; omega

private theorem multiple (h : x ∈ coins n) (le : 2^y ≤ x) (bound : x+2^y ≤ n) : 2^y ∣ x := by
  rcases shape h (lt_of_lt_of_le (by positivity) le) with ⟨i,e⟩|⟨i,d,lt⟩
  · subst x; exact pow_dvd_pow _ ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp le)
  · have li : 2^y ≤ 2^i := by omega
    exact (pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp li)).trans d

private theorem largeCoin (le : x ≤ n) (d : 2^y ∣ x) (pos : 0 < x) (lt : n < x+2^y) : x ∈ coins n := by
  have hp : 0 < 2^y := by positivity
  have iy := Nat.le_log_of_pow_le (by decide : 1 < 2) ((Nat.le_of_dvd pos d).trans le)
  apply mem_insert_of_mem; apply mem_union_right
  refine mem_image.mpr ⟨y,mem_range.mpr (Nat.lt_succ_of_le iy),?_⟩
  have eq : n/2^y = x/2^y := by
    apply le_antisymm _ (Nat.div_le_div_right le)
    apply Nat.le_of_lt_succ; rw [Nat.div_lt_iff_lt_mul hp,Nat.succ_mul,Nat.div_mul_cancel d]; exact lt
  rw [eq,Nat.div_mul_cancel d]

private theorem distinctLow {s : Finset (Fin n)} (f : Fin n → ℕ) (k : ℕ)
    (powers : ∀ b ∈ s, ∃ i : ℕ, f b = 2^i) (lt : ∀ b ∈ s, f b < 2^k)
    (inj : Set.InjOn f s) : (∑ b ∈ s, f b) < 2^k := by
  have sub : s.image f ⊆ (range k).image (fun i => 2^i) := by
    intro v hv; obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
    obtain ⟨i,e⟩ := powers b hb; have l := lt b hb; rw [e] at l
    exact mem_image.mpr ⟨i,mem_range.mpr ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp l),e.symm⟩
  have sum (m : ℕ) : (∑ i ∈ range m, 2^i) + 1 = 2^m := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ,pow_succ]; omega
  have h := sum_le_sum_of_subset (f := fun i => i) sub
  rw [sum_image inj,sum_image (by intro i _ j _ e; exact Nat.pow_right_injective (by decide : 1 < 2) e)] at h
  have := sum k; omega

/-- Any partition of n into at least two positive coins admits another merge. -/
theorem combine (f : Fin n → ℕ) (leg : ∀ b, f b ∈ coins n) (total : ∑ b, f b = n)
    (nonfinal : ∀ b, f b < n) (hn : 2 ≤ n) :
    ∃ a b, a ≠ b ∧ 0 < f a ∧ 0 < f b ∧ f a + f b ∈ coins n := by
  classical
  haveI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have pair (a b) (ne : a ≠ b) : f a + f b ≤ n := by
    have h := sum_le_sum_of_subset (f := f) (subset_univ ({a,b} : Finset (Fin n)))
    simpa [ne,total] using h
  obtain ⟨a,_,top⟩ := exists_max_image univ f univ_nonempty
  let s := (univ.erase a).filter (fun b => 0 < f b)
  have rem : ∑ b ∈ s, f b = n-f a := by
    have e := sum_erase_add _ f (mem_univ a); rw [total] at e
    have trim : (∑ b ∈ s, f b) = ∑ b ∈ univ.erase a, f b := by
      apply sum_subset (filter_subset _ _); intro b h hb; simp [s,h] at hb; omega
    omega
  have ex : s.Nonempty := by
    by_contra! empty; rw [empty,sum_empty] at rem; have := nonfinal a; omega
  have props (i) (hi : i ∈ s) : i ≠ a ∧ 0 < f i ∧ ∃ j : ℕ, f i = 2^j := by
    have h := mem_filter.mp hi; have ne := (mem_erase.mp h.1).1
    exact ⟨ne,h.2,powerBelow (leg i) h.2 ((Nat.add_le_add_left (top i (mem_univ _)) _).trans (pair i a ne))⟩
  by_cases inj : Set.InjOn f s
  · obtain ⟨b,hb,greatest⟩ := exists_max_image s f ex
    obtain ⟨ne,pos,i,pow⟩ := props b hb
    have bound := pair a b ne.symm
    have high := top b (mem_univ _)
    refine ⟨a,b,ne.symm,by omega,pos,?_⟩
    have small := distinctLow (s := s) f (i+1) (fun j hj => (props j hj).2.2) (by
      intro j hj; have := greatest j hj; rw [pow_succ]; omega) inj
    rw [pow_succ] at small
    rw [pow] at bound high ⊢
    exact largeCoin bound (dvd_add (multiple (leg a) high bound) (dvd_refl _)) (by omega) (by omega)
  · unfold Set.InjOn at inj; push Not at inj
    obtain ⟨i,hi,j,hj,eq,ne⟩ := inj
    obtain ⟨_,pos,k,pow⟩ := props i hi
    refine ⟨i,j,ne,pos,by omega,?_⟩
    have e : f i + f j = 2^(k+1) := by rw [pow_succ]; omega
    have le := pair i j ne; rw [e] at le ⊢; exact powerCoin le

end PopRAM.Slow

set_option autoImplicit false
namespace PopRAM.Slow
open Finset
variable {n : ℕ} {Q : Type} {δ : Q → Q → Q × Q} {S : Set (Fin n → Q)}

theorem frozen (z : Fin n → Q) (p : Pair n) (eq : δ (z p.val.1) (z p.val.2) = (z p.val.1,z p.val.2)) :
    step δ z p = z := by
  funext i; simp only [step,eq]; split_ifs <;> subst_vars <;> rfl

def merge (n x y : ℕ) : Prop := 0 < x ∧ 0 < y ∧ x+y ∈ coins n
instance (n x y : ℕ) : Decidable (merge n x y) := by unfold merge; infer_instance

/-- The sites retain their original labels. Only the ticket values move. -/
structure Election (δ : Q → Q → Q × Q) (ticket : Fin n → ℕ → Q) : Prop where
  zero : ∀ i x, x ∈ coins n → 0 < x → x < n → ticket i x ≠ ticket i 0
  rule : ∀ i j x y, x ∈ coins n → y ∈ coins n → x < n → y < n →
    δ (ticket i x) (ticket j y) = if merge n x y then (ticket i (x+y),ticket j 0) else (ticket i x,ticket j y)

variable {ticket : Fin n → ℕ → Q}

def joined (f : Fin n → ℕ) (p : Pair n) (i : Fin n) :=
  if i = p.val.1 then f p.val.1 + f p.val.2 else if i = p.val.2 then 0 else f i

def pieces (f : Fin n → ℕ) := ∑ b, if 0 < f b then 1 else 0

private theorem joinSums (f : Fin n → ℕ) (p : Pair n) (ok : merge n (f p.val.1) (f p.val.2)) :
    (∑ i, joined f p i) = ∑ i, f i ∧ pieces (joined f p) + 1 = pieces f := by
  let put := fun (x y : ℕ) => (x+y,0)
  have e : joined f p = step put f p := rfl
  rw [e]
  have mass := Drift.effects put f p id
  have act := Drift.effects put f p (fun i => if 0 < i then 1 else 0)
  have pos := ok.1; have pos' := ok.2.1
  simp only [put,id_eq,if_pos pos,if_pos pos',if_pos (show 0 < f p.val.1+f p.val.2 by omega),
    lt_self_iff_false,↓reduceIte] at mass act
  unfold pieces put; constructor <;> omega

private theorem Election.fire (h : Election δ ticket) (f : Fin n → ℕ) (ok : ∀ b, f b ∈ coins n)
    (lt : ∀ b, f b < n) (p : Pair n) (en : merge n (f p.val.1) (f p.val.2)) :
    step δ (fun i => ticket i (f i)) p = (fun i => ticket i (joined f p i)) := by
  funext i; rw [step,h.rule _ _ _ _ (ok _) (ok _) (lt _) (lt _),if_pos en]
  unfold joined; split_ifs <;> subst_vars <;> rfl

private theorem Election.collect (h : Election δ ticket) (hn : 2 ≤ n) (k : ℕ)
    (finish : ∀ a : Fin n, Work δ S k (fun i => ticket i (if i = a then n else 0))) (l : ℕ)
    (f : Fin n → ℕ) (ok : ∀ b, f b ∈ coins n) (sum : ∑ b, f b = n) (budget : pieces f ≤ l) :
    Work δ S (k+l) (fun i => ticket i (f i)) := by
  induction l generalizing f with
  | zero =>
    have z (b : Fin n) : f b = 0 := by
      have le := single_le_sum (s := univ) (f := fun i => if 0 < f i then 1 else 0)
        (fun _ _ => Nat.zero_le _) (mem_univ b)
      unfold pieces at budget; split at le <;> omega
    simp [z] at sum; omega
  | succ l ih =>
    by_cases lt : ∀ b, f b < n
    · obtain ⟨a,b,ne,pa,pb,m⟩ := combine f ok sum lt hn
      apply Work.next
      · let p : Pair n := ⟨(a,b),ne⟩
        refine ⟨p,?_⟩
        rw [h.fire f ok lt p ⟨pa,pb,m⟩]
        intro eq
        have e := congrFun eq b
        exact h.zero b _ (ok b) pb (lt b) (by simpa [joined,p,ne.symm] using e.symm)
      intro p diff
      have en : merge n (f p.val.1) (f p.val.2) := by
        by_contra off; apply diff; apply frozen
        rw [h.rule _ _ _ _ (ok _) (ok _) (lt _) (lt _),if_neg off]
      rw [h.fire f ok lt p en]
      have eq := joinSums f p en
      apply ih (joined f p) _ (eq.1.trans sum) (by omega)
      intro i; unfold joined; split
      · exact en.2.2
      · split
        · exact mem_insert_self _ _
        · exact ok _
    · push Not at lt; obtain ⟨a,ha⟩ := lt
      have full : ∀ i, f i = if i = a then n else 0 := by
        intro i; split
        · subst i; have le := single_le_sum (s := univ) (f := f) (fun _ _ => Nat.zero_le _) (mem_univ a); omega
        · rename_i ne
          have le := sum_le_sum_of_subset (f := f) (subset_univ ({i,a} : Finset (Fin n)))
          simp [ne,sum] at le; omega
      simp only [full]; exact (finish a).weaken (by omega)

theorem Election.start (h : Election δ ticket) (hn : 2 ≤ n) (k : ℕ)
    (finish : ∀ a : Fin n, Work δ S k (fun i => ticket i (if i = a then n else 0))) :
    Work δ S (k+n) (fun i => ticket i 1) :=
  h.collect hn k finish n (fun _ => 1) (fun _ => unitCoin n) (by simp) (by simp [pieces])

end PopRAM.Slow

set_option autoImplicit false
namespace PopRAM.Slow
open Finset

abbrev Machine (C R : Type) := C → R → Option (C × R)

variable {C R Q : Type} {n : ℕ}

/-- A controller can request an interaction by accepting a subset of the worker states. -/
inductive Wins (go : Machine C R) (target : C → Multiset R → Prop) : ℕ → C → Multiset R → Prop
  | done {k : ℕ} {c : C} {s : Multiset R} : target c s → Wins go target k c s
  | ask {k : ℕ} {c : C} {s : Multiset R} : (∃ x ∈ s, go c x ≠ none) →
      (∀ x t d y, s = x ::ₘ t → go c x = some (d,y) → Wins go target k d (y ::ₘ t)) →
      Wins go target (k+1) c s

variable {go : Machine C R} {target : C → Multiset R → Prop} {c d : C} {x y : R} {s : Multiset R} {k : ℕ}

theorem Wins.mono (w : Wins go target k c s) {l} (le : k ≤ l) : Wins go target l c s := by
  induction w generalizing l with
  | done h => exact .done h
  | ask en _ ih =>
    cases l with
    | zero => omega
    | succ l => exact .ask en (fun x t d y eq e => ih x t d y eq e (by omega))

theorem Wins.only (found : go c x = some (d,y)) (only : ∀ z ∈ s, go c z ≠ none → z = x)
    (w : Wins go target k d (y ::ₘ s)) : Wins go target (k+1) c (x ::ₘ s) := by
  refine .ask ⟨x,by simp,by simp [found]⟩ ?_
  intro z t a b eq e
  have mem : z ∈ x ::ₘ s := by rw [eq]; simp
  have zx := (Multiset.mem_cons.mp mem).elim id (fun h => only z h (by simp [e]))
  subst z; have st := (Multiset.cons_inj_right x).mp eq; subst t
  rw [found] at e; cases e; exact w

/-- One distinguished site; its dummy worker value is not counted. -/
def bench (a : Fin n) (f : Fin n → R) := (univ.erase a).val.map f

theorem bench_spot (a b : Fin n) (ne : b ≠ a) (f : Fin n → R) :
    bench a f = f b ::ₘ ((univ.erase a).erase b).val.map f := by
  have e := Finset.insert_erase (mem_erase.mpr ⟨ne,mem_univ _⟩ : b ∈ univ.erase a)
  unfold bench; conv_lhs => rw [←e]
  rw [Finset.insert_val_of_notMem (notMem_erase _ _),Multiset.map_cons]

theorem bench_change (a b : Fin n) (f : Fin n → R) (ne : b ≠ a) (eq : bench a f = f b ::ₘ s) (z : R) :
    bench a (Function.update f b z) = z ::ₘ s := by
  rw [bench_spot a b ne f] at eq
  rw [bench_spot a b ne,Function.update_self,←(Multiset.cons_inj_right _).mp eq]
  congr 1; apply Multiset.map_congr rfl
  intro i hi; exact Function.update_of_ne (mem_erase.mp (Finset.mem_val.mp hi)).1 _ _

structure Implements (δ : Q → Q → Q × Q) (go : Machine C R) (ctrl : C → Q) (worker : R → Q) : Prop where
  left : ∀ x y, δ (worker x) (worker y) = (worker x,worker y)
  back : ∀ x c, δ (worker x) (ctrl c) = (worker x,ctrl c)
  front : ∀ c x, δ (ctrl c) (worker x) = match go c x with
    | none => (ctrl c,worker x)
    | some (d,y) => (ctrl d,worker y)

variable {δ : Q → Q → Q × Q} {ctrl : C → Q} {worker : R → Q}

def showAt (ctrl : C → Q) (worker : R → Q) (a : Fin n) (c : C) (f : Fin n → R) (i : Fin n) :=
  if i = a then ctrl c else worker (f i)

private theorem Implements.idle (h : Implements δ go ctrl worker) (a : Fin n) (c : C) (f : Fin n → R)
    (p : Pair n) (miss : p.val.1 ≠ a ∨ go c (f p.val.2) = none) :
    step δ (showAt ctrl worker a c f) p = showAt ctrl worker a c f := by
  apply frozen
  by_cases e : p.val.1 = a
  · have ne : p.val.2 ≠ a := e ▸ p.property.symm
    simp [showAt,e,ne,h.front,miss.resolve_left (not_not.mpr e)]
  by_cases b : p.val.2 = a
  · simp [showAt,e,b,h.back]
  · simp [showAt,e,b,h.left]

private theorem Implements.play (h : Implements δ go ctrl worker) (a : Fin n) (f : Fin n → R)
    (p : Pair n) (e : p.val.1 = a) (act : go c (f p.val.2) = some (d,y)) :
    step δ (showAt ctrl worker a c f) p = showAt ctrl worker a d (Function.update f p.val.2 y) := by
  subst a; funext i
  simp only [step,showAt,if_true,if_neg p.property.symm,h.front,act]
  by_cases l : i = p.val.1
  · simp [l]
  by_cases r : i = p.val.2
  · simp [r,p.property.symm]
  · simp [l,r]

theorem Wins.realize (w : Wins go target k c s) (h : Implements δ go ctrl worker) {S : Set (Fin n → Q)}
    (a : Fin n) (finish : ∀ d f, target d (bench a f) → showAt ctrl worker a d f ∈ S)
    (f : Fin n → R) (eq : bench a f = s) : Work δ S k (showAt ctrl worker a c f) := by
  induction w generalizing f with
  | done done => exact .done (finish _ _ (eq.symm ▸ done))
  | @ask k c s en _ ih =>
    subst s
    have move (p : Pair n) (e : p.val.1 = a) (act : go c (f p.val.2) ≠ none) :
        Work δ S k (step δ (showAt ctrl worker a c f) p) := by
      have ne : p.val.2 ≠ a := by rw [←e]; exact p.property.symm
      obtain ⟨⟨d,y⟩,ok⟩ := Option.ne_none_iff_exists'.mp act
      rw [h.play a f p e ok]
      exact ih _ _ _ _ (bench_spot a _ ne f) ok _ (bench_change a _ f ne (bench_spot a _ ne f) y)
    by_cases enabled : ∃ p, step δ (showAt ctrl worker a c f) p ≠ showAt ctrl worker a c f
    · apply Work.next enabled; intro p changed
      have need := mt (h.idle a c f p) changed
      rw [not_or,not_not] at need; exact move p need.1 need.2
    · push Not at enabled
      obtain ⟨x,hx,yes⟩ := en
      obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp hx
      have ne := (mem_erase.mp (Finset.mem_val.mp hb)).1
      have u := move ⟨(a,b),ne.symm⟩ rfl yes
      have eq := enabled ⟨(a,b),ne.symm⟩
      exact (Eq.mp (congrArg (Work δ S k) eq) u).weaken (Nat.le_succ _)

end PopRAM.Slow

set_option autoImplicit false
namespace PopRAM.Slow
open Finset MeasureTheory

structure Plan (I O C R : Type) where
  birth : Option I → C
  raw : Option I → R
  go : Machine C R
  out : R → Option O

namespace Plan
variable {I O C R : Type} (p : Plan I O C R) {n : ℕ}

abbrev Site (n : ℕ) (I C R : Type) := ((Option I × ↥(coins n)) ⊕ (C ⊕ R))

def ctrl (c : C) : Site n I C R := .inr (.inl c)
def worker (x : R) : Site n I C R := .inr (.inr x)

def ticket (n : ℕ) (i : Option I) (v : ℕ) : Site n I C R :=
  if v = 0 then worker (p.raw i)
  else if v = n then ctrl (p.birth i)
  else if h : v ∈ coins n then .inl (i,⟨v,h⟩) else worker (p.raw i)

def action (n : ℕ) : Site n I C R → Site n I C R → Site n I C R × Site n I C R
  | .inl (i,x),.inl (j,y) =>
    if merge n x.val y.val then (p.ticket n i (x.val+y.val),p.ticket n j 0) else (.inl (i,x),.inl (j,y))
  | .inr (.inl c), .inr (.inr x) =>
    match p.go c x with
    | none => (ctrl c,worker x)
    | some (d,y) => (ctrl d,worker y)
  | u,v => (u,v)

theorem implements (n : ℕ) : Implements (p.action n) p.go ctrl worker :=
  ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

theorem elect (lab : Fin n → Option I) : Election (p.action n) (fun b => p.ticket n (lab b)) := by
  constructor
  · intro i x hx pos lt; simp [ticket,pos.ne',lt.ne,hx,worker]
  intro i j x y hx hy lx ly
  by_cases ex : x = 0
  · subst x; by_cases ey : y = 0 <;> simp [ticket,ey,ly.ne,hy,worker,action,merge]
  by_cases ey : y = 0
  · subst y; simp [ticket,ex,lx.ne,hx,worker,action,merge]
  rw [show p.ticket n (lab i) x = .inl (lab i,⟨x,hx⟩) by simp [ticket,ex,lx.ne,hx],
      show p.ticket n (lab j) y = .inl (lab j,⟨y,hy⟩) by simp [ticket,ey,ly.ne,hy]]
  rfl

def report : Site n I C R → Option O
  | .inr (.inr x) => p.out x
  | _ => none

def Target [DecidableEq O] (goal : O → ℕ) (c : C) (s : Multiset R) : Prop :=
  (∀ x ∈ s, p.go c x = none) ∧ ∀ j, (s.filter (fun x => p.out x = some j)).card = goal j

end Plan
namespace Plan
variable {u v n : ℕ} {C R : Type} [Fintype C] [DecidableEq C] [Fintype R] [DecidableEq R]
    (p : Plan (Fin u) (Fin v) C R)

def protocol (n : ℕ) : SimProtocol u v where
  Q := Site n (Fin u) C R
  δ := p.action n
  ι := fun i => p.ticket n (some i) 1
  q₀ := p.ticket n none 1
  out := p.report

theorem card (n : ℕ) : Fintype.card (p.protocol n).Q ≤
    (u+1)*(2*(Nat.log 2 n+1)+1)+(Fintype.card C + Fintype.card R) := by
  change Fintype.card ((Option (Fin u) × ↥(coins n)) ⊕ (C ⊕ R)) ≤ _
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_option,Fintype.card_fin,Fintype.card_coe]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (cardCoins _)) _

private theorem ready (goal : Fin v → ℕ) (a : Fin n) (c : C) (f : Fin n → R) (h : p.Target goal c (bench a f)) :
    showAt ctrl worker a c f ∈ (p.protocol n).Correct goal := by
  constructor
  · intro i j ne
    let z : Fin n → Site n (Fin u) C R := showAt ctrl worker a c f
    change p.action n (z i) (z j) = (z i,z j)
    unfold z
    by_cases e : i = a
    · subst i
      have mem : f j ∈ bench a f := Multiset.mem_map_of_mem _ (mem_erase.mpr ⟨ne.symm,mem_univ _⟩)
      simp [showAt,ne.symm,(p.implements n).front,h.1 _ mem]
    by_cases j' : j = a
    · simp [showAt,e,j',(p.implements n).back]
    · simp [showAt,e,j',(p.implements n).left]
  · intro j
    have sub : (univ.filter (fun i => p.report (showAt (ctrl (n := n) (I := Fin u)) worker a c f i) = some j)) =
        (univ.erase a).filter (fun i => p.out (f i) = some j) := by
      ext i; simp only [Finset.mem_filter]; by_cases e : i = a <;> simp [e,report,showAt,ctrl,worker]
    change (univ.filter (fun i => p.report (showAt (ctrl (n := n) (I := Fin u)) worker a c f i) = some j)).card = goal j
    rw [sub,←h.2 j,bench,Multiset.filter_map,Multiset.card_map]; rfl

theorem time (hn : 2 ≤ n) (lab : Fin n → Option (Fin u)) (goal : Fin v → ℕ) (k : ℕ)
    (ok : ∀ a, Wins p.go (p.Target goal) k (p.birth (lab a)) (bench a (p.raw ∘ lab))) :
    let sim := p.protocol n
    sched n {ω | hit sim.δ (sim.init lab) (sim.Correct goal) ω = ⊤} = 0 ∧
    ∫⁻ ω, (hit sim.δ (sim.init lab) (sim.Correct goal) ω : ENNReal) ∂sched n ≤ ((n*n*(k+n) : ℕ) : ENNReal) := by
  let sim := p.protocol n
  have start : sim.init lab = fun i => p.ticket n (lab i) 1 := by
    funext i; unfold SimProtocol.init; cases lab i <;> rfl
  have w : Work sim.δ (sim.Correct goal) (k+n) (sim.init lab) := by
    rw [start]; apply (p.elect lab).start hn k; intro a
    have e : (fun i => p.ticket n (lab i) (if i = a then n else 0)) = showAt ctrl worker a (p.birth (lab a)) (p.raw ∘ lab) := by
      funext i; by_cases h : i = a <;> simp [ticket,h,showAt,show n ≠ 0 by omega]
    rw [e]; exact (ok a).realize (p.implements n) a (p.ready goal a) _ rfl
  exact w.time hn fun z h q => frozen _ q (h.1 _ _ q.property)

end Plan
end PopRAM.Slow

set_option autoImplicit false
namespace PopRAM.Slow

/-- The helper vocabulary is a sum, so a bit never needs to carry an input label. -/
inductive Hand (I O K : Type) where
  | raw (i : Option I)
  | spare
  | output (j : O)
  | cell (i : K) (b : Bool)
  | reader (i : Option I)
  | printer (j : Option O)
  deriving DecidableEq, Fintype

namespace Hand
variable {I O K C : Type} [DecidableEq K]

def key : Hand I O K → Option K
  | .cell i _ => some i
  | _ => none

def bit (x : Hand I O K) : Bool := match x with | .cell _ b => b | _ => false

def label : Hand I O K → Option O
  | .output j => some j
  | _ => none

def bank [Fintype K] (f : K → Bool) : Multiset (Hand I O K) := Finset.univ.val.map (fun i => cell i (f i))

def Clean (s : Multiset (Hand I O K)) : Prop := ∀ x ∈ s, key x = none

def tap (i : K) (g : Bool → C × Bool) (x : Hand I O K) : Option (C × Hand I O K) :=
  if x.key = some i then some ((g x.bit).1,cell i (g x.bit).2) else none

variable [Fintype K] {go : Machine C (Hand I O K)} {target : C → Multiset (Hand I O K) → Prop}
    {s : Multiset (Hand I O K)} {k : ℕ} {c : C}

theorem access (clean : Clean s) (f : K → Bool) (i : K) (g : Bool → C × Bool) (act : go c = tap i g)
    (next : Wins go target k (g (f i)).1 (bank (Function.update f i (g (f i)).2) + s)) :
    Wins go target (k+1) c (bank f + s) := by
  let rest := (Finset.univ.erase i).val.map (fun j => (cell j (f j) : Hand I O K))
  have eq (v : K → Bool) (off : ∀ j, j ≠ i → v j = f j) :
      bank v + s = cell i (v i) ::ₘ (rest + s) := by
    have e := Finset.insert_erase (Finset.mem_univ i)
    unfold bank; rw [←e,Finset.insert_val_of_notMem (Finset.notMem_erase _ _),Multiset.map_cons,Multiset.cons_add]
    congr 2; apply Multiset.map_congr rfl; intro j hj; rw [off j (Finset.mem_erase.mp hj).1]
  rw [eq f (by simp)]
  rw [eq _ (by intro j ne; exact Function.update_of_ne ne _ _),Function.update_self] at next
  refine Wins.only ?_ ?_ next
  · simp [act,tap,key,bit]
  intro z hz active
  have e : z.key = some i := by by_contra e; simp [act,tap,e] at active
  rcases Multiset.mem_add.mp hz with h|h
  · obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp h
    exact ((Finset.mem_erase.mp hj).1 (Option.some.inj e)).elim
  · rw [clean _ h] at e; contradiction

theorem read (clean : Clean s) (f : K → Bool) (i : K) (g : Bool → C)
    (act : go c = tap i (fun b => (g b,b))) (next : Wins go target k (g (f i)) (bank f + s)) :
    Wins go target (k+1) c (bank f + s) := by
  apply access clean f i _ act; simpa using next

theorem put (clean : Clean s) (f : K → Bool) (i : K) (v : Bool) (d : C)
    (act : go c = tap i (fun _ => (d,v)))
    (next : Wins go target k d (bank (Function.update f i v) + s)) :
    Wins go target (k+1) c (bank f + s) := access clean f i _ act next

end Hand
end PopRAM.Slow

set_option autoImplicit false
namespace PopRAM.BitPass
variable {w : ℕ}
abbrev File (w : ℕ) := ℕ → BitVec w

def write (F : File w) (d i : ℕ) (b : Bool) := Function.update F d (setBit (F d) i b)

private theorem read (F : File w) (d i : ℕ) (b : Bool) (r j : ℕ) (lt : j < w) :
    (write F d i b r).getLsbD j = if r = d ∧ j = i then b else (F r).getLsbD j := by
  by_cases rd : r = d
  · subst r; by_cases eq : j = i
    · subst j; cases b <;> simp [write,setBit,lt]
    · cases b <;> simp [write,setBit,lt,eq]
  · simp [write,rd]

/-- At the start of iteration `i`, the low bits of `d` are already final.
All higher bits, including those at aliased source registers, are original. -/
def image (F : File w) (d : ℕ) (x : BitVec w) : ℕ → File w
  | 0 => F
  | i+1 => write (image F d x i) d i (x.getLsbD i)

private theorem bit (F : File w) (d : ℕ) (x : BitVec w) (i r j : ℕ) (lt : j < w) :
    (image F d x i r).getLsbD j = if r = d ∧ j < i then x.getLsbD j else (F r).getLsbD j := by
  induction i with
  | zero => simp [image]
  | succ i ih =>
    rw [image,read _ _ _ _ _ _ lt,ih]
    by_cases rd : r = d
    · by_cases eq : j = i
      · subst j; simp [rd]
      · simp [rd,eq,show j < i+1 ↔ j < i by omega]
    · simp [rd]

theorem fresh (F : File w) (d : ℕ) (x : BitVec w) (i r : ℕ) (lt : i < w) :
    (image F d x i r).getLsbD i = (F r).getLsbD i := by rw [bit _ _ _ _ _ _ lt]; simp

theorem final (F : File w) (d : ℕ) (x : BitVec w) : image F d x w = Function.update F d x := by
  funext r; apply BitVec.eq_of_getLsbD_eq; intro j lt
  rw [bit _ _ _ _ _ _ lt]; by_cases eq : r = d <;> simp [eq,lt]

theorem bind {α β : Type} (z : RM w α) (k : α → RM w β) (s : RF w) :
    (z >>= k).run s = (k (z.run s).1).run (z.run s).2 := rfl

theorem pass {α : Type} (body : ℕ → α → RM w (ForInStep α)) (acc : ℕ → α)
    (F : File w) (d : ℕ) (x : BitVec w) (a k : ℕ)
    (step : ∀ i, i < w → ∀ c, (body i (acc i)).run ⟨image F d x i,c⟩ =
      (.yield (acc (i+1)),⟨write (image F d x i) d i (x.getLsbD i),c+k⟩)) :
    (forIn (List.range w) (acc 0) body).run ⟨F,a⟩ = (acc w,⟨Function.update F d x,a+k*w⟩) := by
  have loop (n i : ℕ) (eq : i+n = w) :
      (forIn (List.range' i n) (acc i) body).run ⟨image F d x i,a+k*i⟩ = (acc w,⟨Function.update F d x,a+k*w⟩) := by
    induction n generalizing i with
    | zero => rw [Nat.add_zero] at eq; subst i; rw [final,List.range'_zero,List.forIn_nil]; rfl
    | succ n ih =>
      rw [List.range'_succ,List.forIn_cons,bind,step i (by omega)]
      have next := ih (i+1) (by omega)
      rw [Nat.mul_succ,←Nat.add_assoc] at next
      exact next
  rw [List.range_eq_range']; simpa only [image,Nat.mul_zero,Nat.add_zero] using loop w 0 (Nat.zero_add _)

private theorem carryTable (x y c : Bool) :
    let n := x.toNat + y.toNat + c.toNat
    decide (n % 2 = 1) = (x ^^ (y ^^ c)) ∧ n / 2 = (Bool.atLeastTwo x y c).toNat := by
  cases x <;> cases y <;> cases c <;> decide

def sum (x y : BitVec w) (c : Bool) := x + y + (BitVec.ofBool c).setWidth w

theorem column (x y : BitVec w) (c : Bool) (i : ℕ) (lt : i < w) :
    let n := (x.getLsbD i).toNat + (y.getLsbD i).toNat + (BitVec.carry i x y c).toNat
    decide (n % 2 = 1) = (sum x y c).getLsbD i ∧ n / 2 = (BitVec.carry (i+1) x y c).toNat := by
  dsimp only [sum]; rw [BitVec.getLsbD_add_add_bool lt,BitVec.carry_succ]; exact carryTable _ _ _

theorem plus (x y : BitVec w) : sum x y false = x+y := by simp [sum]
theorem minus (x y : BitVec w) : sum x (~~~y) true = x-y := by
  rw [BitVec.sub_eq_add_neg,BitVec.neg_eq_not_add,←BitVec.add_assoc]; simp [sum]; exact BitVec.setWidth_ofNat_one_eq_ofNat_one_of_lt (by decide : 0 < 1)

end PopRAM.BitPass

set_option autoImplicit false
namespace PopRAM.Slow
open BitPass Hand

/-- Abstract a low-to-high column operation. It can read two words (including aliases),
carry one bit and write a word. Direct arguments are fixed by the instruction. -/
structure Column (D : Type) where
  x : D
  y : D
  dst : D
  start : Bool
  op : ℕ → Bool → Bool → Bool → Bool × Bool

/-- The three interactions for one bit: read, read, write. -/
inductive Part where
  | first (carry : Bool)
  | second (carry left : Bool)
  | last (carry result : Bool)
  deriving DecidableEq, Fintype

namespace Column
variable {K D I O C : Type} [DecidableEq K] [DecidableEq D] {w k : ℕ}
    {go : Machine C (Hand I O K)} {target : C → Multiset (Hand I O K) → Prop}

structure Wiring (go : Machine C (Hand I O K)) (loc : D → ℕ → K) (u : Column D)
    (pc : ℕ → Part → C) (w : ℕ) : Prop where
  first : ∀ i < w, ∀ c, go (pc i (.first c)) = tap (loc u.x i) (fun b => (pc i (.second c b),b))
  second : ∀ i < w, ∀ c a, go (pc i (.second c a)) = tap (loc u.y i) (fun b =>
    (pc i (.last (u.op i c a b).1 (u.op i c a b).2), b))
  last : ∀ i < w, ∀ c r, go (pc i (.last c r)) = tap (loc u.dst i) (fun _ => (pc (i+1) (.first c),r))

def Correct (u : Column D) (F : D → BitVec w) (z : BitVec w) (carry : ℕ → Bool) :=
  carry 0 = u.start ∧ ∀ i < w, u.op i (carry i) ((F u.x).getLsbD i) ((F u.y).getLsbD i) =
    (carry (i+1),z.getLsbD i)

structure Chart (loc : D → ℕ → K) (w : ℕ) where
  bits : (D → BitVec w) → K → Bool
  read : ∀ F d i, i < w → bits F (loc d i) = (F d).getLsbD i
  alter : ∀ F d i b, i < w →
    bits (Function.update F d (setBit (F d) i b)) = Function.update (bits F) (loc d i) b

def partialWord (x z : BitVec w) : ℕ → BitVec w
  | 0 => x
  | i+1 => setBit (partialWord x z i) i (z.getLsbD i)

private theorem what (x z : BitVec w) (i j : ℕ) (lt : j < w) :
    (partialWord x z i).getLsbD j = if j < i then z.getLsbD j else x.getLsbD j := by
  induction i with
  | zero => simp [partialWord]
  | succ i ih =>
    rw [partialWord]
    by_cases e : j = i
    · subst j; cases b : z.getLsbD i <;> simp [setBit,b,lt]
    · cases b : z.getLsbD i <;> simpa [setBit,b,lt,e,show j < i+1 ↔ j < i by omega] using ih

theorem execute [Fintype K] {s : Multiset (Hand I O K)} (clean : Clean s) (F : D → BitVec w)
    {loc : D → ℕ → K} (chart : Chart loc w) (u : Column D) (pc : ℕ → Part → C)
    (circuit : Wiring go loc u pc w) (z : BitVec w) (carry : ℕ → Bool) (ok : Correct u F z carry)
    (after : Wins go target k (pc w (.first (carry w))) (bank (chart.bits (Function.update F u.dst z)) + s)) :
    Wins go target (k+3*w) (pc 0 (.first u.start)) (bank (chart.bits F) + s) := by
  let G := fun i => Function.update F u.dst (partialWord (F u.dst) z i)
  have fresh (d) (i) (lt : i < w) : chart.bits (G i) (loc d i) = (F d).getLsbD i := by
    rw [chart.read _ _ _ lt]; by_cases e : d = u.dst <;> simp [G,e,what _ _ _ _ lt]
  have loop (m i : ℕ) (eq : i+m = w) : Wins go target (k+3*m) (pc i (.first (carry i))) (bank (chart.bits (G i)) + s) := by
    induction m generalizing i with
    | zero =>
      rw [Nat.add_zero] at eq; subst i
      have e : partialWord (F u.dst) z w = z := by
        apply BitVec.eq_of_getLsbD_eq; intro j lt; rw [what _ _ _ _ lt,if_pos lt]
      simpa [G,e] using after
    | succ m ih =>
      have lt : i < w := by omega
      rw [show k+3*(m+1) = k+3*m+1+1+1 by omega]
      apply Hand.read clean _ _ _ (circuit.first i lt _); rw [fresh _ i lt]
      apply Hand.read clean _ _ _ (circuit.second i lt _ _); rw [fresh _ i lt,ok.2 i lt]
      apply Hand.put clean _ _ _ _ (circuit.last i lt _ _)
      rw [←chart.alter _ _ _ _ lt]
      have e : Function.update (G i) u.dst (setBit (G i u.dst) i (z.getLsbD i)) = G (i+1) := by
        simp [G,partialWord]
      rw [e]; exact ih (i+1) (by omega)
  simpa [G,partialWord,ok.1] using loop w 0 (by omega)

end Column
end PopRAM.Slow

set_option autoImplicit false
namespace PopRAM.Slow.Column
open BitPass
variable {D : Type} {w : ℕ}

def copy (x d : D) : Column D := ⟨x,x,d,false,fun _ _ b _ => (false,b)⟩
def load (x : BitVec w) (d : D) : Column D := ⟨d,d,d,false,fun i _ _ _ => (false,x.getLsbD i)⟩

theorem copy_ok (x d : D) (F : D → BitVec w) : Correct (copy x d) F (F x) (fun _ => false) :=
  ⟨rfl,fun _ _ => rfl⟩
theorem load_ok (x : BitVec w) (d : D) (F : D → BitVec w) : Correct (load x d) F x (fun _ => false) :=
  ⟨rfl,fun _ _ => rfl⟩

def arith (x y d : D) (c : Bool) (op : ℕ → Bool → Bool) : Column D :=
  ⟨x,y,d,c,fun i k a b =>
    let t := a.toNat + (op i b).toNat + k.toNat
    (decide (t/2 = 1),decide (t%2 = 1))⟩

private theorem correct (x y d : D) (c : Bool) (op : ℕ → Bool → Bool) (F : D → BitVec w)
    (Y : BitVec w) (h : ∀ i < w, op i ((F y).getLsbD i) = Y.getLsbD i) :
    Correct (arith x y d c op) F (sum (F x) Y c) (fun i => BitVec.carry i (F x) Y c) := by
  refine ⟨by simp [arith],?_⟩
  intro i hi; have eq := column (F x) Y c i hi
  simp only [arith,h i hi,eq.1,eq.2]
  cases BitVec.carry (i+1) (F x) Y c <;> rfl

def add (x y d : D) := arith x y d false (fun _ b => b)
def sub (x y d : D) := arith x y d true (fun _ b => !b)
def inc (x : D) := arith x x x false (fun i _ => decide (i = 0))
def dec (x : D) := arith x x x true (fun i _ => decide (i ≠ 0))

theorem add_ok (x y d : D) (F : D → BitVec w) :
    Correct (add x y d) F (F x + F y) (fun i => BitVec.carry i (F x) (F y) false) := by
  rw [←plus]; exact correct _ _ _ _ _ _ _ (fun _ _ => rfl)

theorem sub_ok (x y d : D) (F : D → BitVec w) :
    Correct (sub x y d) F (F x - F y) (fun i => BitVec.carry i (F x) (~~~(F y)) true) := by
  rw [←minus]; exact correct _ _ _ _ _ _ _ (fun _ hi => by simp [BitVec.getLsbD_not,hi])

theorem inc_ok (x : D) (F : D → BitVec w) :
    Correct (inc x) F (F x + 1) (fun i => BitVec.carry i (F x) 1 false) := by
  rw [←plus]; apply correct; intro i hi; simp [BitVec.getLsbD_one,show 0<w by omega]

theorem dec_ok (x : D) (F : D → BitVec w) :
    Correct (dec x) F (F x - 1) (fun i => BitVec.carry i (F x) (~~~1) true) := by
  rw [←minus]; apply correct; intro i hi; simp [BitVec.getLsbD_not,BitVec.getLsbD_one,hi,show 0<w by omega]

theorem dec_flag (hw : 0 < w) (x : BitVec w) :
    BitVec.carry w x (~~~1) true = decide (0 < x.toNat) := by
  rw [←BitVec.ule_eq_carry]; simp [BitVec.ule,BitVec.toNat_one,hw]; omega

theorem dec_word (m) (fit : m+1 < 2^w) : BitVec.ofNat w (m+1) - 1 = BitVec.ofNat w m := by
  rw [show BitVec.ofNat w (m+1) = BitVec.ofNat w m + 1 by simp [BitVec.ofNat_add]]
  exact add_sub_cancel_right _ _

end PopRAM.Slow.Column

set_option autoImplicit false
namespace PopRAM.Slow

abbrev Address (m u v : ℕ) := Fin m ⊕ (Fin u ⊕ Fin v)
abbrev Keys (D : Type) (w : ℕ) := (D × Fin w) ⊕ Fin (3*w)

namespace Layout
variable {D : Type} [DecidableEq D] {w : ℕ}

def pack {l : ℕ} (h : 0 < l) (i : ℕ) : Fin l := if hi : i < l then ⟨i,hi⟩ else ⟨0,h⟩

def word (hw : 0 < w) (d : D) (i : ℕ) : Keys D w := .inl (d,pack hw i)
def counter (hw : 0 < w) (_ : Unit) (i : ℕ) : Keys D w := .inr (pack (by omega) i)

def memory (F : D → BitVec w) (r : BitVec (3*w)) : Keys D w → Bool
  | .inl (d,i) => (F d).getLsbD i.val
  | .inr i => r.getLsbD i.val

private theorem change (z : BitVec w) (i : ℕ) (v : Bool) (j : Fin w) :
    (setBit z i v).getLsbD j.val = if j.val = i then v else z.getLsbD j.val := by
  by_cases eq : j.val = i
  · subst i; cases v <;> simp [setBit,j.isLt]
  · cases v <;> simp [setBit,j.isLt,eq]

def words (hw : 0 < w) (r : BitVec (3*w)) : Column.Chart (word (D := D) hw) w where
  bits F := memory F r
  read F d i hi := by simp [word,pack,hi,memory]
  alter F d i v hi := by
    funext k; cases k with
    | inr j => simp [memory,Function.update_apply,word]
    | inl u =>
      obtain ⟨x,j⟩ := u
      by_cases e : x = d
      · subst x; simpa [memory,word,Function.update_apply,pack,hi,Fin.ext_iff] using change (F d) i v j
      · simp [memory,word,Function.update_apply,e]

def countdown (hw : 0 < w) (F : D → BitVec w) : Column.Chart (counter (D := D) hw) (3*w) where
  bits V := memory F (V ())
  read V d i hi := by cases d; simp [counter,pack,hi,memory]
  alter V d i v hi := by
    cases d; funext k; cases k with
    | inr j => simpa [memory,Function.update_apply,counter,pack,hi,Fin.ext_iff] using change (V ()) i v j
    | inl p => obtain ⟨x,j⟩ := p; simp [memory,Function.update_apply,counter]

theorem keys (m u v w) : Fintype.card (Keys (Address m u v) w) = (m+u+v)*w + 3*w := by
  simp [Keys,Address,add_assoc]

end Layout
end PopRAM.Slow

set_option autoImplicit false
namespace PopRAM.Slow
variable {w : ℕ} {code : List Instr} {ρ : ℕ} {k : List ℕ} {s z : MState w}

def tally (s : MState w) := s.nRead + s.nRAM + s.nPrint

theorem halted (h : code.length ≤ s.ip) : ramStep code ρ s = some s := by
  simp [ramStep,List.getElem?_eq_none h]

theorem rest (h : code.length ≤ s.ip) {i t : ℕ} (atI : runSteps w code ρ k i = some s) (le : i ≤ t) :
    runSteps w code ρ k t = some s := by
  induction t,le using Nat.le_induction with
  | base => exact atI
  | succ t _ ih => rw [runSteps,ih,Option.bind_some,halted h]

theorem active (before : s.ip < code.length) (h : ramStep code ρ s = some z) :
    tally z = tally s + 1 := by
  rw [ramStep,List.getElem?_eq_getElem before] at h
  split at h
  all_goals repeat' first | contradiction | (cases h; simp [tally,MState.set,MState.nextRAM] <;> omega) | (split at h)

theorem atTally {t : ℕ} (h : runSteps w code ρ k t = some s) : runSteps w code ρ k (tally s) = some s := by
  induction t generalizing s with
  | zero => rw [runSteps] at h; cases h; rfl
  | succ t ih =>
    rw [runSteps] at h
    cases e : runSteps w code ρ k t with
    | none => simp [e] at h
    | some y =>
      rw [e,Option.bind_some] at h
      by_cases lt : y.ip < code.length
      · rw [active lt h,runSteps,ih e,Option.bind_some,h]
      · rw [halted (not_lt.mp lt)] at h; cases h; exact ih e

structure Complete (P : PProgram) (w : ℕ) (k : Fin (P.TR w) → ℕ) (s : MState w) : Prop where
  endState : runSteps w (P.code w) (P.rho w) (List.ofFn k) (P.T w) = some s
  enter : runSteps w (P.code w) (P.rho w) (List.ofFn k) (tally s) = some s
  time : tally s ≤ P.T w
  stopped : (P.code w).length ≤ s.ip
  reads : s.nRead = P.TR w
  prints : s.nPrint = P.TP w
  range : ∀ x ∈ s.output, 0 ≤ x ∧ x < 2^(w-1)

theorem complete (P : PProgram) (k : Fin (P.TR w) → ℕ)
    (good : Behaves (P.code w) w (P.TR w) (P.TRAM w) (P.TP w) (P.rho w) k) : ∃ s, Complete P w k s := by
  obtain ⟨_,s,run,halt,read,ram,pr,range⟩ := good
  have le : tally s ≤ P.T w := by unfold tally PProgram.T; omega
  exact ⟨s,rest halt (atTally run) le,atTally run,le,halt,read,pr,range⟩

theorem Complete.out {P : PProgram} {input : Fin (P.TR w) → ℕ} (h : Complete P w input s) (i : Fin (P.TP w)) :
    P.out w input i = (s.output.getD i 0).toNat := by simp [PProgram.out,progOut,h.endState]

/-- Backwards induction on successful evaluation yields a forward computation chain,
skipping all padding steps after the halt. -/
theorem execute_to {t} (e : runSteps w code ρ k t = some s) (p : MState w → Prop)
    (start : p (MState.init k))
    (next : ∀ y z, p y → y.ip < code.length → ramStep code ρ y = some z → p z) : p s := by
  induction t generalizing s with
  | zero => simp [runSteps] at e; subst s; exact start
  | succ t ih =>
    rw [runSteps] at e
    cases h : runSteps w code ρ k t with
    | none => simp [h] at e
    | some y =>
      rw [h,Option.bind_some] at e
      by_cases lt : y.ip < code.length
      · exact next _ _ (ih h) lt e
      · rw [halted (not_lt.mp lt)] at e; cases e; exact ih h

end PopRAM.Slow

set_option autoImplicit false
namespace PopRAM.Slow.Hand
variable {I O K C : Type} {go : Machine C (Hand I O K)} {goal : C → Multiset (Hand I O K) → Prop}
    {k : ℕ} {c d : C}

/-- Consume a still uncounted blank; leave a prescribed worker. -/
def fill (d : C) (x : Hand I O K) : Hand I O K → Option (C × Hand I O K)
  | .raw none => some (d,x)
  | _ => none

theorem convertBlank (x : Hand I O K) (s : Multiset (Hand I O K)) (act : go c = fill d x)
    (done : Wins go goal k d (x ::ₘ s)) : Wins go goal (k+1) c (raw none ::ₘ s) := by
  refine Wins.only (by rw [act]; rfl) ?_ done
  intro z h yes; rw [act] at yes; cases z <;> try contradiction
  rename_i i; cases i <;> first | rfl | contradiction

/-- Indexing the fixed allocation table by position avoids a list in the controller. -/
def build (pc : ℕ → C) (xs : List (Hand I O K)) (go : Machine C (Hand I O K)) :=
  ∀ (i : ℕ) (x : Hand I O K), xs[i]? = some x → go (pc i) = fill (pc (i+1)) x

theorem reserve (pc : ℕ → C) (xs : List (Hand I O K)) (s : Multiset (Hand I O K))
    (act : build pc xs go) (done : Wins go goal k (pc xs.length) ((xs : Multiset _) + s)) :
    Wins go goal (k+xs.length) (pc 0) (Multiset.replicate xs.length (raw none) + s) := by
  induction xs generalizing pc s with
  | nil => simpa using done
  | cons x xs ih =>
    let pc' (i) := pc (i+1)
    have next : build pc' xs go := by
      intro i y e; exact act (i+1) y (by simpa using e)
    have rest : Wins go goal k (pc' xs.length) ((xs : Multiset _) + (x ::ₘ s)) := by
      change Wins go goal k (pc (xs.length+1)) ((x ::ₘ (xs : Multiset _)) + s) at done
      simpa only [pc',Multiset.add_cons,Multiset.cons_add] using done
    have tail := ih pc' (x ::ₘ s) next rest
    rw [List.length_cons,Multiset.replicate_succ,Multiset.cons_add,Nat.add_succ]
    apply convertBlank x _ (act 0 x rfl); simpa [pc',Multiset.add_cons] using tail

theorem transfer (pc : Option I → C) (born : ∀ i, go (pc (some i)) = fill (pc none) (raw (some i)))
    (lab : Option I) (s : Multiset (Hand I O K)) (b : ℕ) (inputs : Multiset (Hand I O K))
    (counted : raw lab ::ₘ s = Multiset.replicate (b+1) (raw none) + inputs)
    (finish : Wins go goal k (pc none) (Multiset.replicate b (raw none) + inputs)) :
    Wins go goal (k+1) (pc lab) s := by
  rw [Multiset.replicate_succ,Multiset.cons_add] at counted
  cases lab with
  | none => rw [(Multiset.cons_inj_right _).mp counted]; exact finish.mono (Nat.le_succ _)
  | some i =>
    have mem : raw none ∈ s := by
      have h : raw none ∈ raw (some i) ::ₘ s := by rw [counted]; simp
      simpa using h
    obtain ⟨r,e⟩ := Multiset.exists_cons_of_mem mem; subst s
    rw [Multiset.cons_swap] at counted
    apply convertBlank _ _ (born i)
    rw [(Multiset.cons_inj_right _).mp counted]; exact finish

end PopRAM.Slow.Hand

set_option autoImplicit false
namespace PopRAM.Slow
variable {P : PProgram} {C w : ℕ}

private theorem poly (w c : ℕ) : (w+1)^c ≤ (c+1)^c * 2^w := by
  let q := w/(c+1)
  have bound : w < (q+1)*(c+1) := (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self _)
  have part : q+1 ≤ 2^q := Nat.lt_two_pow_self
  have small : q*c ≤ w := (Nat.mul_le_mul_left q (Nat.le_succ _)).trans (Nat.div_mul_le_self _ _)
  calc
    _ ≤ ((c+1)*2^q)^c := by
      apply Nat.pow_le_pow_left
      rw [Nat.mul_comm]; exact bound.trans_le (Nat.mul_le_mul_right _ part)
    _ = (c+1)^c*2^(q*c) := by rw [mul_pow,pow_mul]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) small)

private theorem large (P : PProgram) : ∃ K : ℕ, ∀ w, P.T w + P.rho' w + 1 ≤ K * 2^w := by
  obtain ⟨c,h⟩ := P.poly
  obtain ⟨d,g⟩ := P.rho_le
  refine ⟨(d+2)*(c*(c+1)^c)+5,?_⟩
  intro w
  have p := (h w).trans (Nat.mul_le_mul_left c (poly w c))
  rw [←mul_assoc c] at p
  have z := Nat.mul_le_mul_left d p
  have pos : 1 ≤ 2^w := Nat.one_le_pow _ _ (by decide)
  have r := g w
  unfold PProgram.T PProgram.rho'; nlinarith

structure Room (P : PProgram) (C w : ℕ) : Prop where
  width : 3 ≤ w
  many : 2 ≤ P.nPop C w
  tokens : P.rho' w*w + P.TR w*2^(w-1) + P.TP w*2^(w-1) ≤ P.nPop C w
  fits : P.nPop C w < 2^(3*w)

theorem Room.log (h : Room P C w) : Nat.log 2 (P.nPop C w) + 1 ≤ 3*w :=
  Nat.log_lt_of_lt_pow (by have := h.many; omega) h.fits

theorem Room.memory (h : Room P C w) :
    Fintype.card (Keys (Address (P.rho w) (P.TR w) (P.TP w)) w) + 2 + 1 +
      P.TR w*2^(w-1) + P.TP w*2^(w-1) ≤ P.nPop C w := by
  rw [Layout.keys]; have bound := h.tokens; unfold PProgram.rho' at bound; have := h.width; nlinarith

theorem resources (P : PProgram) (hC : 2 ≤ C) : ∃ K w₀ : ℕ, ∀ w ≥ w₀,
    Room P C w ∧ P.T w ≤ K * P.nPop C w := by
  obtain ⟨K,h⟩ := large P
  refine ⟨K,C*(K+K)+3,?_⟩; intro w hw
  have cap := h w
  have big : (P.TR w + P.TP w + 1) + P.rho' w ≤ K * 2^w := by unfold PProgram.T at cap; omega
  have one : 1 ≤ 2^w := Nat.one_le_pow _ _ (by decide)
  have w2 : w ≤ 2^w := Nat.lt_two_pow_self.le
  have first : 2^w ≤ (P.TR w+P.TP w+1)*2^w := Nat.le_mul_of_pos_left _ (by omega)
  have base : (P.TR w+P.TP w+1)*2^w + P.rho' w*w ≤ P.nPop C w := Nat.le_mul_of_pos_left _ (by omega)
  have n2 := first.trans ((Nat.le_add_right _ _).trans base)
  have enough : P.nPop C w < 2^(3*w) := by
    have ratio : C*(K+K) < 2^w := by omega
    calc
      _ ≤ C*((K*2^w)*2^w + (K*2^w)*2^w) := by unfold PProgram.nPop; gcongr <;> omega
      _ = C*(K+K)*2^w*2^w := by ring
      _ < 2^w*2^w*2^w := by gcongr
      _ = 2^(3*w) := by rw [←pow_add,←pow_add]; congr 1; omega
  have supply : P.rho' w*w + P.TR w*2^(w-1) + P.TP w*2^(w-1) ≤ P.nPop C w := by
    have u := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le w 1)
    apply le_trans _ base; nlinarith [Nat.mul_le_mul_left (P.TR w) u,Nat.mul_le_mul_left (P.TP w) u]
  exact ⟨⟨by omega,by omega,supply,enough⟩,(show P.T w ≤ K*2^w by omega).trans (Nat.mul_le_mul_left _ n2)⟩

end PopRAM.Slow

set_option autoImplicit false
namespace PopRAM.Slow.Hand
variable {I O K C : Type} {go : Machine C (Hand I O K)} {goal : C → Multiset (Hand I O K) → Prop}
    {k : ℕ} {c : C}

def takeRaw (g : Option I → C) : Hand I O K → Option (C × Hand I O K)
  | .raw i => some (g i,spare)
  | _ => none

/-- Every possible next label is charged once, regardless of the order of meetings. -/
theorem pick (s : Multiset (Option I)) (pos : 0 < s.card) (extra : Multiset (Hand I O K))
    (no : ∀ i, raw i ∉ extra) (g : Option I → C) (act : go c = takeRaw g)
    (next : ∀ i t, s = i ::ₘ t → Wins go goal k (g i) (spare ::ₘ (t.map raw + extra))) :
    Wins go goal (k+1) c (s.map raw + extra) := by
  apply Wins.ask
  · obtain ⟨x,hx⟩ := Multiset.card_pos_iff_exists_mem.mp pos
    exact ⟨raw x,Multiset.mem_add.mpr (.inl (Multiset.mem_map_of_mem _ hx)),by simp [act,takeRaw]⟩
  intro x t d y eq play
  rw [act] at play
  cases x <;> try contradiction
  rename_i i
  simp [takeRaw] at play; obtain ⟨rfl,rfl⟩ := play
  have h : raw i ∈ s.map raw + extra := by rw [eq]; simp
  obtain ⟨j,hj,e⟩ := Multiset.mem_map.mp ((Multiset.mem_add.mp h).resolve_right (no i))
  cases e
  obtain ⟨r,er⟩ := Multiset.exists_cons_of_mem hj
  rw [er,Multiset.map_cons,Multiset.cons_add] at eq
  rw [←(Multiset.cons_inj_right _).mp eq]; exact next _ _ er

private theorem noRaw [Fintype K] (F : K → Bool) (i : Option I) :
    (raw i : Hand I O K) ∉ bank F := by simp [bank]

def pile (s : Multiset (Option I)) (q : ℕ) (u : Option I) (v : Option O) : Multiset (Hand I O K) :=
  s.map raw + Multiset.replicate q spare + (reader u ::ₘ printer v ::ₘ 0)

theorem pile_clean (s : Multiset (Option I)) (q : ℕ) (u : Option I) (v : Option O) :
    Clean (K := K) (pile s q u v) := by
  intro x hx; simp only [pile,Multiset.mem_add,Multiset.mem_map,Multiset.mem_replicate,
    Multiset.mem_cons,Multiset.notMem_zero,or_false] at hx
  rcases hx with (⟨i,_,rfl⟩|⟨_,rfl⟩)|rfl|rfl <;> rfl

theorem takePile [Fintype K] (F : K → Bool) (s : Multiset (Option I)) (pos : 0 < s.card)
    (q : ℕ) (u : Option I) (v : Option O) (g : Option I → C) (act : go c = takeRaw g)
    (next : ∀ i t, s = i ::ₘ t → Wins go goal k (g i) (bank F + pile t (q+1) u v)) :
    Wins go goal (k+1) c (bank F + pile s q u v) := by
  let extra := bank F + (Multiset.replicate q spare + (reader u ::ₘ printer v ::ₘ 0) : Multiset (Hand I O K))
  have eq (z : Multiset (Option I)) : bank F + pile z q u v = z.map raw + extra := by unfold pile extra; ac_rfl
  rw [eq]
  refine pick s pos extra ?_ g act ?_
  · intro i; simp [extra,noRaw,Multiset.mem_replicate]
  intro i t e; have h := next i t e
  rw [←eq t]; simpa only [pile,Multiset.replicate_succ,←Multiset.singleton_add,add_assoc,add_comm,add_left_comm] using h

end PopRAM.Slow.Hand

set_option autoImplicit false
namespace PopRAM.Slow
open Column Layout Hand
namespace Census
variable {w m u v : ℕ} {C : Type}

abbrev Card (m u v w : ℕ) := Hand (Fin u) (Fin v) (Keys (Address m u v) w)

/-- Count down before each census request. A borrow on zero finishes the census. -/
structure Wiring (go : Machine C (Card m u v w)) (hw : 0 < w) where
  test : ℕ → Part → C
  take : C
  inc : Fin u → ℕ → Part → C
  exit : C
  countdown : Column.Wiring go (counter hw) (Column.dec ()) test (3*w)
  branch : ∀ b, test (3*w) (.first b) = if b then take else exit
  gather : go take = takeRaw (fun i => i.elim (test 0 (.first true)) (fun j => inc j 0 (.first false)))
  update : ∀ j, Column.Wiring go (word hw) (Column.inc (.inr (.inl j))) (inc j) w
  back : ∀ j b, inc j w (.first b) = test 0 (.first true)

def data (m v w : ℕ) (count : Fin u → ℕ) : Address m u v → BitVec w
  | .inr (.inl j) => BitVec.ofNat w (count j)
  | _ => 0

private theorem succ (j : Fin u) (count : Fin u → ℕ) :
    Function.update (data m v w count) (.inr (.inl j)) (data m v w count (.inr (.inl j)) + 1) =
      data m v w (Function.update count j (count j + 1)) := by
  funext x; rcases x with i|i|i
  · simp [Function.update_apply,data]
  · by_cases e : i = j <;> simp [Function.update_apply,data,e,BitVec.ofNat_add]
  · simp [Function.update_apply,data]

variable {go : Machine C (Card m u v w)} {goal : C → Multiset (Card m u v w) → Prop}
    {hw : 0 < w} {k : ℕ}

def table (m v w : ℕ) (count : Fin u → ℕ) (left : ℕ) :=
  memory (data m v w count) (BitVec.ofNat (3*w) left)

private theorem used (s : Multiset (Option (Fin u))) (count want : Fin u → ℕ) (j : Fin u)
    (h : ∀ i, count i + (some j ::ₘ s).count (some i) = want i) :
    ∀ i, (Function.update count j (count j + 1)) i + s.count (some i) = want i := by
  intro i; have e := h i
  by_cases eq : i = j
  · subst i; rw [Multiset.count_cons_self] at e; rw [Function.update_self]; omega
  · rw [Multiset.count_cons_of_ne (by simpa using eq : some i ≠ some j)] at e
    rwa [Function.update_of_ne eq]

/-- The consumed input registers plus the unconsumed labels are the requested counts. -/
theorem run (wire : Wiring go hw) (want : Fin u → ℕ) (r : ℕ) (a : Option (Fin u)) (b : Option (Fin v))
    (finish : Wins go goal k wire.exit
      (bank (memory (data m v w want) (-1)) + pile 0 r a b))
    (s : Multiset (Option (Fin u))) (q : ℕ) (count : Fin u → ℕ) (hr : s.card + q = r)
    (small : s.card < 2^(3*w)) (h : ∀ i, count i + s.count (some i) = want i) :
    Wins go goal (k+9*w+s.card*(12*w+1)) (wire.test 0 (.first true))
      (bank (table m v w count s.card) + pile s q a b) := by
  induction s using Multiset.strongInductionOn generalizing count q with
  | _ s ih =>
    let F := data m v w count
    let x := BitVec.ofNat (3*w) s.card
    have hw' : 0 < 3*w := by omega
    have flag : BitVec.carry (3*w) x (~~~1) true = decide (0 < s.card) := by
      rw [dec_flag hw']; simp [x,Nat.mod_eq_of_lt small]
    rw [show k+9*w+s.card*(12*w+1) = (k+s.card*(12*w+1))+3*(3*w) by omega]
    refine Column.execute (pile_clean s q a b) (fun _ => x) (countdown hw F) (Column.dec ()) wire.test
      wire.countdown _ _ (dec_ok () _) ?_
    rw [wire.branch,flag]
    change Wins _ _ _ _ (bank (memory F (x - 1)) + _)
    by_cases pos : 0 < s.card
    · rw [if_pos (decide_eq_true pos)]
      obtain ⟨l,el⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
      have sub : x - 1 = BitVec.ofNat (3*w) l := by unfold x; rw [el]; exact dec_word l (by omega)
      rw [sub,el,Nat.succ_mul,←Nat.add_assoc,←Nat.add_assoc]
      apply takePile _ s pos _ _ _ _ wire.gather
      intro i t eq
      have et : t.card = l := by rw [eq,Multiset.card_cons] at el; omega
      have below : t < s := by rw [eq]; exact Multiset.lt_cons_self _ _
      have balance : t.card + (q+1) = r := by omega
      have fit : t.card < 2^(3*w) := by omega
      rw [←et]
      cases i with
      | none =>
        have h' : ∀ i, count i + t.count (some i) = want i := by
          intro i; simpa [eq] using h i
        exact (ih t below (q+1) count balance fit h').mono (by omega)
      | some j =>
        have next := ih t below (q+1) _ balance fit (used t count want j (by rw [←eq]; exact h))
        rw [show k+t.card*(12*w+1)+12*w = (k+9*w+t.card*(12*w+1))+3*w by omega]
        refine Column.execute (pile_clean t (q+1) a b) F (words hw (BitVec.ofNat (3*w) t.card)) _ _ (wire.update j)
          _ _ (inc_ok _ _) ?_
        rw [wire.back]; unfold F; simp only [Column.inc,Column.arith,succ]; exact next
    · have zero : s = 0 := Multiset.card_eq_zero.mp (by omega)
      subst s; simp at hr h; subst q
      have e : count = want := funext h
      subst count; simpa [F,x] using finish

end Census
end PopRAM.Slow

set_option autoImplicit false
namespace PopRAM.Slow
open Hand Finset
variable {n u v m w : ℕ}

def labels (lab : Fin n → Option (Fin u)) := univ.val.map lab

theorem counts (lab : Fin n → Option (Fin u)) (k : Fin u → ℕ) (h : HasCounts lab k) (j : Fin u) :
    (labels lab).count (some j) = k j := by
  rw [←h j,labels,Multiset.count_eq_card_filter_eq,Multiset.filter_map,Multiset.card_map]
  have eq : univ.filter ((some j = ·) ∘ lab) = univ.filter (fun i => lab i = some j) := by
    ext; simp [eq_comm]
  exact congrArg Finset.card eq

theorem divide (lab : Fin n → Option (Fin u)) (k : Fin u → ℕ) (h : HasCounts lab k) (B : ℕ)
    (space : B+1 + (∑ j, k j) ≤ n) :
    ∃ s : Multiset (Option (Fin u)), labels lab = Multiset.replicate (B+1) none + s ∧
      s.card = n-1-B ∧ ∀ j, s.count (some j) = k j := by
  have all : (∑ i, (labels lab).count i) = n := by
    rw [Multiset.sum_count_eq_card (by simp),labels,Multiset.card_map]; simp
  rw [Fintype.sum_option] at all
  simp_rw [counts lab k h] at all
  have le : Multiset.replicate (B+1) none ≤ labels lab :=
    Multiset.le_count_iff_replicate_le.mp (by omega)
  obtain ⟨s,e⟩ := exists_add_of_le le
  refine ⟨s,e,?_,?_⟩
  · have card := congrArg Multiset.card e
    simp [labels] at card; omega
  · intro j; have eq := counts lab k h j; rw [e,Multiset.count_add,Multiset.count_replicate] at eq; simpa using eq

theorem labelTransfer {C K : Type} {go : Machine C (Hand (Fin u) (Fin v) K)}
    {goal : C → Multiset (Hand (Fin u) (Fin v) K) → Prop} {k : ℕ}
    (pc : Option (Fin u) → C) (born : ∀ i, go (pc (some i)) = fill (pc none) (raw (some i)))
    (lab : Fin n → Option (Fin u)) (a : Fin n) (B) (s : Multiset (Option (Fin u)))
    (e : labels lab = Multiset.replicate (B+1) none + s)
    (finish : Wins go goal k (pc none) (Multiset.replicate B (raw none) + s.map raw)) :
    Wins go goal (k+1) (pc (lab a)) (bench a (raw ∘ lab)) := by
  apply transfer pc born _ _ B _ _ finish
  have eq := congrArg (Multiset.map (raw (O := Fin v) (K := K))) e
  rw [Multiset.map_add,Multiset.map_replicate,labels,Multiset.map_map] at eq
  change (raw ∘ lab) a ::ₘ _ = _
  rw [←eq,bench,←Multiset.map_cons,←Finset.insert_val_of_notMem (notMem_erase _ _),Finset.insert_erase (mem_univ _)]

noncomputable def kit {K : Type} [Fintype K] (F : K → Bool) (a : Option (Fin u)) (b : Option (Fin v)) : List (Hand (Fin u) (Fin v) K) :=
  reader a :: printer b :: (Finset.univ.toList.map fun i => cell i (F i))

theorem lengthKit {K : Type} [Fintype K] (F : K → Bool) (a : Option (Fin u)) (b : Option (Fin v)) :
    (kit F a b).length = Fintype.card K + 2 := by simp [kit]

theorem kitInit {K : Type} [Fintype K] (F : K → Bool) (a : Option (Fin u)) (b : Option (Fin v))
    (s : Multiset (Option (Fin u))) :
    (kit F a b : Multiset _) + s.map raw = bank F + pile s 0 a b := by
  simp only [kit,←Multiset.cons_coe,←Multiset.map_coe,Finset.coe_toList,bank,pile,Multiset.replicate_zero,←Multiset.singleton_add,add_zero]; ac_rfl

end PopRAM.Slow

set_option autoImplicit false
namespace PopRAM.Slow
open Hand

namespace Column
variable {I O K D C : Type} [DecidableEq K] {w : ℕ}

def reply (loc : D → ℕ → K) (op : Column D) (pc : ℕ → Part → C) (i : ℕ) :
    Part → Hand I O K → Option (C × Hand I O K)
  | .first carry => tap (loc op.x i) (fun b => (pc i (.second carry b),b))
  | .second carry left => tap (loc op.y i) (fun b =>
      let out := op.op i carry left b
      (pc i (.last out.1 out.2),b))
  | .last carry result => tap (loc op.dst i) (fun _ => (pc (i+1) (.first carry),result))

def place (active : Fin w → Part → C) (after : Bool → C) (i : ℕ) (p : Part) : C :=
  if h : i < w then active ⟨i,h⟩ p else after (match p with | .first c => c | _ => false)

theorem place_stop (active : Fin w → Part → C) (after : Bool → C) (c) :
    place active after w (.first c) = after c := by simp [place]

theorem setup (go : Machine C (Hand I O K)) (loc : D → ℕ → K) (op : Column D)
    (active : Fin w → Part → C) (after : Bool → C)
    (rule : ∀ i p, go (active i p) = reply loc op (place active after) i.val p) :
    Wiring go loc op (place active after) w := by
  constructor
  · intro i lt c; simp only [place,dif_pos lt,rule,reply]
  · intro i lt c a; simpa only [place,dif_pos lt,reply] using rule ⟨i,lt⟩ (.second c a)
  · intro i lt c r; simpa only [place,dif_pos lt,reply] using rule ⟨i,lt⟩ (.last c r)

end Column

/-- A transition that only changes control uses the next arbitrary responder. -/
def jump {C R : Type} (d : C) (x : R) := some (d,x)

theorem Wins.jump {C R : Type} {go : Machine C R} {goal : C → Multiset R → Prop}
    {c d : C} {k : ℕ} {s : Multiset R} (pos : 0 < s.card) (act : go c = Slow.jump d)
    (later : Wins go goal k d s) : Wins go goal (k+1) c s := by
  obtain ⟨x,hx⟩ := Multiset.card_pos_iff_exists_mem.mp pos
  refine .ask ⟨x,hx,by simp [act,Slow.jump]⟩ ?_
  intro z t a b eq e; rw [act,Slow.jump] at e; cases e; rw [←eq]; exact later

end PopRAM.Slow

set_option autoImplicit false
namespace PopRAM.Slow
open Hand Column Layout

/-- The opcode fixes direct operands. A copy holds at most one computed address. -/
inductive CPU (L m u v w : ℕ) where
  | fetch (ip : Fin (L+1))
  | indirect (ip : Fin (L+1)) (i : Fin w) (value : Fin (m+1))
  | pass (ip : Fin (L+1)) (dynamic : Option (Address m u v)) (i : Fin w) (part : Part)
  deriving Fintype, DecidableEq

namespace CPU
variable {m u v w L : ℕ} {C : Type}

def pc (L i : ℕ) : Fin (L+1) := ⟨min L i,by omega⟩
def index (n i : ℕ) : Option (Fin n) := if lt : i < n then some ⟨i,lt⟩ else none

def direct (r : ℕ) : Option (Address m u v) := (index m r).map Sum.inl

def job (w : ℕ) (I : Instr) (d : Option (Address m u v)) : Option (Column (Address m u v)) := do
  match I with
  | .load z r => return Column.load (BitVec.ofInt w z) (← direct r)
  | .add x y r => return Column.add (← direct x) (← direct y) (← direct r)
  | .sub x y r => return Column.sub (← direct x) (← direct y) (← direct r)
  | .copyInd _ r | .read r => return Column.copy (← d) (← direct r)
  | .storeInd x _ | .print x => return Column.copy (← direct x) (← d)
  | .jge _ _ => none

def carryIn : Instr → Bool
  | .sub .. => true
  | _ => false

def pointer : Instr → ℕ
  | .copyInd x _ | .storeInd _ x | .jge x _ => x
  | _ => 0

def cursorRead (f : Fin u → C) : Census.Card m u v w → Option (C × Census.Card m u v w)
  | .reader (some i) => some (f i,.reader (index u (i.val+1)))
  | _ => none

def cursorPrint (f : Fin v → C) : Census.Card m u v w → Option (C × Census.Card m u v w)
  | .printer (some i) => some (f i,.printer (index v (i.val+1)))
  | _ => none

variable (hw : 0 < w) (code : List Instr) (inject : CPU code.length m u v w → C) (exit : C)

abbrev CPUOf (code : List Instr) (m u v w) := CPU code.length m u v w

def enter (i : ℕ) := inject (.fetch (pc code.length i))

def pipe (ip : Fin (code.length+1)) (d : Option (Address m u v)) :=
  place (fun i p => inject (.pass ip d i p)) (fun _ => enter code inject (ip.val+1))

def seek (ip : Fin (code.length+1)) (i value : ℕ) : C :=
  if lt : i < w then inject (.indirect ip ⟨i,lt⟩ (pc m value))
  else pipe code inject ip (direct value) 0 (.first false)

def ask (ip : Fin (code.length+1)) (I : Instr) : Census.Card m u v w → Option (C × Census.Card m u v w) :=
  match I with
  | .copyInd .. | .storeInd .. => jump (seek code inject ip 0 0)
  | .read _ => cursorRead (fun i => pipe code inject ip (some (.inr (.inl i))) 0 (.first false))
  | .print _ => cursorPrint (fun i => pipe code inject ip (some (.inr (.inr i))) 0 (.first false))
  | .jge r z => match direct (m := m) (u := u) (v := v) r with
    | some d => tap (word hw d (w-1)) (fun b => (enter code inject (if b then ip.val+1 else z),b))
    | none => fun _ => none
  | _ => jump (pipe code inject ip none 0 (.first (carryIn I)))

def cpu : CPUOf code m u v w → Census.Card m u v w → Option (C × Census.Card m u v w)
  | .fetch ip => match code[ip.val]? with
    | none => jump exit
    | some I => ask hw code inject ip I
  | .pass ip d i p => match code[ip.val]?.bind (fun I => job w I d) with
    | none => fun _ => none
    | some op => reply (word hw) op (pipe code inject ip d) i.val p
  | .indirect ip i value => match code[ip.val]?.bind (fun I => direct (m := m) (u := u) (v := v) (pointer I)) with
    | none => fun _ => none
    | some d => tap (word hw d i.val) (fun b =>
        (seek code inject ip (i.val+1) (value.val + if b then 2^i.val else 0),b))

end CPU
end PopRAM.Slow

set_option autoImplicit false
namespace PopRAM.Slow.CPU
open Hand Layout
variable {m u v w : ℕ} {C : Type} {go : Machine C (Census.Card m u v w)}
    {goal : C → Multiset (Census.Card m u v w) → Prop} {code : List Instr} {hw : 0 < w}
    {inject : CPUOf code m u v w → C} {exit : C}

def ImplementsCPU (go : Machine C (Census.Card m u v w)) (hw : 0 < w) (code : List Instr)
    (inject : CPUOf code m u v w → C) (exit : C) := ∀ a, go (inject a) = cpu hw code inject exit a

variable (wire : ImplementsCPU go hw code inject exit)
include wire

theorem dispatch {i : ℕ} {I : Instr} (lt : i < code.length) (ins : code[i]? = some I) :
    go (enter code inject i) = ask hw code inject (pc code.length i) I := by
  have e : (pc code.length i).val = i := min_eq_right lt.le
  rw [enter,wire,cpu]; simp only [e,ins]

theorem loaded (ip : Fin (code.length+1)) {I : Instr} (ins : code[ip.val]? = some I)
    {d : Option (Address m u v)} {op : Column (Address m u v)} (jobEq : job w I d = some op) :
    Column.Wiring go (word hw) op (pipe code inject ip d) w := by
  apply Column.setup; intro i p
  rw [wire,cpu]; simp only [ins,Option.bind_some,jobEq]; rfl

omit wire in
private theorem part (x : BitVec w) (i : ℕ) :
    x.toNat % 2^(i+1) = x.toNat % 2^i + (if x.getLsbD i then 2^i else 0) := by
  rw [Nat.mod_pow_succ,←Nat.toNat_testBit]
  change _ + _ * (x.getLsbD i).toNat = _
  cases x.getLsbD i <;> simp

omit wire in
theorem ptr {x : BitVec w} {b : ℕ} (e : addr m x = some b) : x.toNat = b ∧ b < m := by
  unfold addr at e; split at e
  · rename_i ok; cases e
    cases sign : x.msb with
    | true => exact False.elim ((BitVec.toInt_neg_of_msb_true sign).not_ge ok.1)
    | false => rw [BitVec.toInt_eq_toNat_of_msb sign] at ok ⊢; omega
  · contradiction

theorem walk {s : Multiset (Census.Card m u v w)} (clean : Clean s) (F : Address m u v → BitVec w)
    (ip : Fin (code.length+1)) {I : Instr} (ins : code[ip.val]? = some I)
    (p : Address m u v) (src : direct (pointer I) = some p) (b k : ℕ) (ok : addr m (F p) = some b)
    (after : Wins go goal k (pipe code inject ip (direct b) 0 (.first false)) (bank (memory F (-1)) + s)) :
    Wins go goal (k+w) (seek code inject ip 0 0) (bank (memory F (-1)) + s) := by
  have fit := ptr ok
  let x := F p
  let pre := fun i : ℕ => x.toNat % 2^i
  have loop (l i : ℕ) (e : i+l = w) : Wins go goal (k+l) (seek code inject ip i (pre i))
      (bank (memory F (-1)) + s) := by
    induction l generalizing i with
    | zero =>
      rw [Nat.add_zero] at e; subst i
      have q : pre w = b := (Nat.mod_eq_of_lt x.isLt).trans fit.1
      rw [q,seek,dif_neg (by omega)]; exact after
    | succ l ih =>
      have lt : i < w := by omega
      have bnd : (pc m (pre i)).val = pre i := min_eq_right ((Nat.mod_le _ _).trans (fit.1.le.trans fit.2.le))
      rw [seek,dif_pos lt, Nat.add_succ]
      have rule := wire (.indirect ip ⟨i,lt⟩ (pc m (pre i)))
      rw [cpu] at rule; simp only [ins,Option.bind_some,src,bnd] at rule
      apply Hand.read clean _ _ _ rule
      have bit : memory F (-1) (word hw p i) = x.getLsbD i := (words hw (-1)).read F p i lt
      rw [bit]; exact (show Wins go goal (k+l) (seek code inject ip (i+1) (pre i + if x.getLsbD i then 2^i else 0))
        (bank (memory F (-1)) + s) by rw [show pre i + (if x.getLsbD i then 2^i else 0) = pre (i+1) from (part x i).symm]; exact ih (i+1) (by omega))
  simpa [pre,Nat.mod_one] using loop w 0 (by omega)

end PopRAM.Slow.CPU

set_option autoImplicit false
namespace PopRAM.Slow.CPU
open Hand Layout
variable {m u v w k r : ℕ} {C : Type} {go : Machine C (Census.Card m u v w)}
    {goal : C → Multiset (Census.Card m u v w) → Prop} {c : C}

abbrev store (r a b : ℕ) (F : Address m u v → BitVec w) : Multiset (Census.Card m u v w) :=
  bank (memory F (-1)) + pile 0 r (index u a) (index v b)

private theorem shiftR (F : Address m u v → BitVec w) (a b : ℕ) :
    store r a b F = reader (index u a) ::ₘ (printer (index v b) ::ₘ
      (bank (memory F (-1)) + Multiset.replicate r spare)) := by
  simp only [store,pile,Multiset.map_zero,zero_add,←Multiset.singleton_add,add_zero]; ac_rfl

private theorem shiftP (F : Address m u v → BitVec w) (a b : ℕ) :
    store r a b F = printer (index v b) ::ₘ (reader (index u a) ::ₘ
      (bank (memory F (-1)) + Multiset.replicate r spare)) := by
  rw [shiftR,Multiset.cons_swap]

theorem advanceR (F : Address m u v → BitVec w) (a b : ℕ) (lt : a < u)
    (f : Fin u → C) (act : go c = cursorRead f)
    (after : Wins go goal k (f ⟨a,lt⟩) (store r (a+1) b F)) :
    Wins go goal (k+1) c (store r a b F) := by
  rw [shiftR] at after ⊢; rw [index,dif_pos lt]
  apply Wins.only _ _ after
  · rw [act]; rfl
  intro z hz; rw [act]; cases z <;> simp [cursorRead,bank,Multiset.mem_replicate] at hz ⊢

theorem advanceP (F : Address m u v → BitVec w) (a b : ℕ) (lt : b < v)
    (f : Fin v → C) (act : go c = cursorPrint f)
    (after : Wins go goal k (f ⟨b,lt⟩) (store r a (b+1) F)) :
    Wins go goal (k+1) c (store r a b F) := by
  rw [shiftP] at after ⊢; rw [index,dif_pos lt]
  apply Wins.only _ _ after
  · rw [act]; rfl
  intro z hz; rw [act]; cases z <;> simp [cursorPrint,bank,Multiset.mem_replicate] at hz ⊢

theorem progress (F : Address m u v → BitVec w) (a b : ℕ) : 0 < (store r a b F).card := by
  rw [shiftR,Multiset.card_cons]; omega

end PopRAM.Slow.CPU

set_option autoImplicit false
namespace PopRAM.Slow.CPU
variable {m u v w : ℕ} {k : Fin u → ℕ} {s : MState w} {code : List Instr}

/-- A total projection of the RAM configuration; unwritten output slots are zero. -/
def mirror (m v : ℕ) (k : Fin u → ℕ) (s : MState w) : Address m u v → BitVec w
  | .inl j => s.reg j.val
  | .inr (.inl i) => BitVec.ofNat w (k i)
  | .inr (.inr j) => BitVec.ofInt w (s.output.getD j.val 0)

theorem initial (k : Fin u → ℕ) (m v w : ℕ) :
    mirror m v k (MState.init (w := w) (List.ofFn k)) = Census.data m v w k := by
  funext d; rcases d with i|i|i <;> simp [mirror,Census.data,MState.init,List.getD]

theorem setWord (k : Fin u → ℕ) (s : MState w) (v : ℕ) {r} (lt : r < m) (z : BitVec w) :
    mirror m v k (s.set r z) = Function.update (mirror m v k s) (.inl ⟨r,lt⟩) z := by
  funext d; rcases d with i|i|i <;> simp [mirror,MState.set,Function.update_apply,Fin.ext_iff]

theorem printWord (k : Fin u → ℕ) (s : MState w) (m : ℕ) (lt : s.nPrint < v)
    (len : s.output.length = s.nPrint) (z : BitVec w) :
    mirror m v k {s with output := s.output ++ [z.toInt]} =
      Function.update (mirror m v k s) (.inr (.inr ⟨s.nPrint,lt⟩)) z := by
  funext d; rcases d with i|i|i
  · rfl
  · rfl
  simp only [mirror,Function.update_apply,Sum.inr.injEq,Fin.ext_iff]
  rcases lt_trichotomy i.val s.nPrint with l|e|g
  · rw [if_neg l.ne]; simp [List.getD,List.getElem?_append_left (show i.val < s.output.length by omega)]
  · rw [if_pos e,e,←len]; simp [List.getD]
  · rw [if_neg g.ne']; simp [List.getD,List.getElem?_eq_none (show (s.output ++ [z.toInt]).length ≤ i.val by simp; omega),
      List.getElem?_eq_none (show s.output.length ≤ i.val by omega)]

structure Valid (k : Fin u → ℕ) (s : MState w) : Prop where
  input : s.input = (List.ofFn k).drop s.nRead
  output : s.output.length = s.nPrint

theorem Valid.next (valid : Valid k s) {z : MState w} (before : s.ip < code.length)
    (act : ramStep code m s = some z) : Valid k z ∧ s.nRead ≤ z.nRead ∧ s.nPrint ≤ z.nPrint := by
  have inp := valid.input; have out := valid.output
  rw [ramStep,List.getElem?_eq_getElem before] at act
  split at act <;> repeat' split at act
  all_goals cases act
  all_goals refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> simp [MState.set,MState.nextRAM,inp,out]
  all_goals first | (rename_i _ _ h; rw [←List.drop_drop,←inp,h]; rfl) | omega

theorem Valid.head (valid : Valid k s) {x : ℕ} {tail : List ℕ} (e : s.input = x :: tail) :
    ∃ lt : s.nRead < u, x = k ⟨s.nRead,lt⟩ := by
  have eq := valid.input.symm.trans e
  have lt : s.nRead < u := by have h := congrArg List.length eq; simp at h; omega
  have head := congrArg (fun l => l[0]?) eq
  simp [List.getElem?_drop,lt] at head
  exact ⟨lt,head.symm⟩

end PopRAM.Slow.CPU

set_option autoImplicit false
namespace PopRAM.Slow.CPU
variable {m u v w r : ℕ} {C : Type} {go : Machine C (Census.Card m u v w)}
    {goal : C → Multiset (Census.Card m u v w) → Prop}

/-- Continuation form of the simulation invariant. The time budget is debited at the
end of each successful instruction, not on the padding used by `runSteps`. -/
def Runs (go : Machine C (Census.Card m u v w)) (goal : C → Multiset (Census.Card m u v w) → Prop)
    (code : List Instr) (inject : CPUOf code m u v w → C) (r : ℕ) (input : Fin u → ℕ) (s : MState w) (b : ℕ) :=
  Wins go goal b (enter code inject s.ip) (store r s.nRead s.nPrint (mirror m v input s))

theorem inductionOn {code : List Instr} {input : Fin u → ℕ} {s : MState w} {k : ℕ}
    {inject : CPUOf code m u v w → C}
    (done : runSteps w code m (List.ofFn input) (tally s) = some s) (pr : s.nPrint ≤ v)
    (finish : Valid input s → Runs go goal code inject r input s k)
    (stepper : ∀ y z b, Valid input y → y.ip < code.length → ramStep code m y = some z → z.nPrint ≤ v →
      Runs go goal code inject r input z b → Runs go goal code inject r input y (b+(4*w+1))) :
    Runs go goal code inject r input (MState.init (List.ofFn input)) (k+tally s*(4*w+1)) := by
  let sim (s : MState w) : Prop := Valid input s ∧ ∀ b, s.nPrint ≤ v → Runs go goal code inject r input s b →
    Runs go goal code inject r input (MState.init (List.ofFn input)) (b+tally s*(4*w+1))
  have base : sim (MState.init (List.ofFn input)) := by
    refine ⟨⟨rfl,rfl⟩,?_⟩; intro b _ h; simpa [tally,MState.init] using h
  have step (y z) (ih : sim y) (lt : y.ip < code.length) (act : ramStep code m y = some z) : sim z := by
    obtain ⟨val,_,le⟩ := ih.1.next lt act
    refine ⟨val,?_⟩; intro b cap win
    have inductionStep := ih.2 _ (le.trans cap) (stepper y z b ih.1 lt act cap win)
    rw [active lt act,Nat.succ_mul]; convert inductionStep using 1; omega
  have endSim := execute_to done sim base step
  exact endSim.2 k pr (finish endSim.1)

end PopRAM.Slow.CPU

set_option autoImplicit false
namespace PopRAM.Slow.Emit
open Hand Layout Census
variable {m u v w k : ℕ} {C : Type} {go : Machine C (Card m u v w)} {hw : 0 < w}
    {goal : C → Multiset (Card m u v w) → Prop}

def give (j : Fin v) (d : C) : Card m u v w → Option (C × Card m u v w)
  | .spare => some (d,output j)
  | _ => none

structure Wiring (go : Machine C (Card m u v w)) (hw : 0 < w) where
  stop : C
  test : Fin v → ℕ → Part → C
  ready : Fin v → C
  decrement : ∀ j, Column.Wiring go (word hw) (Column.dec (.inr (.inr j))) (test j) w
  branch : ∀ j b, test j w (.first b) = if b then ready j else
    (CPU.index v (j.val+1)).elim stop (fun i => test i 0 (.first true))
  emit : ∀ j, go (ready j) = give j (test j 0 (.first true))
  frozen : ∀ x, go stop x = none

def stage (wire : Wiring go hw) (i : ℕ) :=
  (CPU.index v i).elim wire.stop (fun j => wire.test j 0 (.first true))

def extra (u : ℕ) (r : ℕ) (out : Multiset (Fin v)) : Multiset (Card m u v w) :=
  out.map output + pile 0 r none none

def resident (F : Address m u v → BitVec w) (r : ℕ) (out : Multiset (Fin v)) :=
  bank (memory F (-1)) + extra u r out

private theorem clean (r : ℕ) (out : Multiset (Fin v)) : Clean (extra (m := m) (w := w) u r out) := by
  intro z hz; rcases Multiset.mem_add.mp hz with e|e
  · obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp e; rfl
  · exact pile_clean _ _ _ _ z e

private theorem exchange (wire : Wiring go hw) (j : Fin v) (F : Address m u v → BitVec w)
    (r : ℕ) (out : Multiset (Fin v))
    (after : Wins go goal k (wire.test j 0 (.first true)) (resident F r (j ::ₘ out))) :
    Wins go goal (k+1) (wire.ready j) (resident F (r+1) out) := by
  simp only [resident,extra,pile,Multiset.replicate_succ,Multiset.map_cons,Multiset.cons_add,Multiset.add_cons] at after ⊢
  rw [Multiset.cons_swap (printer none),Multiset.cons_swap (reader none)] at after ⊢
  refine Wins.only ?_ ?_ after
  · rw [wire.emit]; rfl
  intro x _ e; rw [wire.emit] at e; cases x <;> first | rfl | contradiction

def addr (j : Fin v) : Address m u v := .inr (.inr j)

theorem drain (wire : Wiring go hw) (j : Fin v) (z : ℕ) (fit : z < 2^w) (F : Address m u v → BitVec w)
    (r : ℕ) (out : Multiset (Fin v))
    (later : Wins go goal k (stage wire (j.val+1)) (resident (Function.update F (addr j) (-1)) r
       (Multiset.replicate z j + out))) :
    Wins go goal (k+3*w+z*(3*w+1)) (wire.test j 0 (.first true))
      (resident (Function.update F (addr j) (BitVec.ofNat w z)) (r+z) out) := by
  induction z generalizing out with
  | zero =>
    simp only [zero_mul,Nat.add_zero,Multiset.replicate_zero,zero_add] at later ⊢
    let G := Function.update F (addr j) (BitVec.ofNat w 0)
    apply Column.execute (clean r out) G (words hw (-1)) _ _ (wire.decrement j) _ _ (Column.dec_ok (addr j) G)
    rw [wire.branch,Column.dec_flag hw]; simp [G,addr,words,stage,resident,Column.dec,Column.arith] at later ⊢; exact later
  | succ z ih =>
    let G := Function.update F (addr j) (BitVec.ofNat w (z+1))
    have visit := ih (by omega) (j ::ₘ out) (by simpa [Multiset.replicate_succ,Multiset.cons_add,Multiset.add_cons] using later)
    rw [show k+3*w+(z+1)*(3*w+1) = (k+3*w+z*(3*w+1)+1)+3*w by ring]
    apply Column.execute (clean (r+(z+1)) out) G (words hw (-1)) _ _ (wire.decrement j) _ _ (Column.dec_ok (addr j) G)
    rw [wire.branch,Column.dec_flag hw]
    have eq : G (addr j) = BitVec.ofNat w (z+1) := Function.update_self _ _ _
    rw [eq,Column.dec_word z fit]
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit,Nat.succ_pos,decide_true,if_true,G,addr,Column.dec,Column.arith,Function.update_idem]
    exact exchange wire j _ _ out visit

end PopRAM.Slow.Emit

set_option autoImplicit false
namespace PopRAM.Slow.Emit
open Hand Layout Census
variable {m u v w : ℕ} {C : Type} {go : Machine C (Card m u v w)} {hw : 0 < w}

def final (go : Machine C (Card m u v w)) (want : Fin v → ℕ) (d : C) (s : Multiset (Card m u v w)) :=
  (∀ x ∈ s,go d x = none) ∧ ∀ j, (s.filter (fun x => label x = some j)).card = want j

private theorem count (F : Address m u v → BitVec w) (r : ℕ) (out : Multiset (Fin v)) (j : Fin v) :
    ((resident F r out).filter (fun x => label x = some j)).card = out.count j := by
  have zero : (bank (I := Fin u) (O := Fin v) (memory F (-1))).filter (fun x => label x = some j) = 0 := by
    rw [Multiset.filter_eq_nil]; intro x hx; cases x <;> simp [bank,label] at hx ⊢
  have no : (pile (K := Keys (Address m u v) w) 0 r (none : Option (Fin u)) (none : Option (Fin v))).filter
      (fun x => label x = some j) = 0 := by
    rw [Multiset.filter_eq_nil]; intro x hx; cases x <;> simp [pile,label,Multiset.mem_replicate] at hx ⊢
  rw [resident,extra,Multiset.filter_add,Multiset.filter_add,zero,no,zero_add,add_zero,Multiset.filter_map,
    Multiset.card_map,Multiset.count_eq_card_filter_eq]
  simp [Function.comp_def,label,eq_comm]

private theorem space (s : Multiset (Fin v)) (want : Fin v → ℕ) (cap : ∀ j, s.count j ≤ want j) :
    s.card ≤ ∑ j, want j := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => cap j)
  rw [Multiset.sum_count_eq_card (by simp)] at h; exact h

theorem all (wire : Wiring go hw) (want : Fin v → ℕ) (fit : ∀ j, want j < 2^w)
    (i l : ℕ) (idx : i+l = v) (F : Address m u v → BitVec w) (r : ℕ) (out : Multiset (Fin v))
    (pre : ∀ j, out.count j = if j.val < i then want j else 0)
    (post : ∀ j, i ≤ j.val → F (addr j) = BitVec.ofNat w (want j))
    (cap : (∑ j, want j) ≤ r+out.card) :
    Wins go (final go want) (l*(3*w)+r*(3*w+1)) (stage wire i) (resident F r out) := by
  induction l generalizing i F r out with
  | zero =>
    have e : CPU.index v i = none := by simp [CPU.index,show ¬ i < v by omega]
    rw [stage,e]; apply Wins.done
    exact ⟨fun _ _ => wire.frozen _,fun j => by rw [count,pre,if_pos (by omega)]⟩
  | succ l ih =>
    let j : Fin v := ⟨i,by omega⟩
    have ej : j.val = i := rfl
    let more := Multiset.replicate (want j) j + out
    have add : more.card = want j + out.card := by simp [more]
    have next (b : Fin v) : more.count b = if b.val < j.val+1 then want b else 0 := by
      by_cases eq : b = j
      · subst b; simp [more,pre,ej]
      · have ne := mt Fin.ext eq
        simp [more,pre,Multiset.count_replicate,Multiset.mem_replicate,eq,Ne.symm eq,show b.val < j.val+1 ↔ b.val < i by omega]
    have le : want j ≤ r := by
      have h := space more want (fun b => by rw [next]; split <;> omega)
      omega
    let z := r-want j
    have split : r = z+want j := by unfold z; omega
    have suffix (b : Fin v) (h : j.val+1 ≤ b.val) :
        (Function.update F (addr j) (-1)) (addr b) = BitVec.ofNat w (want b) := by
      have ne : b ≠ j := by intro e; subst b; omega
      rw [Function.update_of_ne (by simp [addr,ne]),post b (by omega)]
    have later := ih (j.val+1) (by omega) _ z more next suffix (by omega)
    have step := drain wire j (want j) (fit j) F z out later
    rw [←post j (by omega),Function.update_eq_self,←split] at step
    have e : CPU.index v i = some j := by simp [CPU.index,j,show i<v by omega]
    rw [stage,e]; apply step.mono; rw [split]; exact le_of_eq (by ring)

end PopRAM.Slow.Emit

set_option autoImplicit false
namespace PopRAM.Slow
open Hand Layout Census Column

abbrev slots (m u v w : ℕ) := Fintype.card (Keys (Address m u v) w) + 2

inductive Control (L m u v w : ℕ) where
  | transfer (i : Fin u)
  | reserve (i : Fin (slots m u v w))
  | check (i : Fin (3*w)) (p : Part)
  | take
  | inc (j : Fin u) (i : Fin w) (p : Part)
  | compute (x : CPU L m u v w)
  | dec (j : Fin v) (i : Fin w) (p : Part)
  | pay (j : Fin v)
  | stop
  deriving Fintype, DecidableEq

noncomputable section
namespace Control
variable {m u v w : ℕ} (code : List Instr) (hw : 0 < w) (r : ℕ)

abbrev State (code : List Instr) (m u v w : ℕ) := Control code.length m u v w

def checkAt : ℕ → Part → State code m u v w :=
  place check (fun b => if b then take else compute (.fetch (CPU.pc code.length 0)))

def incAt (j : Fin u) : ℕ → Part → State code m u v w :=
  place (inc j) (fun _ => checkAt code 0 (.first true))

def enter (i : ℕ) : State code m u v w :=
  if h : i < slots m u v w then reserve ⟨i,h⟩ else checkAt code 0 (.first true)

def beginAt (j : Option (Fin u)) : State code m u v w := j.elim (enter code 0) transfer

def emission (i : ℕ) : State code m u v w :=
  (CPU.index v i).elim stop (fun j => dec j ⟨0,hw⟩ (.first true))

def decAt (j : Fin v) : ℕ → Part → State code m u v w :=
  place (dec j) (fun b => if b then pay j else emission code hw (j.val+1))

def stock (m u v w r : ℕ) : List (Card m u v w) :=
  kit (table m v w (fun _ : Fin u => 0) r) (CPU.index u 0) (CPU.index v 0)

theorem stockSize (m u v w r) : (stock m u v w r).length = slots m u v w := lengthKit ..

def go : Machine (State code m u v w) (Card m u v w)
  | .transfer i => fill (enter code 0) (.raw (some i))
  | .reserve i => fill (enter code (i.val+1)) ((stock m u v w r)[i.val]?.getD .spare)
  | .check i p => reply (counter hw) (Column.dec ()) (checkAt code) i.val p
  | .take => takeRaw (fun x => x.elim (checkAt code 0 (.first true)) (fun j => incAt code j 0 (.first false)))
  | .inc j i p => reply (word hw) (Column.inc (.inr (.inl j))) (incAt code j) i.val p
  | .compute x => CPU.cpu hw code compute (emission code hw 0) x
  | .dec j i p => reply (word hw) (Column.dec (.inr (.inr j))) (decAt code hw j) i.val p
  | .pay j => Emit.give j (decAt code hw j 0 (.first true))
  | .stop => fun _ => none

def plan (m u v : ℕ) : Plan (Fin u) (Fin v) (State code m u v w) (Card m u v w) :=
  ⟨beginAt code,raw,go code hw r,label⟩

theorem alloc : build (enter code) (stock m u v w r) (go code hw r) := by
  intro i x e
  have hi : i < slots m u v w := by rw [←stockSize m u v w r]; exact List.getElem?_eq_some_iff.mp e |>.choose
  rw [enter,dif_pos hi,go]; simp only [e,Option.getD_some]

def intake : Census.Wiring (go (m := m) (u := u) (v := v) code hw r) hw where
  test := checkAt code
  take := take
  inc := incAt code
  exit := CPU.enter code compute 0
  countdown := Column.setup _ _ _ _ _ (fun _ _ => rfl)
  branch := fun _ => place_stop _ _ _
  gather := rfl
  update := fun _ => Column.setup _ _ _ _ _ (fun _ _ => rfl)
  back := fun _ _ => place_stop _ _ _

def output : Emit.Wiring (go (m := m) (u := u) (v := v) code hw r) hw where
  stop := stop
  test := decAt code hw
  ready := pay
  decrement := fun _ => Column.setup _ _ _ _ _ (fun _ _ => rfl)
  branch := by
    intro j b; rw [decAt,place_stop]; simp only [emission]; split
    · rfl
    cases CPU.index v (j.val+1) <;> simp [decAt,place,hw]
  emit := fun _ => rfl
  frozen := fun _ => rfl

end Control
end
end PopRAM.Slow

set_option autoImplicit false
namespace PopRAM.Slow
variable {m u v w L : ℕ}

theorem workers : Fintype.card (Census.Card m u v w) ≤
    (u+1)+(1+(v+(2*((m+u+v)*w+3*w)+((u+1)+(v+1))))) := by
  let f : Option (Fin u) ⊕ Unit ⊕ Fin v ⊕ (Bool × Keys (Address m u v) w) ⊕ Option (Fin u) ⊕ Option (Fin v) → Census.Card m u v w :=
    Sum.elim Hand.raw (Sum.elim (fun _ => .spare) (Sum.elim Hand.output
      (Sum.elim (fun p => .cell p.2 p.1) (Sum.elim Hand.reader Hand.printer))))
  have surj : Function.Surjective f := by
    intro x; cases x with
    | raw i => exact ⟨.inl i,rfl⟩
    | spare => exact ⟨.inr (.inl ()),rfl⟩
    | output j => exact ⟨.inr (.inr (.inl j)),rfl⟩
    | cell i b => exact ⟨.inr (.inr (.inr (.inl (b,i)))),rfl⟩
    | reader i => exact ⟨.inr (.inr (.inr (.inr (.inl i)))),rfl⟩
    | printer j => exact ⟨.inr (.inr (.inr (.inr (.inr j)))),rfl⟩
  simpa only [Fintype.card_sum,Fintype.card_option,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,
    Fintype.card_unit,Layout.keys,add_assoc] using Fintype.card_le_of_surjective f surj

theorem chip : Fintype.card (CPU L m u v w) ≤
    L+1+((L+1)*(w*(m+1))+(L+1)*((m+(u+v)+1)*(w*Fintype.card Part))) := by
  let f : Fin (L+1) ⊕ (Fin (L+1) × Fin w × Fin (m+1)) ⊕
      (Fin (L+1) × Option (Address m u v) × Fin w × Part) → CPU L m u v w :=
    Sum.elim CPU.fetch (Sum.elim (fun t => .indirect t.1 t.2.1 t.2.2) (fun t => .pass t.1 t.2.1 t.2.2.1 t.2.2.2))
  have surj : Function.Surjective f := by
    intro x; cases x with
    | fetch i => exact ⟨.inl i,rfl⟩
    | indirect i b a => exact ⟨.inr (.inl (i,b,a)),rfl⟩
    | pass i d b p => exact ⟨.inr (.inr (i,d,b,p)),rfl⟩
  simpa [Address] using Fintype.card_le_of_surjective f surj

theorem controller : Fintype.card (Control L m u v w) ≤
    u+(slots m u v w+(3*w*Fintype.card Part+(1+(u*(w*Fintype.card Part)+
      (Fintype.card (CPU L m u v w)+(v*(w*Fintype.card Part)+(v+1))))))) := by
  let f : Fin u ⊕ Fin (slots m u v w) ⊕ (Fin (3*w) × Part) ⊕ Unit ⊕ (Fin u × Fin w × Part) ⊕
      CPU L m u v w ⊕ (Fin v × Fin w × Part) ⊕ Fin v ⊕ Unit → Control L m u v w :=
    Sum.elim Control.transfer (Sum.elim Control.reserve (Sum.elim (fun t => .check t.1 t.2)
      (Sum.elim (fun _ => .take) (Sum.elim (fun t => .inc t.1 t.2.1 t.2.2)
        (Sum.elim Control.compute (Sum.elim (fun t => .dec t.1 t.2.1 t.2.2) (Sum.elim Control.pay (fun _ => .stop))))))))
  have surj : Function.Surjective f := by
    intro x; cases x with
    | transfer i => exact ⟨.inl i,rfl⟩
    | reserve i => exact ⟨.inr (.inl i),rfl⟩
    | check i p => exact ⟨.inr (.inr (.inl (i,p))),rfl⟩
    | take => exact ⟨.inr (.inr (.inr (.inl ()))),rfl⟩
    | inc i j p => exact ⟨.inr (.inr (.inr (.inr (.inl (i,j,p))))),rfl⟩
    | compute c => exact ⟨.inr (.inr (.inr (.inr (.inr (.inl c))))),rfl⟩
    | dec i j p => exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inl (i,j,p))))))),rfl⟩
    | pay i => exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl i))))))),rfl⟩
    | stop => exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ()))))))),rfl⟩
  simpa only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit]
    using Fintype.card_le_of_surjective f surj

end PopRAM.Slow

set_option autoImplicit false
namespace PopRAM.Slow.CPU
open Hand Layout
variable {m u v w k r : ℕ} {C : Type} {go : Machine C (Census.Card m u v w)}
    {goal : C → Multiset (Census.Card m u v w) → Prop} {code : List Instr} {hw : 0 < w}
    {inject : CPUOf code m u v w → C} {exit : C}
    {input : Fin u → ℕ} {s : MState w}

def reg {x : ℕ} (lt : x < m) : Address m u v := .inl ⟨x,lt⟩

theorem direct_eq {x : ℕ} (lt : x < m) : direct (u := u) (v := v) x = some (reg lt) := by
  simp [direct,index,lt,reg]

variable (wire : ImplementsCPU go hw code inject exit)
include wire

theorem runPass {i a b : ℕ} {I : Instr} (lt : i < code.length) (ins : code[i]? = some I)
    (F : Address m u v → BitVec w) (d : Option (Address m u v)) {op : Column (Address m u v)}
    (jobEq : job w I d = some op) {z : BitVec w} {carry : ℕ → Bool} (correct : Column.Correct op F z carry)
    (after : Wins go goal k (enter code inject (i+1)) (store r a b (Function.update F op.dst z))) :
    Wins go goal (k+3*w) (pipe code inject (pc code.length i) d 0 (.first op.start)) (store r a b F) := by
  have e : (pc code.length i).val = i := min_eq_right lt.le
  have circuit := loaded wire (pc code.length i) (by rw [e]; exact ins : code[(pc code.length i).val]? = some I) jobEq
  apply Column.execute (pile_clean 0 r (index u a) (index v b)) F (words hw (-1)) _ _ circuit _ _ correct
  rw [pipe,Column.place_stop,e]; exact after

theorem fixed {I : Instr} (lt : s.ip < code.length) (ins : code[s.ip]? = some I)
    (start : ∀ ip, ask hw code inject ip I = jump (pipe code inject ip none 0 (.first (carryIn I))))
    {op : Column (Address m u v)} (jobEq : job w I none = some op) (bit : op.start = carryIn I)
    {z : BitVec w} {carry : ℕ → Bool} (correct : Column.Correct op (mirror m v input s) z carry)
    {x : ℕ} (bound : x < m) (dest : op.dst = reg bound)
    (after : Runs go goal code inject r input (s.set x z).nextRAM k) :
    Runs go goal code inject r input s (k+(4*w+1)) := by
  let F := mirror m v input s
  have done : Wins go goal k (enter code inject (s.ip+1))
      (store r s.nRead s.nPrint (Function.update F op.dst z)) := by
    rw [dest]; unfold F; rw [reg,←setWord]; exact after
  have move := runPass wire lt ins F none jobEq correct done
  rw [bit] at move
  exact (Wins.jump (progress ..) ((dispatch wire lt ins).trans (start _)) move).mono (by omega)

theorem indirectCopy {I : Instr} (lt : s.ip < code.length) (ins : code[s.ip]? = some I)
    (start : ∀ ip, ask hw code inject ip I = jump (seek code inject ip 0 0))
    {b : ℕ} (hp : pointer I < m) (ok : addr m (s.reg (pointer I)) = some b)
    {x y : ℕ} (hx : x < m) (hy : y < m)
    (eq : job w I (direct b) = some (Column.copy (reg (u := u) (v := v) hx) (reg hy)))
    (after : Runs go goal code inject r input (s.set y (s.reg x)).nextRAM k) :
    Runs go goal code inject r input s (k+(4*w+1)) := by
  let F := mirror m v input s
  have e : (pc code.length s.ip).val = s.ip := min_eq_right lt.le
  have done : Wins go goal k (enter code inject (s.ip+1))
      (store r s.nRead s.nPrint (Function.update F (reg hy) (s.reg x))) := by
    unfold F; rw [reg,←setWord]; exact after
  have pass := runPass wire lt ins F _ eq (Column.copy_ok _ _ F) done
  have fetch := walk wire (pile_clean 0 r (index u s.nRead) (index v s.nPrint)) F (pc code.length s.ip)
    (by rw [e]; exact ins : code[(pc code.length s.ip).val]? = some I) (reg hp) (direct_eq hp) b _ ok pass
  exact (Wins.jump (progress ..) ((dispatch wire lt ins).trans (start _)) fetch).mono (by omega)

theorem branch {x z : ℕ} (lt : s.ip < code.length) (ins : code[s.ip]? = some (.jge x z)) (hx : x < m)
    (after : Runs go goal code inject r input {s with ip := if 0 ≤ (s.reg x).toInt then z else s.ip+1, nRAM := s.nRAM+1} k) : Runs go goal code inject r input s (k+(4*w+1)) := by
  have act := dispatch wire lt ins
  rw [ask,direct_eq hx] at act
  let F := mirror m v input s
  unfold Runs store
  apply Wins.mono (k := k+1) _ (by omega)
  apply Hand.read (pile_clean 0 r (index u s.nRead) (index v s.nPrint)) (memory F (-1)) _ _ act
  have h : memory F (-1) (word hw (reg hx) (w-1)) = (s.reg x).getLsbD (w-1) :=
    (words hw (-1)).read F (reg hx) _ (by omega)
  have e : (pc code.length s.ip).val = s.ip := min_eq_right lt.le
  have sign : (if (s.reg x).getLsbD (w-1) then s.ip+1 else z) =
      (if 0 ≤ (s.reg x).toInt then z else s.ip+1) := by
    rw [←BitVec.msb_eq_getLsbD_last]
    cases f : (s.reg x).msb with
    | true => rw [if_neg (BitVec.toInt_neg_of_msb_true f).not_ge]; rfl
    | false => simp [BitVec.toInt_eq_toNat_of_msb f]
  rw [h,e,sign]; exact after

end PopRAM.Slow.CPU

set_option autoImplicit false
namespace PopRAM.Slow.CPU
open Hand Layout
variable {m u v w r : ℕ} {C : Type} {go : Machine C (Census.Card m u v w)}
    {goal : C → Multiset (Census.Card m u v w) → Prop} {code : List Instr} {hw : 0 < w}
    {inject : CPUOf code m u v w → C} {exit : C} {input : Fin u → ℕ}

set_option maxHeartbeats 2000000 in
theorem instruction (wire : ImplementsCPU go hw code inject exit)
    (s t : MState w) (k : ℕ) (valid : Valid input s) (lt : s.ip < code.length)
    (act : ramStep code m s = some t) (pr : t.nPrint ≤ v)
    (after : Runs go goal code inject r input t k) : Runs go goal code inject r input s (k+(4*w+1)) := by
  let F := mirror m v input s
  rw [ramStep] at act
  cases ins : code[s.ip]? with
  | none => simp [List.getElem?_eq_getElem lt] at ins
  | some I =>
    rw [ins] at act
    cases I with
    | load c d =>
      by_cases hd : d < m
      · simp only [if_pos hd,Option.some.injEq] at act; subst t
        exact fixed wire lt ins (fun _ => rfl) (by simp [job,direct_eq hd]) rfl
          (Column.load_ok (BitVec.ofInt w c) (reg hd) F) hd rfl after
      · simp [hd] at act
    | add x y d =>
      by_cases h : readable m s x ∧ readable m s y ∧ d < m
      · simp only [if_pos h,Option.some.injEq] at act; subst t
        exact fixed wire lt ins (fun _ => rfl) (by simp [job,direct_eq h.1.1,direct_eq h.2.1.1,direct_eq h.2.2])
          rfl (Column.add_ok (reg h.1.1) (reg h.2.1.1) (reg h.2.2) F) h.2.2 rfl after
      · simp [h] at act
    | sub x y d =>
      by_cases h : readable m s x ∧ readable m s y ∧ d < m
      · simp only [if_pos h,Option.some.injEq] at act; subst t
        exact fixed wire lt ins (fun _ => rfl) (by simp [job,direct_eq h.1.1,direct_eq h.2.1.1,direct_eq h.2.2])
          rfl (Column.sub_ok (reg h.1.1) (reg h.2.1.1) (reg h.2.2) F) h.2.2 rfl after
      · simp [h] at act
    | copyInd x d =>
      by_cases h : readable m s x ∧ d < m
      · cases e : addr m (s.reg x) with
        | none => simp [h,e] at act
        | some b =>
          by_cases mem : b ∈ s.written
          · simp [h,e,mem] at act; subst t
            exact indirectCopy wire lt ins (fun _ => rfl) h.1.1 e (ptr e).2 h.2
              (by simp [job,direct_eq (ptr e).2,direct_eq h.2]) after
          · simp [h,e,mem] at act
      · simp [h] at act
    | storeInd x y =>
      by_cases h : readable m s x ∧ readable m s y
      · cases e : addr m (s.reg y) with
        | none => simp [h,e] at act
        | some b =>
          simp [h,e] at act; subst t
          exact indirectCopy wire lt ins (fun _ => rfl) h.2.1 e h.1.1 (ptr e).2
            (by simp [job,direct_eq (ptr e).2,direct_eq h.1.1]) after
      · simp [h] at act
    | jge x z =>
      by_cases h : readable m s x
      · simp only [if_pos h,Option.some.injEq] at act; subst t
        exact branch wire lt ins h.1 after
      · simp [h] at act
    | read d =>
      by_cases hd : d < m
      · cases e : s.input with
        | nil => simp [hd,e] at act
        | cons x tail =>
          simp [hd,e] at act; subst t
          obtain ⟨i,rfl⟩ := valid.head e
          let a : Address m u v := .inr (.inl ⟨s.nRead,i⟩)
          have done : Wins go goal k (enter code inject (s.ip+1))
              (store r (s.nRead+1) s.nPrint (Function.update F (reg hd) (F a))) := by
            unfold F; rw [reg,←setWord]; exact after
          have pass := runPass wire lt ins F (some a) (by simp [job,direct_eq hd])
            (Column.copy_ok a (reg hd) F) done
          exact (advanceR F _ _ i _ ((dispatch wire lt ins).trans rfl) pass).mono (by omega)
      · simp [hd] at act
    | print x =>
      by_cases h : readable m s x
      · simp only [if_pos h,Option.some.injEq] at act; subst t
        have i : s.nPrint < v := pr
        let a : Address m u v := .inr (.inr ⟨s.nPrint,i⟩)
        have done : Wins go goal k (enter code inject (s.ip+1))
            (store r s.nRead (s.nPrint+1) (Function.update F a (s.reg x))) := by
          unfold F a; rw [←printWord input s m i valid.output]; exact after
        have pass := runPass wire lt ins F (some a) (by simp [job,direct_eq h.1])
          (Column.copy_ok (reg h.1) a F) done
        exact (advanceP F _ _ i _ ((dispatch wire lt ins).trans rfl) pass).mono (by omega)
      · simp [h] at act

end PopRAM.Slow.CPU

set_option autoImplicit false
namespace PopRAM.Slow
open Hand Layout Census

theorem sumBound {v w : ℕ} (k : Fin v → ℕ) (bound : ∀ i, k i < 2^(w-1)) :
    (∑ i, k i) ≤ v*2^(w-1) := by
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (bound i).le)

namespace Control
variable {m u v w n r : ℕ} {code : List Instr} {input : Fin u → ℕ}

private theorem halt (hw : 0 < w) (want : Fin v → ℕ) (s : MState w)
    (stopped : code.length ≤ s.ip) (reads : s.nRead = u) (prints : s.nPrint = v)
    (valid : CPU.Valid input s) (range : ∀ x ∈ s.output, 0 ≤ x ∧ x < 2^(w-1))
    (correct : ∀ j, want j = (s.output.getD j.val 0).toNat) (space : v*2^(w-1) ≤ r) :
    CPU.Runs (go (m := m) code hw r) (Emit.final (go code hw r) want) code compute r input s
      (v*(3*w)+r*(3*w+1)+1) := by
  have bounds (j : Fin v) : 0 ≤ s.output.getD j.val 0 ∧ s.output.getD j.val 0 < 2^(w-1) := by
    have lt : j.val < s.output.length := by rw [valid.output,prints]; exact j.isLt
    apply range; simp [List.getD,lt]
  have small (j) : want j < 2^(w-1) := by
    rw [correct]; have h := bounds j
    have e : (2:ℤ)^(w-1) = ((2^(w-1) : ℕ) : ℤ) := by norm_cast
    omega
  have fit (j) := (small j).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le w 1))
  let F := CPU.mirror m v input s
  have out (j : Fin v) (_ : 0 ≤ j.val) : F (Emit.addr j) = BitVec.ofNat w (want j) := by
    rw [correct]; simp only [F,CPU.mirror,Emit.addr]
    rw [←BitVec.ofInt_natCast,Int.toNat_of_nonneg (bounds j).1]
  have result := Emit.all (output (m := m) (u := u) code hw r) want fit 0 v (by omega) F r 0
    (by simp) out (by simpa using (sumBound want small).trans space)
  have start : Emit.stage (output (m := m) (u := u) (v := v) code hw r) 0 = emission code hw 0 := by
    unfold Emit.stage emission; cases CPU.index v 0 <;> simp [output,decAt,Column.place,hw]
  rw [start] at result
  have e : (CPU.pc code.length s.ip).val = code.length := min_eq_left stopped
  unfold CPU.Runs
  apply Wins.jump (CPU.progress ..) (d := emission code hw 0)
  · rw [CPU.enter,go,CPU.cpu]; simp [e]
  rw [reads,prints]; simpa [CPU.store,CPU.index,Emit.resident,Emit.extra,F] using result

theorem computeAll (hw : 0 < w) (want : Fin v → ℕ) (s : MState w)
    (run : runSteps w code m (List.ofFn input) (tally s) = some s)
    (stopped : code.length ≤ s.ip) (reads : s.nRead = u) (prints : s.nPrint = v)
    (range : ∀ x ∈ s.output, 0 ≤ x ∧ x < 2^(w-1))
    (correct : ∀ j, want j = (s.output.getD j.val 0).toNat) (space : v*2^(w-1) ≤ r) :
    Wins (go code hw r) (Emit.final (go code hw r) want)
      (v*(3*w)+r*(3*w+1)+1+tally s*(4*w+1)) (CPU.enter code compute 0)
      (bank (memory (data m v w input) (-1)) + pile 0 r (CPU.index u 0) (CPU.index v 0)) := by
  have wire : CPU.ImplementsCPU (go (m := m) (u := u) (v := v) code hw r) hw code compute (emission code hw 0) := fun _ => rfl
  have sim := CPU.inductionOn run prints.le
    (fun val => halt (m := m) hw want s stopped reads prints val range correct space) (CPU.instruction wire)
  unfold CPU.Runs at sim; rw [CPU.initial] at sim; exact sim

theorem boot (hw : 0 < w) (lab : Fin n → Option (Fin u)) (a : Fin n)
    (h : HasCounts lab input) (space : slots m u v w+1+(∑ i, input i) ≤ n)
    (size : n-1-slots m u v w = r) (fit : n < 2^(3*w))
    (want : Fin v → ℕ) (k : ℕ)
    (after : Wins (go code hw r) (Emit.final (go code hw r) want) k (CPU.enter code compute 0)
      (bank (memory (data m v w input) (-1)) + pile 0 r (CPU.index u 0) (CPU.index v 0))) :
    let p := plan code hw r m u v
    Wins p.go (p.Target want) (k+9*w+r*(12*w+1)+slots m u v w+1) (p.birth (lab a)) (bench a (p.raw ∘ lab)) := by
  obtain ⟨s,e,card,count⟩ := divide lab input h _ space
  have er := card.trans size
  have census := Census.run (intake code hw r) input r _ _ after s 0 (fun _ => 0) (by omega) (by omega)
    (fun i => by simpa using count i)
  rw [er] at census
  have done : Wins (go (m := m) code hw r) (Emit.final (go code hw r) want) (k+9*w+r*(12*w+1))
      (enter code (stock m u v w r).length) ((stock m u v w r : Multiset (Card m u v w)) + s.map raw) := by
    rw [stockSize,enter,dif_neg (by omega),stock,kitInit]; exact census
  have init := Hand.reserve _ _ _ (alloc code hw r) done
  rw [stockSize] at init
  exact labelTransfer (beginAt code) (fun _ => rfl) lab a _ s e init

end Control
end PopRAM.Slow

set_option autoImplicit false
namespace PopRAM.Slow
open Census

/-- Number of possible local states; keep the finite flag alphabet symbolic. -/
def factor (L : ℕ) := 32 + 5 * Fintype.card Part + (L+1)*(2 + Fintype.card Part)

theorem states {m u v w n L : ℕ} (code : List Instr) (hw : 0 < w) (r : ℕ)
    (len : code.length ≤ L) (log : Nat.log 2 n + 1 ≤ 3*w) :
    Fintype.card ((Control.plan code hw r m u v).protocol n).Q ≤ factor L * (m+u+v+4) * w^2 := by
  let p := Fintype.card Part
  let T := (m+u+v+4)*w
  have mem : (m+u+v)*w+3*w+2 ≤ T+1 := by unfold T; nlinarith
  have wt : w ≤ T := Nat.le_mul_of_pos_left _ (by omega)
  have uv : m+u+v+4 ≤ T := Nat.le_mul_of_pos_right _ hw
  have part : 3*w*p+u*(w*p)+v*(w*p) ≤ 5*p*T := by
    have h : (3+u+v)*w ≤ T := Nat.mul_le_mul_right w (by omega)
    nlinarith [Nat.mul_le_mul_right p h]
  have tick : (u+1)*(2*(Nat.log 2 n+1)+1) ≤ 7*T := by
    calc
      _ ≤ (m+u+v+4)*(7*w) := by gcongr <;> omega
      _ = _ := by unfold T; ring
  have a : w*(m+1) ≤ T := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right w (by omega)
  have b : (m+(u+v)+1)*(w*p) ≤ T*p := by rw [←mul_assoc]; exact Nat.mul_le_mul_right p (Nat.mul_le_mul_right w (by omega))
  have core : Fintype.card (CPU code.length m u v w) ≤ (L+1)*(2+p)*T := by
    apply chip.trans
    calc
      _ ≤ (L+1)*T + ((L+1)*T+(L+1)*(T*p)) := by
        apply Nat.add_le_add ((Nat.succ_le_succ len).trans (Nat.le_mul_of_pos_right _ (by omega)))
        exact Nat.add_le_add (Nat.mul_le_mul (by omega) a) (Nat.mul_le_mul (by omega) b)
      _ = _ := by ring
  have control := controller (L := code.length) (m := m) (u := u) (v := v) (w := w)
  rw [slots,Layout.keys] at control
  have worker := workers (m := m) (u := u) (v := v) (w := w)
  apply (Plan.card _ _).trans
  calc
    _ ≤ 32*T+5*p*T+(L+1)*(2+p)*T := by unfold Control.State; unfold p at *; omega
    _ = factor L * (m+u+v+4)*w := by unfold factor p T; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)

/-- Sum the costs in units of productive ordered interactions. -/
theorem budget {n v w r t B K D : ℕ} (hw : 0 < w) (hn : 2 ≤ n) (rle : r ≤ n) (ble : B ≤ n)
    (vle : v ≤ n) (tle : t ≤ D*n) (large : 40+5*D ≤ K) :
    n*n*((v*(3*w)+r*(3*w+1)+1+t*(4*w+1)+9*w+r*(12*w+1)+B+1)+n) ≤ K*n*(n^2*w) := by
  have bound : v*(3*w)+r*(3*w+1)+1+t*(4*w+1)+9*w+r*(12*w+1)+B+1+n ≤ K*n*w := by
    calc
      _ ≤ n*(3*w)+n*(4*w)+n*w+D*n*(5*w)+9*(n*w)+n*(13*w)+n*w+n*w+n*w := by
        have nw := Nat.le_mul_of_pos_right n hw
        have wn := Nat.le_mul_of_pos_left w (show 0<n by omega)
        gcongr <;> omega
      _ ≤ (40+5*D)*n*w := by nlinarith
      _ ≤ _ := by gcongr
  exact (Nat.mul_le_mul_left (n*n) bound).trans_eq (by ring)

end PopRAM.Slow

set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
namespace PopRAM.Slow

theorem finish (P : PProgram) (C : ℕ) (hC : 2 ≤ C) : ∃ K w₀ : ℕ, ∀ w ≥ w₀,
    ∃ Sim : SimProtocol (P.TR w) (P.TP w),
      Fintype.card Sim.Q ≤ K * P.rho' w * w ^ 2 ∧
      ∀ k ∈ P.adm w, ∀ lab : Fin (P.nPop C w) → Option (Fin (P.TR w)), HasCounts lab k →
        sched (P.nPop C w) {ω | hit Sim.δ (Sim.init lab) (Sim.Correct (P.out w k)) ω = ⊤} = 0 ∧
        ∫⁻ ω, (hit Sim.δ (Sim.init lab) (Sim.Correct (P.out w k)) ω : ℝ≥0∞) ∂(sched (P.nPop C w))
          ≤ ((K * P.nPop C w * (P.nPop C w ^ 2 * w) : ℕ) : ℝ≥0∞) := by
  obtain ⟨L,len⟩ := P.code_len
  obtain ⟨D,w₀,h⟩ := resources P hC
  obtain ⟨w₁,good⟩ := P.good
  let K := factor L + (40+5*D)
  refine ⟨K,max w₀ w₁,?_⟩
  intro w hw
  obtain ⟨room,ram⟩ := h w (by omega)
  have pos : 0 < w := by have := room.width; omega
  let n := P.nPop C w
  let B := slots (P.rho w) (P.TR w) (P.TP w) w
  let r := n-1-B
  let plan := Control.plan (P.code w) pos r (P.rho w) (P.TR w) (P.TP w)
  have cap : B+1+P.TR w*2^(w-1)+P.TP w*2^(w-1) ≤ n := room.memory
  have bound : P.TP w*2^(w-1) ≤ r := by unfold r; omega
  refine ⟨plan.protocol n,?_,?_⟩
  · apply (states _ pos r (len w) room.log).trans
    unfold K PProgram.rho'; gcongr; omega
  intro input admissible lab counts
  obtain ⟨s,done⟩ := complete P input (good w (by omega) input admissible input le_rfl)
  have execution := Control.computeAll pos (P.out w input) s done.enter done.stopped done.reads done.prints
    done.range done.out bound
  have space : B+1+(∑ i, input i) ≤ n := by
    have small := sumBound input (P.adm_lt w input admissible); omega
  have full := plan.time room.many lab (P.out w input) _
    (fun a => Control.boot pos lab a counts space rfl room.fits _ _ execution)
  refine ⟨full.1,full.2.trans ?_⟩
  have vle : P.TP w ≤ n := (Nat.le_mul_of_pos_right _ (by positivity : 0 < (2:ℕ)^(w-1))).trans (by omega)
  have cost := budget pos room.many (show r ≤ n by unfold r; omega) (show B ≤ n by omega) vle
    (done.time.trans ram) (show 40+5*D ≤ K by unfold K; omega)
  exact_mod_cast cost

end PopRAM.Slow

open PopRAM

theorem solution (P : PProgram) :
    ∀ C : ℕ, 2 ≤ C → ∃ K w₀ : ℕ, ∀ w ≥ w₀,
      ∃ Sim : SimProtocol (P.TR w) (P.TP w),
        Fintype.card Sim.Q ≤ K * P.rho' w * w ^ 2 ∧
        ∀ k ∈ P.adm w, ∀ lab : Fin (P.nPop C w) → Option (Fin (P.TR w)), HasCounts lab k →
          sched (P.nPop C w)
              {ω | hit Sim.δ (Sim.init lab) (Sim.Correct (P.out w k)) ω = ⊤} = 0 ∧
          ∫⁻ ω, (hit Sim.δ (Sim.init lab) (Sim.Correct (P.out w k)) ω : ℝ≥0∞)
              ∂(sched (P.nPop C w))
            ≤ ((K * P.nPop C w * (P.nPop C w ^ 2 * w) : ℕ) : ℝ≥0∞) := Slow.finish P
