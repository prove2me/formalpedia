-- Prove2me | solution 1 for MinimaxRegretRL.Bernstein.l1_deviation
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T23:47:52.302201+00:00
-- url     : https://prove2.me/submissions/29ebfcab-0b62-4a1b-9d8c-4b1c54a81559

import Mathlib
import Definitions.hex_f6.hex_7b.Def_MinimaxRegretRL_Bernstein_Process

open scoped Classical
open MinimaxRegretRL.Bernstein Finset Real MeasureTheory ProbabilityTheory
open MinimaxRegretRL.Hoeffding (MDP Outcomes)
noncomputable section
namespace Sequential
set_option maxHeartbeats 1500000
variable {S A : Type*} [Fintype S] [Nonempty S]
variable {K H : ℕ}
def swapAt (i : Fin K) : S × (Fin K → S) ≃ S × (Fin K → S) :=
  Function.Involutive.toPerm (fun z => (z.2 i,Function.update z.2 i z.1))
    (by rintro ⟨w,z⟩;simp)

lemma tree (p : (Fin K → S) → Fin K → ℝ) (hp : ∀ x i, 0 ≤ p x i)
    (past : ∀ x i j, j < i → ∀ y, p (Function.update x i y) j = p x j)
    (row : ∀ x i, ∑ y, p (Function.update x i y) i ≤ 1) :
    ∑ x, ∏ i, p x i ≤ 1 := by
  have hs : (0:ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  let d := (Fintype.card S : ℝ)
  have aux (s : Finset (Fin K)) : d^s.card * (∑ x, ∏ i ∈ s, p x i) ≤ d^K := by
    induction s using Finset.strongInductionOn
    · rename_i s ih
      by_cases he : s.Nonempty
      · let i := s.max' he
        let t := s.erase i
        have hi : i ∈ s := max'_mem _ _
        have a := ih t (erase_ssubset hi)
        have b : d * (∑ x, ∏ j ∈ s, p x j) ≤ ∑ x, ∏ j ∈ t, p x j := by
          let F := fun z : S × (Fin K → S) => ∏ j ∈ s, p z.2 j
          calc
            _ = ∑ z, F z := by
              rw [Fintype.sum_prod_type]
              simp [F,d]
            _ = ∑ z, F (swapAt i z) := ((swapAt i).sum_comp F).symm
            _ ≤ _ := by
              rw [Fintype.sum_prod_type,sum_comm]
              apply sum_le_sum
              intro x _
              have e (y : S) : F (swapAt i (y,x)) =
                  p (Function.update x i y) i * ∏ j ∈ t, p x j := by
                change (∏ j ∈ s, p (Function.update x i y) j) = _
                rw [← mul_prod_erase _ _ hi]
                congr 1
                apply prod_congr rfl
                intro j hj
                exact past x i j (lt_of_le_of_ne (le_max' s j (mem_erase.mp hj).2)
                  (mem_erase.mp hj).1) y
              simp_rw [e,← sum_mul]
              exact mul_le_of_le_one_left (prod_nonneg fun _ _ => hp x _) (row x i)
        rw [← card_erase_add_one hi,pow_succ,mul_assoc]
        exact (mul_le_mul_of_nonneg_left b (by unfold d;positivity)).trans a
      · simp [not_nonempty_iff_eq_empty.mp he,d,Fintype.card_fun]
  have h := aux univ
  rw [card_univ,Fintype.card_fin] at h
  exact le_of_mul_le_mul_left (by rw [mul_one]; exact h) (pow_pos hs K)

lemma oneCoordinate (p : S → ℝ) (hp : ∀ a, 0 ≤ p a) (hm : ∑ a, p a = 1)
    (f : S → ℝ) (c t : ℝ) (hf : ∀ a b, f a - f b ≤ c) :
    ∑ a, p a * exp (t * (f a - ∑ b, p b * f b)) ≤ exp (c^2*t^2/8) := by
  letI : MeasurableSpace S := ⊤
  letI : MeasurableSingletonClass S := ⟨fun _ => trivial⟩
  obtain ⟨a,_,lo⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  let q := PMF.ofFintype (fun a => ENNReal.ofReal (p a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp i),hm,ENNReal.ofReal_one])
  have r (b) : (q b).toReal = p b := ENNReal.toReal_ofReal (hp b)
  have m : AEMeasurable f q.toMeasure := (measurable_of_finite f).aemeasurable
  have h := (hasSubgaussianMGF_of_mem_Icc m (a:=f a) (b:=f a+c)
    (ae_of_all _ fun i => ⟨lo _ (Finset.mem_univ _),by linarith [hf i a]⟩)).mgf_le t
  unfold mgf at h
  rw [PMF.integral_eq_sum,PMF.integral_eq_sum] at h
  simp only [r,smul_eq_mul,add_sub_cancel_left] at h
  refine h.trans_eq (congrArg exp ?_)
  push_cast
  rw [Real.norm_eq_abs]
  ring_nf
  <;> simp [sq_abs, mul_comm]

def score (p : S → ℝ) (f : S → ℝ) (t : ℝ) (y : S) :=
  t * (f y - ∑ b, p b * f b) - t^2/2

lemma penalty (p : S → ℝ) (hp : ∀ a, 0 ≤ p a) (hm : ∑ a, p a = 1)
    (f : S → ℝ) (t : ℝ) (hf : ∀ a b, f a - f b ≤ 2) :
    ∑ y, p y * exp (score p f t y) ≤ 1 := by
  simp only [score,exp_sub,← mul_div_assoc,← sum_div]
  rw [div_le_iff₀ (exp_pos _),one_mul]
  exact (oneCoordinate p hp hm f 2 t hf).trans_eq (by congr 1; ring)

variable [Fintype A] [Nonempty A] (M : MDP S A) (δ : ℝ)
    (sel : (A → ℝ) → A) (init : InitialRule S H)
    (x : S) (a : A)

lemma before (ω : Outcomes S K H) (i j : Fin K) (v : Fin H → S) (hij : j ≤ i)
    (h : Fin (H+1)) (h0 : j = i → h.val = 0) :
    stateAt init (Function.update ω i v) j h = stateAt init ω j h := by
  unfold stateAt
  split
  · congr 1
    apply List.ext_getElem
    · simp
    intro k h₁ h₂
    simp only [List.getElem_take,List.getElem_ofFn]
    rw [Function.update_of_ne]
    intro he
    simp only [List.length_take,List.length_ofFn] at h₁
    have := congrArg Fin.val he
    simp only at this
    omega
  · rw [Function.update_of_ne (show j ≠ i from fun e => by have := h0 e; contradiction)]

lemma pre (ω : Outcomes S K H) (i : Fin K) (v : Fin H → S) (j : ℕ) (hj : j ≤ i.val) :
    runState M δ K H sel init (Function.update ω i v) j = runState M δ K H sel init ω j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hjk : j < K := by omega
    have lt : (⟨j,hjk⟩ : Fin K) < i := hj
    rw [runState,runState,ih (by omega),dif_pos hjk,dif_pos hjk]
    have e (h : Fin (H+1)) := before init ω i ⟨j,hjk⟩ v lt.le h (fun he => (lt.ne he).elim)
    simp only [advance,e,Function.update_of_ne lt.ne]

def factor (N : ℕ) (f : S → ℝ) (t : ℝ) (ω : Outcomes S K H) (i : Fin K) (j : Fin H) :=
  let b := stateAt init ω i j.castSucc
  let c := policyAt M δ K H sel init ω i b j
  M.P b c (ω i j) * exp (if countSA (runState M δ K H sel init ω i.val) x a < N ∧
    b = x ∧ c = a then score (M.P x a) f t (ω i j) else 0)

lemma norm (N : ℕ) (f : S → ℝ) (t : ℝ) (hf : ∀ a b, f a - f b ≤ 2) :
    ∑ ω : Outcomes S K H, ∏ i, ∏ j, factor M δ sel init x a N f t ω i j ≤ 1 := by
  apply tree (fun ω i => ∏ j, factor M δ sel init x a N f t ω i j)
  · intro ω i; apply prod_nonneg; intro j _
    exact mul_nonneg ((M.kernel _ _).1 _) (exp_pos _).le
  · intro ω i j hj v
    have e (h : Fin (H+1)) := before init ω i j v hj.le h (fun he => (hj.ne he).elim)
    simp only [factor,policyAt,e,pre M δ sel init ω i v j.val hj.le,Function.update_of_ne hj.ne]
    rfl
  intro ω i
  apply tree (fun v j => factor M δ sel init x a N f t (Function.update ω i v) i j)
  · intro v j; exact mul_nonneg ((M.kernel _ _).1 _) (exp_pos _).le
  all_goals
    have e (v : Fin H → S) (j : Fin H) (y : S) (k : Fin H) (hk : k ≤ j) :
        stateAt init (Function.update ω i (Function.update v j y)) i k.castSucc =
        stateAt init (Function.update ω i v) i k.castSucc := by
      by_cases z : k.val = 0
      · rw [before init ω i i _ le_rfl _ (fun _ => z),before init ω i i _ le_rfl _ (fun _ => z)]
      simp only [stateAt,Fin.val_castSucc,dif_neg z,Function.update_self]
      rw [Function.update_of_ne (by intro he;have := congrArg Fin.val he;simp only at this;omega)]
  · intro v j k hk y
    simp only [factor,policyAt,e v j y k hk.le,pre M δ sel init ω i _ i.val le_rfl,
      Function.update_self, Function.update_of_ne hk.ne]
  · intro v j
    simp only [factor,policyAt,e v j _ j le_rfl,pre M δ sel init ω i _ i.val le_rfl,Function.update_self]
    split_ifs with h
    · rw [h.2.2,h.2.1]
      exact penalty _ (M.kernel x a).1 (M.kernel x a).2 f t hf
    · simp only [exp_zero,mul_one]
      exact (M.kernel _ _).2.le

def hit (ω : Outcomes S K H) (i : Fin K) (j : Fin H) : Prop :=
  stateAt init ω i j.castSucc = x ∧ policyAt M δ K H sel init ω i (stateAt init ω i j.castSucc) j = a

def state (ω : Outcomes S K H) := runState M δ K H sel init ω
def C (ω : Outcomes S K H) (k : ℕ) := countSA (state M δ sel init ω k) x a
def V (ω : Outcomes S K H) (g : S → ℝ) (k : ℕ) :=
  ∑ y, ((state M δ sel init ω k).triples x a y : ℝ) * g y

lemma step (ω : Outcomes S K H) (i : Fin K) (g : S → ℝ) :
    V M δ sel init x a ω g (i.val+1) - V M δ sel init x a ω g i.val =
      ∑ j, if hit M δ sel init x a ω i j then g (ω i j) else 0 := by
  unfold V state
  rw [runState,dif_pos i.isLt,← sum_sub_distrib]
  simp only [advance,Nat.cast_add,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
    add_mul,add_sub_cancel_left,sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp only [hit,policyAt,Fin.eta,← and_assoc,ite_and]
  split <;> simp_all

lemma counts (ω : Outcomes S K H) (i : Fin K) :
    (C M δ sel init x a ω (i.val+1) : ℝ) - (C M δ sel init x a ω i.val : ℝ) =
      ∑ j, if hit M δ sel init x a ω i j then (1:ℝ) else 0 := by
  simpa [V,C,countSA] using step M δ sel init x a ω i (fun _ => 1)

lemma mono (ω : Outcomes S K H) : Monotone (C M δ sel init x a ω) := by
  apply monotone_nat_of_le_succ
  intro i
  by_cases hi : i < K
  · have h := counts M δ sel init x a ω ⟨i,hi⟩
    have hh := sub_nonneg.mp (h.ge.trans' (sum_nonneg (fun j _ => by split <;> norm_num)))
    exact_mod_cast hh
  · simp [C,state,runState,hi]

lemma maxC (ω : Outcomes S K H) (k : ℕ) (h : k ≤ K) :
    C M δ sel init x a ω k ≤ k * H := by
  induction k with
  | zero => simp [C,state,runState,countSA,initialModel]
  | succ k ih =>
    have e := counts M δ sel init x a ω ⟨k,h⟩
    have b : (C M δ sel init x a ω (k+1) : ℝ) - C M δ sel init x a ω k ≤ H := by
      refine e.le.trans ?_
      exact (sum_le_sum (fun j _ => show (if hit M δ sel init x a ω ⟨k,h⟩ j then (1:ℝ) else 0) ≤ 1 by split <;> norm_num)).trans_eq (by simp)
    have c := sub_le_iff_le_add.mp b
    have l : C M δ sel init x a ω (k+1) ≤ H + C M δ sel init x a ω k := by exact_mod_cast c
    rw [Nat.succ_mul]
    exact l.trans (by have := ih (by omega);omega)

lemma freeze (ω : Outcomes S K H) (g : S → ℝ) (k : Fin K) :
    (∑ i : Fin K, ∑ j : Fin H, if C M δ sel init x a ω i.val < C M δ sel init x a ω k.val ∧
        hit M δ sel init x a ω i j then g (ω i j) else 0) = V M δ sel init x a ω g k.val := by
  let c := C M δ sel init x a ω
  let v := V M δ sel init x a ω g
  have cm : Monotone c := mono M δ sel init x a ω
  have q (i : Fin K) :
      (∑ j : Fin H, if c i.val < c k.val ∧ hit M δ sel init x a ω i j then g (ω i j) else 0) =
        v (min (i.val+1) k.val) - v (min i.val k.val) := by
    by_cases hi : i.val < k.val
    · rw [min_eq_left hi,min_eq_left hi.le]
      rw [show v (i.val+1) - v i.val = _ from step M δ sel init x a ω i g]
      apply sum_congr rfl
      intro j _
      by_cases hh : hit M δ sel init x a ω i j
      · have hh' : (1:ℝ) ≤ (c (i.val+1):ℝ) - c i.val := by
          rw [show (c (i.val+1):ℝ) - c i.val = _ from counts M δ sel init x a ω i]
          simpa only [if_pos hh] using single_le_sum
            (f:=fun j => if hit M δ sel init x a ω i j then (1:ℝ) else 0)
            (fun j _ => by split <;> norm_num) (mem_univ j)
        have hinc : c i.val < c (i.val+1) := by exact_mod_cast
          (show (c i.val:ℝ) < c (i.val+1) by linarith)
        simp [hh,hinc.trans_le (cm hi)]
      · simp [hh]
    · have hle := le_of_not_gt hi
      simp [not_lt.mpr (cm hle),min_eq_right hle,min_eq_right (hle.trans (Nat.le_succ _))]
  refine Eq.trans (sum_congr rfl (fun i _ => q i)) ?_
  rw [Fin.sum_univ_eq_sum_range (fun i => v (min (i+1) k.val) - v (min i k.val)),
    sum_range_sub (fun i => v (min i k.val)), min_eq_right k.isLt.le]
  have vz : v 0 = 0 := by simp [v,V,state,runState,initialModel]
  simp [vz,v]
def signed (b : S → Bool) (y : S) : ℝ := if b y then 1 else -1
lemma oscillation (b : S → Bool) (y z : S) : signed b y - signed b z ≤ 2 := by
  unfold signed;split_ifs <;> norm_num

lemma value (st : ModelState S A H) (h : 0 < countSA st x a)
    (f : S → ℝ) (t : ℝ) :
    (∑ y, (st.triples x a y : ℝ) * score (M.P x a) f t y) =
      (countSA st x a : ℝ) * (t * (∑ y, (empiricalP st x a y - M.P x a y) * f y) - t^2/2) := by
  have cn : (countSA st x a : ℝ) ≠ 0 := by positivity
  have rr (r : ℝ) : ∑ y, (st.triples x a y : ℝ) * r = countSA st x a * r := by
    rw [← sum_mul,countSA,Nat.cast_sum]
  simp only [score,mul_sub,sum_sub_distrib,rr,sub_mul,empiricalP,div_mul_eq_mul_div,← sum_div]
  have e : (∑ y, (st.triples x a y : ℝ) * (t * f y)) = t * ∑ y,(st.triples x a y : ℝ)*f y := by
    rw [mul_sum]
    apply sum_congr rfl
    intro y _
    ring
  rw [e]
  field_simp
  <;> ring

def weight (N : ℕ) (b : S → Bool) (t : ℝ) (ω : Outcomes S K H) :=
  ∏ i, ∏ j, factor M δ sel init x a N (signed b) t ω i j

lemma nonneg (N : ℕ) (b : S → Bool) (t : ℝ) (ω : Outcomes S K H) :
    0 ≤ weight M δ sel init x a N b t ω := by
  apply prod_nonneg;intro i _;apply prod_nonneg;intro j _
  exact mul_nonneg ((M.kernel _ _).1 _) (exp_pos _).le

lemma tilted (ω : Outcomes S K H) (k : Fin K) (b : S → Bool) (t : ℝ) :
    weight M δ sel init x a (C M δ sel init x a ω k.val) b t ω =
    outcomeProb M δ K H sel init ω *
    exp (V M δ sel init x a ω (score (M.P x a) (signed b) t) k.val) := by
  rw [← freeze M δ sel init x a ω _ k]
  simp only [weight,factor,prod_mul_distrib,Real.exp_sum,outcomeProb,C,state,hit,policyAt]
  congr 1
  apply prod_congr rfl; intro i _
  apply prod_congr rfl; intro j _
  congr 3

include x a in
lemma total (K : ℕ) : (∑ ω, outcomeProb M δ K H sel init ω) ≤ 1 := by
  have r := norm (K:=K) M δ sel init x a 0 (fun _ => 0) 0 (by intros;norm_num)
  simpa [factor,outcomeProb] using r

lemma signedSum (D : S → ℝ) :
    ∃ b : S → Bool, (∑ y, D y * signed b y) = ∑ y, |D y| := by
  refine ⟨fun y => decide (0 ≤ D y),sum_congr rfl ?_⟩
  intro y _
  by_cases h : 0 ≤ D y
  · simp [signed,h,abs_of_nonneg h]
  · simp [signed,h,abs_of_neg (lt_of_not_ge h)]

def cut (T d n : ℕ) (δ : ℝ) := √(2 * (d:ℝ) * log (2 * (T:ℝ) / δ) / (n:ℝ))

lemma invert {T d n : ℕ} (hT : 0 < T) (hd : 0 < d) (hn : 0 < n) (hδ : 0 < δ) (h : δ < 1)
    (l : ℝ) (hl : cut T d n δ < l) :
    1 ≤ (δ / (2*T))^d * exp ((n:ℝ) * (cut T d n δ * l - cut T d n δ ^2 / 2)) := by
  have ht : (1:ℝ) ≤ T := by exact_mod_cast hT
  have hu : 0 < log (2*(T:ℝ)/δ) := log_pos (by rw [lt_div_iff₀ hδ];linarith)
  let t := cut T d n δ
  have he : t^2 = 2 * d * log (2*(T:ℝ)/δ) / n := Real.sq_sqrt (by positivity)
  have e : (n:ℝ) * (t * t - t^2 / 2) = d * log (2*(T:ℝ)/δ) := by
    rw [← sq,he]
    field_simp
    <;> ring
  have hc : 0 ≤ t := sqrt_nonneg _
  have hp : d * log (2*(T:ℝ)/δ) ≤ (n:ℝ) * (t*l-t^2/2) := by
    rw [← e]
    exact mul_le_mul_of_nonneg_left (sub_le_sub (mul_le_mul_of_nonneg_left hl.le hc) le_rfl) (by positivity)
  have expL := Real.exp_le_exp.mpr hp
  rw [Real.exp_nat_mul,Real.exp_log (by positivity)] at expL
  refine le_trans ?_ (mul_le_mul_of_nonneg_left expL (by positivity : 0 ≤ (δ/(2*T))^d))
  rw [← mul_pow,div_mul_div_cancel₀ (by positivity),div_self hδ.ne',one_pow]

def bank (δ : ℝ) (K : ℕ) (ω : Outcomes S K H) :=
  ∑ n ∈ Icc 1 (K*H), ∑ b : S → Bool,
    weight M δ sel init x a n b (cut (K*H) (Fintype.card S) n δ) ω

lemma budget (K : ℕ) :
    (∑ ω, bank M sel init x a δ K ω) ≤ (K:ℝ) * H * 2 ^ Fintype.card S := by
  unfold bank
  rw [sum_comm]
  apply le_trans (b:=∑ _n ∈ Icc 1 (K*H), ∑ _b : S → Bool, (1:ℝ))
  · apply sum_le_sum;intro n _
    rw [sum_comm]
    apply sum_le_sum;intro b _
    exact norm M δ sel init x a n _ _ (oscillation b)
  simp [Nat.card_Icc,Fintype.card_fun]

lemma spend {T d : ℕ} (hT : 0 < T) (hd : 0 < d) (hδ : 0 < δ) (h : δ < 1) :
    (δ/(2*T))^d * ((T:ℝ) * 2 ^ d) ≤ δ := by
  have ht : (1:ℝ) ≤ T := by exact_mod_cast hT
  have b : (δ/(T:ℝ))^d ≤ δ/T :=
    pow_le_of_le_one (by positivity) (by rw [div_le_iff₀ (by positivity)];linarith) hd.ne'
  rw [mul_left_comm,← mul_pow,show δ/(2*T)*2 = δ/T by ring]
  exact (mul_le_mul_of_nonneg_left b (by positivity : (0:ℝ) ≤ T)).trans_eq (by field_simp)

lemma basepos (ω : Outcomes S K H) : 0 ≤ outcomeProb M δ K H sel init ω :=
  prod_nonneg fun _ _ => prod_nonneg fun _ _ => (M.kernel _ _).1 _

end Sequential
open Sequential
set_option maxHeartbeats 1500000

theorem solution {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty S] [Nonempty A] (M : MinimaxRegretRL.Hoeffding.MDP S A) (H K : ℕ) (δ : ℝ)
    (hδ : 0 < δ) (sel : (A → ℝ) → A)
    (hsel : ∀ f : A → ℝ, ∀ a, f a ≤ f (sel f))
    (init : InitialRule S H) (x : S) (a : A) :
    probEvent M δ K H sel init (fun ω =>
      ∃ k : Fin K,
        let st := runState M δ K H sel init ω k.val
        0 < countSA st x a ∧
        (∑ y : S, abs (empiricalP st x a y - M.P x a y)) >
          Real.sqrt (2 * (Fintype.card S : ℝ) *
            Real.log (2 * (K * H : ℝ) / δ) / (countSA st x a : ℝ))) ≤ δ := by
  unfold probEvent
  by_cases hh : 1 ≤ δ
  · refine le_trans ?_ ((total M δ sel init x a K).trans hh)
    apply sum_le_sum; intro ω _
    split
    · exact le_rfl
    · exact basepos M δ sel init ω
  let T := K*H
  let d := Fintype.card S
  have hd : 0 < d := Fintype.card_pos
  let q := (δ/(2*T))^d
  have hq : 0 ≤ q := by unfold q; positivity
  refine le_trans (b:=∑ ω, q * bank M sel init x a δ K ω) ?_ ?_
  · apply sum_le_sum
    intro ω _
    have pos (n : ℕ) (b : S → Bool) := nonneg M δ sel init x a n b (cut T d n δ) ω
    split
    · next he =>
      obtain ⟨k,hk⟩ := he
      let st := runState M δ K H sel init ω k.val
      let N := C M δ sel init x a ω k.val
      have hn : 0 < N := hk.1
      have ht : N ≤ T := (maxC M δ sel init x a ω k.val k.isLt.le).trans
        (Nat.mul_le_mul_right H k.isLt.le)
      let t := cut T d N δ
      let D := fun y => empiricalP st x a y - M.P x a y
      obtain ⟨b,hb⟩ := signedSum D
      have hl : t < ∑ y, |D y| := by
        unfold t cut T
        rw [Nat.cast_mul]
        exact hk.2
      have hv : V M δ sel init x a ω (score (M.P x a) (signed b) t) k.val =
          N * (t * (∑ y, |D y|) - t^2/2) := by
        rw [← hb]
        exact value M x a st hn (signed b) t
      have hwt : outcomeProb M δ K H sel init ω ≤ q * weight M δ sel init x a N b t ω := by
        have r := mul_le_mul_of_nonneg_left
          (invert δ (hn.trans_le ht) hd hn hδ (lt_of_not_ge hh) _ hl) (basepos M δ sel init ω)
        rw [mul_one] at r
        rw [tilted,hv,mul_left_comm]
        exact r
      refine hwt.trans (mul_le_mul_of_nonneg_left ?_ hq)
      unfold bank
      exact (single_le_sum (f:=fun b => weight M δ sel init x a N b t ω)
        (fun i _ => pos N i) (mem_univ b)).trans
        (single_le_sum (fun n _ => sum_nonneg fun i _ => pos n i) (mem_Icc.mpr ⟨hn,ht⟩))
    · exact mul_nonneg hq (sum_nonneg fun n _ => sum_nonneg fun b _ => pos n b)
  · rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (budget M δ sel init x a K) hq).trans ?_
    rw [← Nat.cast_mul]
    change q * ((T:ℝ) * 2^d) ≤ δ
    by_cases ht : T = 0
    · simpa [ht] using hδ.le
    exact spend δ (Nat.pos_of_ne_zero ht) hd hδ (lt_of_not_ge hh)

end
