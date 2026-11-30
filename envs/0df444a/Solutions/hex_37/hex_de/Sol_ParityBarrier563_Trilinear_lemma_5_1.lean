-- Prove2me | solution 1 for ParityBarrier563.Trilinear.lemma_5_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:59:04.012815+00:00
-- url     : https://prove2.me/submissions/7d4879e1-0c58-4760-b526-a37ef995ee95

import Mathlib
import Definitions.hex_06.hex_13.Def_ParityBarrier563_Trilinear_Circuit
import Definitions.hex_2d.hex_73.Def_ParityBarrier563_Trilinear_Correlation
import Definitions.hex_d9.hex_3b.Def_ParityBarrier563_Trilinear_DepthReductionWitness
import Theorems.hex_c0.hex_df.Thm_ParityBarrier563_Trilinear_restrExpect_avg_restrict

set_option autoImplicit false

namespace ParityBarrier563.Trilinear.L51Aux
open ParityBarrier563.Trilinear

section circ
variable {V : Type}

def kswap : GateKind → GateKind
  | .and => .or
  | .or => .and

def dualNode {g : ℕ} : Node V g → Node V g
  | .lit v pos => .lit v (!pos)
  | .const c => .const (!c)
  | .gate j => .gate j

def dualC (C : Circuit V) : Circuit V where
  size := C.size
  kind := fun i => kswap (C.kind i)
  inputs := fun i => (C.inputs i).map dualNode
  output := dualNode C.output

lemma nodeEval_dual {g : ℕ} (x : V → Bool) (val : Fin g → Bool) (n : Node V g) :
    Node.eval x (fun j => !val j) (dualNode n) = !(Node.eval x val n) := by
  cases n with
  | lit v pos => cases pos <;> simp [dualNode, Node.eval]
  | const c => simp [dualNode, Node.eval]
  | gate j => simp [dualNode, Node.eval]

lemma nodeDepth_dual {g : ℕ} (dep : Fin g → ℕ) (n : Node V g) :
    Node.depth dep (dualNode n) = Node.depth dep n := by
  cases n <;> rfl

lemma applyGate_dual (kd : GateKind) (l : List Bool) :
    Circuit.applyGate (kswap kd) (l.map (fun b => !b)) = !(Circuit.applyGate kd l) := by
  cases kd <;> simp only [kswap, Circuit.applyGate] <;> induction l with
  | nil => rfl
  | cons a l ih => cases a <;> simp_all

lemma gateVals_dual (C : Circuit V) (x : V → Bool) : ∀ (i : ℕ) (h : i ≤ C.size) (j : Fin i),
    (dualC C).gateValsUpTo x i h j = !(C.gateValsUpTo x i h j) := by
  intro i
  induction i with
  | zero => intro h j; exact j.elim0
  | succ i ih =>
    intro h j
    have hprev : (dualC C).gateValsUpTo x i (Nat.le_of_succ_le h) =
        fun j => !(C.gateValsUpTo x i (Nat.le_of_succ_le h) j) := funext (ih _)
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [Circuit.gateValsUpTo, Fin.lastCases_last]
      rw [hprev]
      have : ((dualC C).inputs ⟨i, h⟩).map
          (Node.eval x (fun j => !(C.gateValsUpTo x i (Nat.le_of_succ_le h) j))) =
          ((C.inputs ⟨i, h⟩).map (Node.eval x (C.gateValsUpTo x i (Nat.le_of_succ_le h)))).map
            (fun b => !b) := by
        simp only [dualC, List.map_map]
        congr 1
        funext n
        simp only [Function.comp]
        exact nodeEval_dual x _ n
      rw [this]
      exact applyGate_dual _ _
    · simp only [Circuit.gateValsUpTo, Fin.lastCases_castSucc]
      exact ih _ j

lemma gateDepths_dual (C : Circuit V) : ∀ (i : ℕ) (h : i ≤ C.size) (j : Fin i),
    (dualC C).gateDepthsUpTo i h j = C.gateDepthsUpTo i h j := by
  intro i
  induction i with
  | zero => intro h j; exact j.elim0
  | succ i ih =>
    intro h j
    have hprev : (dualC C).gateDepthsUpTo i (Nat.le_of_succ_le h) =
        C.gateDepthsUpTo i (Nat.le_of_succ_le h) := funext (ih _)
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [Circuit.gateDepthsUpTo, Fin.lastCases_last]
      rw [hprev]
      congr 2
      simp only [dualC, List.map_map]
      congr 1
      funext n
      exact nodeDepth_dual _ n
    · simp only [Circuit.gateDepthsUpTo, Fin.lastCases_castSucc]
      exact ih _ j

lemma eval_dual (C : Circuit V) (x : V → Bool) : (dualC C).eval x = !(C.eval x) := by
  have h1 : (dualC C).gateValsUpTo x (dualC C).size le_rfl =
      fun j => !(C.gateValsUpTo x C.size le_rfl j) := funext (gateVals_dual C x C.size le_rfl)
  unfold Circuit.eval
  rw [h1]
  exact nodeEval_dual x _ C.output

lemma depth_dual (C : Circuit V) : (dualC C).depth = C.depth := by
  unfold Circuit.depth
  rw [show (dualC C).gateDepthsUpTo (dualC C).size le_rfl = C.gateDepthsUpTo C.size le_rfl from
    funext (gateDepths_dual C C.size le_rfl)]
  exact nodeDepth_dual _ C.output

end circ

section fns
variable {V : Type} [Fintype V] [DecidableEq V]

lemma card_ne : (Fintype.card (V → Bool) : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr Fintype.card_ne_zero

lemma avg_mono {f g : RealFn V} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g := by
  unfold avg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)

lemma avg_const (c : ℝ) : avg (fun _ : V → Bool => c) = c := by
  unfold avg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [card_ne]

lemma avg_sum {ι : Type} (s : Finset ι) (f : ι → RealFn V) :
    avg (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, avg (f i) := by
  unfold avg
  rw [Finset.sum_comm, Finset.sum_div]

lemma avg_neg (f : RealFn V) : avg (fun x => -(f x)) = -(avg f) := by
  unfold avg
  rw [Finset.sum_neg_distrib, neg_div]

lemma avg_sgn (F : BoolFn V) : avg (sgn F) = 2 * avg (ind F) - 1 := by
  unfold avg sgn
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [card_ne]

lemma le_corr (b : ℕ) (ψ : RealFn V) (J : BoolFn V) (hJ : IsCNF b J) :
    |avg (fun x => ψ x * ind J x)| ≤ corr b ψ := by
  unfold corr
  exact le_csSup (((Set.toFinite {J : BoolFn V | IsCNF b J}).image _).bddAbove) ⟨J, hJ, rfl⟩

lemma isCNF_const (b : ℕ) (c : Bool) : IsCNF b (fun _ : V → Bool => c) := by
  unfold IsCNF IsCNFWith
  cases c
  · refine ⟨{∅}, le_top, ?_, ?_⟩
    · intro C hC; simp at hC; subst hC; simp [width]
    · intro x; simp [ClauseSat]
  · refine ⟨∅, le_top, by simp, ?_⟩
    intro x; simp

lemma avg_mul_true (ψ : RealFn V) : avg (fun x => ψ x * ind (fun _ => true) x) = avg ψ := by
  congr 1; funext x; simp [ind]

lemma abs_avg_le_corr (b : ℕ) (ψ : RealFn V) : |avg ψ| ≤ corr b ψ := by
  have := le_corr b ψ _ (isCNF_const b true)
  rwa [avg_mul_true] at this

lemma corr_nonneg (b : ℕ) (ψ : RealFn V) : 0 ≤ corr b ψ :=
  le_trans (abs_nonneg _) (abs_avg_le_corr b ψ)

lemma corr_neg (b : ℕ) (ψ : RealFn V) : corr b (fun x => -(ψ x)) = corr b ψ := by
  unfold corr
  congr 2
  funext J
  have : (fun x => -(ψ x) * ind J x) = fun x => -((fun x => ψ x * ind J x) x) := by
    funext x; ring
  rw [this, avg_neg, abs_neg]

lemma corr_sgn_ge (k : ℕ) (H : BoolFn V) (hH : IsCNF k H) : 1 / 3 ≤ corr k (sgn H) := by
  have h1 := le_corr k (sgn H) H hH
  have h2 := abs_avg_le_corr k (sgn H)
  have e1 : (fun x => sgn H x * ind H x) = ind H := by
    funext x; unfold sgn ind; cases H x <;> simp <;> norm_num
  rw [e1] at h1
  rw [avg_sgn] at h2
  have a1 := le_abs_self (avg (ind H))
  have a2 := neg_abs_le (2 * avg (ind H) - 1)
  by_contra hc
  push Not at hc
  linarith

lemma sgn_not (F : BoolFn V) : sgn (fun x => !F x) = fun x => -(sgn F x) := by
  funext x; unfold sgn ind; cases h : F x <;> simp [h] <;> norm_num

end fns

section rexp
variable {V : Type} [Fintype V] [DecidableEq V]

lemma weight_nonneg (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (ρ : Restriction V) :
    0 ≤ restrictionWeight q ρ := by
  unfold restrictionWeight
  apply Finset.prod_nonneg
  intro v _
  split <;> linarith

lemma weight_sum (q : ℝ) : ∑ ρ : Restriction V, restrictionWeight q ρ = 1 := by
  have h := restrExpect_avg_restrict V q (fun _ => 1)
  unfold restrExpect at h
  have e : ∀ ρ : Restriction V, avg (restrict ρ (fun _ : V → Bool => (1 : ℝ))) = 1 :=
    fun ρ => avg_const 1
  simp only [e, mul_one, avg_const] at h
  exact h

lemma rE_mono (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {G H : Restriction V → ℝ}
    (h : ∀ ρ, G ρ ≤ H ρ) : restrExpect q G ≤ restrExpect q H :=
  Finset.sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_left (h ρ) (weight_nonneg q hq0 hq1 ρ)

lemma rE_const (q c : ℝ) : restrExpect q (fun _ : Restriction V => c) = c := by
  unfold restrExpect
  rw [← Finset.sum_mul, weight_sum, one_mul]

theorem core (k : ℕ) (q A : ℝ) (s : ℕ) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (F : BoolFn V) (ε : ℝ)
    (hε : restrExpect q (fun φ => corr k (restrict φ (sgn F))) ≤ ε)
    (hgood : 3 / 4 ≤ restrProb q (fun φ => IsOrOfCNFs k ((s : ℝ) ^ A) (restrict φ F))) :
    1 / 4 ≤ ε * (1 / 2 + (s : ℝ) ^ A) ∧ 0 ≤ ε := by
  classical
  set c : Restriction V → ℝ := fun φ => corr k (restrict φ (sgn F)) with hc
  have hc0 : ∀ φ, 0 ≤ c φ := fun φ => corr_nonneg _ _
  have hEc0 : 0 ≤ restrExpect q c := by
    have := rE_mono q hq0.le hq1 (G := fun _ => (0 : ℝ)) (H := c) hc0
    rwa [rE_const] at this
  have hε0 : 0 ≤ ε := le_trans hEc0 hε
  refine ⟨?_, hε0⟩
  have hsA : 0 ≤ (s : ℝ) ^ A := Real.rpow_nonneg (Nat.cast_nonneg s) A
  -- lower bound
  have hlow : -ε ≤ avg (sgn F) := by
    rw [← restrExpect_avg_restrict V q (sgn F)]
    have hm := rE_mono q hq0.le hq1 (G := fun φ => -(c φ))
      (H := fun φ => avg (restrict φ (sgn F)))
      (fun φ => by
        have := abs_avg_le_corr k (restrict φ (sgn F))
        have := neg_abs_le (avg (restrict φ (sgn F)))
        simp only [hc]; linarith)
    have : restrExpect q (fun φ => -(c φ)) = -(restrExpect q c) := by
      unfold restrExpect; rw [← Finset.sum_neg_distrib]; congr 1; funext φ; ring
    linarith
  -- upper bound
  have hpt : ∀ φ : Restriction V, avg (restrict φ (ind F)) ≤
      (s : ℝ) ^ A * c φ + 1 - (if IsOrOfCNFs k ((s : ℝ) ^ A) (restrict φ F) then 1 else 0) := by
    intro φ
    by_cases hg : IsOrOfCNFs k ((s : ℝ) ^ A) (restrict φ F)
    · rw [if_pos hg]
      obtain ⟨m, H, hm, hH, hiff⟩ := hg
      have step1 : avg (restrict φ (ind F)) ≤ avg (fun z => ∑ i, ind (H i) z) := by
        apply avg_mono
        intro z
        have hnn : ∀ i ∈ (Finset.univ : Finset (Fin m)), 0 ≤ ind (H i) z := by
          intro i _; unfold ind; split <;> norm_num
        simp only [restrict]
        unfold ind
        by_cases hF : F (fill φ z) = true
        · rw [if_pos hF]
          obtain ⟨i, hi⟩ := (hiff z).1 hF
          have := Finset.single_le_sum hnn (Finset.mem_univ i)
          unfold ind at this hnn
          rw [if_pos hi] at this
          exact this
        · rw [if_neg hF]
          exact Finset.sum_nonneg (fun i hi => by have := hnn i hi; unfold ind at this; exact this)
      have step2 : ∀ i, avg (ind (H i)) ≤ c φ := by
        intro i
        have e : ind (H i) = fun z => restrict φ (sgn F) z * ind (H i) z := by
          funext z
          by_cases hi : H i z = true
          · have hF : F (fill φ z) = true := (hiff z).2 ⟨i, hi⟩
            simp [restrict, sgn, ind, hF, hi]; norm_num
          · simp [ind, hi]
        rw [e]
        exact le_trans (le_abs_self _) (le_corr k _ _ (hH i))
      rw [avg_sum] at step1
      have step3 : ∑ i, avg (ind (H i)) ≤ (m : ℝ) * c φ := by
        calc ∑ i, avg (ind (H i)) ≤ ∑ _i : Fin m, c φ := Finset.sum_le_sum fun i _ => step2 i
          _ = (m : ℝ) * c φ := by simp
      have : (m : ℝ) * c φ ≤ (s : ℝ) ^ A * c φ := mul_le_mul_of_nonneg_right hm (hc0 φ)
      linarith
    · rw [if_neg hg]
      have : avg (restrict φ (ind F)) ≤ 1 := by
        have := avg_mono (f := restrict φ (ind F)) (g := fun _ => (1 : ℝ))
          (fun z => by simp only [restrict]; unfold ind; split <;> norm_num)
        rwa [avg_const] at this
      have := mul_nonneg hsA (hc0 φ)
      linarith
  have hup := rE_mono q hq0.le hq1 hpt
  rw [restrExpect_avg_restrict V q (ind F)] at hup
  have hsplit : restrExpect q (fun φ => (s : ℝ) ^ A * c φ + 1 -
      (if IsOrOfCNFs k ((s : ℝ) ^ A) (restrict φ F) then 1 else 0)) =
      (s : ℝ) ^ A * restrExpect q c + 1 -
        restrProb q (fun φ => IsOrOfCNFs k ((s : ℝ) ^ A) (restrict φ F)) := by
    unfold restrProb restrExpect
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_one]
    rw [weight_sum, Finset.mul_sum]
    congr 2
    · apply Finset.sum_congr rfl; intro φ _; ring
  rw [hsplit] at hup
  have h1 : (s : ℝ) ^ A * restrExpect q c ≤ (s : ℝ) ^ A * ε := mul_le_mul_of_nonneg_left hε hsA
  rw [avg_sgn] at hlow
  nlinarith

end rexp

lemma final_arith (A ε : ℝ) (s : ℕ) (hs : 2 ≤ s) (h : 1 / 4 ≤ ε * (1 / 2 + (s : ℝ) ^ A))
    (hε : 0 ≤ ε) : (s : ℝ) ^ (-(max A 0 + 3)) ≤ ε := by
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast (le_trans (by norm_num) hs)
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hsp : (0 : ℝ) < s := by linarith
  set t := (s : ℝ) ^ (max A 0) with ht
  have hAt : (s : ℝ) ^ A ≤ t := Real.rpow_le_rpow_of_exponent_le hs1 (le_max_left A 0)
  have ht1 : 1 ≤ t := Real.one_le_rpow hs1 (le_max_right A 0)
  have hs3 : (8 : ℝ) ≤ (s : ℝ) ^ (3 : ℕ) := by
    have := pow_le_pow_left₀ (by norm_num) hs2 3; norm_num at this; linarith
  have e : (s : ℝ) ^ (-(max A 0 + 3)) = 1 / (t * (s : ℝ) ^ (3 : ℕ)) := by
    rw [Real.rpow_neg hsp.le, Real.rpow_add hsp, ht, one_div]
    congr 2
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [e, div_le_iff₀ (by positivity)]
  have h2 : ε * (s : ℝ) ^ A ≤ ε * t := mul_le_mul_of_nonneg_left hAt hε
  have h3 : ε * t * 8 ≤ ε * t * (s : ℝ) ^ (3 : ℕ) :=
    mul_le_mul_of_nonneg_left hs3 (mul_nonneg hε (by linarith))
  nlinarith

lemma small_pow (A : ℝ) (s : ℕ) (hs : 2 ≤ s) : (s : ℝ) ^ (-(max A 0 + 3)) ≤ 1 / 8 := by
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hs1 : (1 : ℝ) ≤ s := by linarith
  have hsp : (0 : ℝ) < s := by linarith
  calc (s : ℝ) ^ (-(max A 0 + 3)) ≤ (s : ℝ) ^ (-(3 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hs1 (by have := le_max_right A 0; linarith)
    _ = 1 / (s : ℝ) ^ (3 : ℕ) := by
        rw [Real.rpow_neg hsp.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          one_div]
    _ ≤ 1 / 8 := by
        apply one_div_le_one_div_of_le (by norm_num)
        have := pow_le_pow_left₀ (by norm_num) hs2 3; norm_num at this; linarith

lemma fill_none {V : Type} (ρ : Restriction V) (z : Live ρ → Bool) (v : V) (h : ρ v = none) :
    fill ρ z v = z ⟨v, h⟩ := by
  unfold fill
  split
  · rfl
  · simp_all

lemma fill_some {V : Type} (ρ : Restriction V) (z : Live ρ → Bool) (v : V) (c : Bool)
    (h : ρ v = some c) : fill ρ z v = c := by
  unfold fill
  split
  · simp_all
  · simp_all

lemma isCNF_of_const {V : Type} [Fintype V] [DecidableEq V] (k : ℕ) (H : BoolFn V) (c : Bool)
    (h : ∀ z, H z = c) : IsCNF k H := by
  have : H = fun _ => c := funext h
  rw [this]; exact isCNF_const k c

lemma isCNF_restrict_lit {V : Type} [Fintype V] [DecidableEq V] (k : ℕ) (hk : 1 ≤ k)
    (v : V) (pos : Bool) (φ : Restriction V) :
    IsCNF k (restrict φ (fun x : V → Bool => if pos then x v else !(x v))) := by
  cases hφ : φ v with
  | some c =>
    exact isCNF_of_const k _ (if pos then c else !c) (fun z => by
      simp only [restrict, fill_some φ z v c hφ])
  | none =>
    unfold IsCNF IsCNFWith
    refine ⟨{{(⟨v, hφ⟩, pos)}}, le_top, ?_, ?_⟩
    · intro C hC; simp at hC; subst hC; simp [width]; exact hk
    · intro z
      simp only [restrict, fill_none φ z v hφ, Finset.mem_singleton, forall_eq, ClauseSat,
        exists_eq_left]
      cases pos <;> cases z ⟨v, hφ⟩ <;> simp

end ParityBarrier563.Trilinear.L51Aux

open ParityBarrier563.Trilinear ParityBarrier563.Trilinear.L51Aux

theorem solution (d : ℕ) (hd : 3 ≤ d) (k : ℕ → ℕ) (q : ℕ → ℝ) (A : ℝ)
    (hW : DepthReductionWitness d k q A) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (s : ℕ) (F : BoolFn V) (ε : ℝ) (C : Circuit V),
        2 ≤ Fintype.card V → Fintype.card V ≤ s →
        restrExpect (q s) (fun φ => corr (k s) (restrict φ (sgn F))) ≤ ε →
        C.size ≤ s → C.depth ≤ d → C.Computes F →
        (s : ℝ) ^ (-B) ≤ ε := by
  refine ⟨max A 0 + 3, by have := le_max_right A 0; linarith, ?_⟩
  intro V _ _ s F ε C hV2 hVs hε hsize hdepth hcomp
  have hs2 : 2 ≤ s := le_trans hV2 hVs
  obtain ⟨hq0, hq1⟩ := hW.1 s hs2
  have hk1 : 1 ≤ k s := by
    obtain ⟨c₁, c₂, hc₁, hc₂, hk⟩ := hW.2.1
    have h1 := (hk s hs2).1
    have hl : 0 < Real.logb 2 (s : ℝ) :=
      Real.logb_pos (by norm_num) (by exact_mod_cast (lt_of_lt_of_le (by norm_num) hs2))
    have : (0 : ℝ) < k s := lt_of_lt_of_le (mul_pos hc₁ hl) h1
    exact_mod_cast this
  have hCF : C.eval = F := funext hcomp
  -- case: literal or constant output
  have hlc : (∀ φ : Restriction V, IsCNF (k s) (restrict φ F)) → (s : ℝ) ^ (-(max A 0 + 3)) ≤ ε := by
    intro hall
    have h3 : (1 : ℝ) / 3 ≤ ε := by
      have := rE_mono (q s) hq0.le hq1 (G := fun _ => (1 : ℝ) / 3)
        (H := fun φ => corr (k s) (restrict φ (sgn F))) (fun φ => corr_sgn_ge (k s) _ (hall φ))
      rw [rE_const] at this
      linarith
    have := small_pow A s hs2
    linarith
  cases hout : C.output with
  | lit v pos =>
    apply hlc
    intro φ
    have : F = fun x : V → Bool => if pos then x v else !(x v) := by
      rw [← hCF]; funext x; simp [Circuit.eval, hout, Node.eval]
    rw [this]
    exact isCNF_restrict_lit (k s) hk1 v pos φ
  | const c =>
    apply hlc
    intro φ
    apply isCNF_of_const (k s) _ c
    intro z
    simp [restrict, ← hCF, Circuit.eval, hout, Node.eval]
  | gate i =>
    cases hki : C.kind i with
    | or =>
      have hor : C.OutputIsOr := ⟨i, hout, hki⟩
      have hg := hW.2.2.2 s hs2 V hV2 hVs C hsize hdepth hor
      rw [hCF] at hg
      obtain ⟨h1, h2⟩ := core (k s) (q s) A s hq0 hq1 F ε hε hg
      exact final_arith A ε s hs2 h1 h2
    | and =>
      have hor : (dualC C).OutputIsOr := ⟨i, by simp [dualC, hout, dualNode], by
        simp [dualC, hki, kswap]⟩
      have hg := hW.2.2.2 s hs2 V hV2 hVs (dualC C) hsize (by rw [depth_dual]; exact hdepth) hor
      have hDF : (dualC C).eval = fun x => !F x := by
        funext x; rw [eval_dual, hcomp]
      rw [hDF] at hg
      have hε' : restrExpect (q s) (fun φ => corr (k s) (restrict φ (sgn (fun x => !F x)))) ≤ ε := by
        have : (fun φ : Restriction V => corr (k s) (restrict φ (sgn (fun x => !F x)))) =
            fun φ => corr (k s) (restrict φ (sgn F)) := by
          funext φ
          rw [sgn_not]
          exact corr_neg (k s) (restrict φ (sgn F))
        rw [this]; exact hε
      obtain ⟨h1, h2⟩ := core (k s) (q s) A s hq0 hq1 _ ε hε' hg
      exact final_arith A ε s hs2 h1 h2
