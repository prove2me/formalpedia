-- Prove2me | solution 1 for HypergraphUnreliability.FPRAS.Discrete.output_guarantee
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:22:35.717124+00:00
-- url     : https://prove2.me/submissions/def99934-2765-4a98-b199-8300aad9b8d0

import Mathlib
import Definitions.hex_91.hex_d9.Def_HypergraphUnreliability_FPRAS_DiscreteSampler
import Theorems.hex_54.hex_4b.Thm_HypergraphUnreliability_FPRAS_Discrete_sample_unbiased
import Theorems.hex_4f.hex_b8.Thm_HypergraphUnreliability_FPRAS_Discrete_sample_bound
import Theorems.hex_08.hex_fa.Thm_HypergraphUnreliability_FPRAS_Discrete_comp_stability
import Theorems.hex_a0.hex_ca.Thm_HypergraphUnreliability_FPRAS_Discrete_sample_local
import Theorems.hex_93.hex_69.Thm_HypergraphUnreliability_FPRAS_Discrete_output_nonneg

set_option maxHeartbeats 1000000

noncomputable section

open scoped BigOperators Classical

namespace HypergraphUnreliability.FPRAS.Discrete.GuarAux

open HypergraphUnreliability.FPRAS HypergraphUnreliability.FPRAS.Discrete

/-! ## Median of a list -/


lemma median_mem (l : List ℚ) (k : ℕ) (hl : l.length = 2 * k + 1) (lo hi : ℝ)
    (hc : k + 1 ≤ l.countP (fun v : ℚ => decide (lo ≤ (v : ℝ) ∧ (v : ℝ) ≤ hi))) :
    lo ≤ (((l.insertionSort (· ≤ ·)).getD k 0 : ℚ) : ℝ) ∧
      (((l.insertionSort (· ≤ ·)).getD k 0 : ℚ) : ℝ) ≤ hi := by
  set s := l.insertionSort (· ≤ ·) with hsdef
  have hs : s.Pairwise (· ≤ ·) := List.pairwise_insertionSort _ l
  have hslen : s.length = 2 * k + 1 := by rw [hsdef, List.length_insertionSort, hl]
  have hcs : s.countP (fun v : ℚ => decide (lo ≤ (v : ℝ) ∧ (v : ℝ) ≤ hi)) =
      l.countP (fun v : ℚ => decide (lo ≤ (v : ℝ) ∧ (v : ℝ) ≤ hi)) :=
    (List.perm_insertionSort _ l).countP_eq _
  have hk : k < s.length := by omega
  rw [List.getD_eq_getElem _ _ hk]
  set m := s[k]
  have hsplit : s = s.take k ++ (m :: s.drop (k + 1)) := by
    rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]
  have hpw := hs
  rw [hsplit, List.pairwise_append, List.pairwise_cons] at hpw
  obtain ⟨-, ⟨hmrest, -⟩, hcross⟩ := hpw
  have htk : (s.take k).length = k := by rw [List.length_take]; omega
  have hdk : (s.drop (k + 1)).length = k := by rw [List.length_drop]; omega
  set p := (fun v : ℚ => decide (lo ≤ (v : ℝ) ∧ (v : ℝ) ≤ hi))
  have hcount := hcs
  rw [hsplit, List.countP_append, List.countP_cons] at hcount
  constructor
  · by_contra hlt
    push Not at hlt
    have h1 : (s.take k).countP p = 0 := by
      rw [List.countP_eq_zero]
      intro a ha
      have : a ≤ m := hcross a ha m (by simp)
      have : (a : ℝ) ≤ m := by exact_mod_cast this
      simp [p]; intro h; linarith
    have h2 : p m = false := by simp [p]; intro h; linarith
    have h3 := List.countP_le_length (p := p) (l := s.drop (k + 1))
    rw [h1, h2] at hcount
    simp at hcount
    omega
  · by_contra hlt
    push Not at hlt
    have h1 : (s.drop (k + 1)).countP p = 0 := by
      rw [List.countP_eq_zero]
      intro a ha
      have : m ≤ a := hmrest a ha
      have : (m : ℝ) ≤ a := by exact_mod_cast this
      simp [p]; intro _; linarith
    have h2 : p m = false := by simp [p]; intro _; linarith
    have h3 := List.countP_le_length (p := p) (l := s.take k)
    rw [h1, h2] at hcount
    simp at hcount
    omega


/-! ## Second moment, Chebyshev and union bound -/


lemma sum_prod_pair {Y : Type} [Fintype Y] (S : ℕ) (g : Y → ℝ) (i i' : Fin S) :
    ∑ z : Fin S → Y, g (z i) * g (z i') =
      ∏ k : Fin S, ∑ y : Y, ((if k = i then g y else 1) * (if k = i' then g y else 1)) := by
  classical
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.prod_mul_distrib]
  congr 1
  · rw [Finset.prod_ite_eq']; simp
  · rw [Finset.prod_ite_eq']; simp

lemma second_moment {Y : Type} [Fintype Y] (S : ℕ) (g : Y → ℝ) (hg : ∑ y, g y = 0) :
    ∑ z : Fin S → Y, (∑ i, g (z i)) ^ 2 =
      (S : ℝ) * (Fintype.card Y : ℝ) ^ (S - 1) * ∑ y, g y ^ 2 := by
  classical
  have hexp : ∀ z : Fin S → Y, (∑ i, g (z i)) ^ 2 = ∑ i, ∑ i', g (z i) * g (z i') := by
    intro z; rw [sq, Finset.sum_mul_sum]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hterm : ∀ i i' : Fin S, ∑ z : Fin S → Y, g (z i) * g (z i') =
      if i = i' then (Fintype.card Y : ℝ) ^ (S - 1) * ∑ y, g y ^ 2 else 0 := by
    intro i i'
    rw [sum_prod_pair]
    rw [Finset.prod_eq_mul_prod_sdiff_singleton i _ (fun h => absurd (Finset.mem_univ i) h)]
    by_cases hii : i = i'
    · subst hii
      rw [if_pos rfl]
      have hrest : ∀ k ∈ (Finset.univ : Finset (Fin S)) \ {i},
          ∑ y : Y, ((if k = i then g y else 1) * (if k = i then g y else 1)) = (Fintype.card Y : ℝ) := by
        intro k hk
        have : k ≠ i := by simpa using hk
        simp [this]
      have hc : ((Finset.univ : Finset (Fin S)) \ {i}).card = S - 1 := by
        rw [Finset.card_sdiff]; simp
      have h1 : ∑ y : Y, ((if i = i then g y else 1) * (if i = i then g y else 1)) = ∑ y, g y ^ 2 := by
        simp [sq]
      rw [h1, Finset.prod_congr rfl hrest, Finset.prod_const, hc]
      ring
    · rw [if_neg hii]
      have h1 : ∑ y : Y, ((if i = i then g y else 1) * (if i = i' then g y else 1)) = 0 := by
        simp [hii, hg]
      rw [h1, zero_mul]
  have hsw : ∀ i : Fin S, ∑ z : Fin S → Y, ∑ i', g (z i) * g (z i') =
      ∑ i', ∑ z : Fin S → Y, g (z i) * g (z i') := fun i => Finset.sum_comm
  simp_rw [hsw, hterm]
  simp
  ring

/-- Chebyshev counting: the number of `z` with `|∑ g(z i)| > a` times `a²` is at most the
second moment. -/
lemma cheb_count {Z : Type} [Fintype Z] (h : Z → ℝ) (a : ℝ) (ha : 0 ≤ a) :
    ((Finset.univ.filter (fun z => a < |h z|)).card : ℝ) * a ^ 2 ≤ ∑ z, h z ^ 2 := by
  classical
  calc ((Finset.univ.filter (fun z => a < |h z|)).card : ℝ) * a ^ 2
      = ∑ z ∈ Finset.univ.filter (fun z => a < |h z|), a ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ z ∈ Finset.univ.filter (fun z => a < |h z|), h z ^ 2 := by
        apply Finset.sum_le_sum
        intro z hz
        have hz := (Finset.mem_filter.mp hz).2
        rw [← sq_abs (h z)]
        exact pow_le_pow_left₀ ha hz.le 2
    _ ≤ ∑ z, h z ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun z _ _ => sq_nonneg _)

/-- Union bound for "at least `q` coordinates bad". -/
lemma many_bad_count {Z : Type} [Fintype Z] [DecidableEq Z] (r q : ℕ) (Bad : Finset Z) :
    (Finset.univ.filter (fun β : Fin r → Z =>
        q ≤ (Finset.univ.filter (fun j => β j ∈ Bad)).card)).card ≤
      r.choose q * Bad.card ^ q * Fintype.card Z ^ (r - q) := by
  classical
  let U := (Finset.univ : Finset (Fin r)).powersetCard q
  let t : Finset (Fin r) → Finset (Fin r → Z) := fun B =>
    Fintype.piFinset (fun j => if j ∈ B then Bad else Finset.univ)
  have hsub : Finset.univ.filter (fun β : Fin r → Z =>
        q ≤ (Finset.univ.filter (fun j => β j ∈ Bad)).card) ⊆ U.biUnion t := by
    intro β hβ
    have hβ := (Finset.mem_filter.mp hβ).2
    obtain ⟨B, hB, hBc⟩ := Finset.exists_subset_card_eq hβ
    rw [Finset.mem_biUnion]
    refine ⟨B, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hBc⟩, ?_⟩
    rw [Fintype.mem_piFinset]
    intro j
    split_ifs with hj
    · exact (Finset.mem_filter.mp (hB hj)).2
    · exact Finset.mem_univ _
  have hcard : ∀ B ∈ U, (t B).card = Bad.card ^ q * Fintype.card Z ^ (r - q) := by
    intro B hB
    have hBc := (Finset.mem_powersetCard.mp hB).2
    simp only [t, Fintype.card_piFinset, apply_ite Finset.card]
    rw [Finset.prod_ite]
    simp only [Finset.prod_const, Finset.card_univ]
    congr 2
    · rw [Finset.filter_mem_eq_inter, Finset.univ_inter, hBc]
    · have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin r)))
        (fun j => j ∈ B)
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter, hBc, Finset.card_univ, Fintype.card_fin] at this
      omega
  calc _ ≤ (U.biUnion t).card := Finset.card_le_card hsub
    _ ≤ ∑ B ∈ U, (t B).card := Finset.card_biUnion_le
    _ = ∑ B ∈ U, Bad.card ^ q * Fintype.card Z ^ (r - q) := Finset.sum_congr rfl hcard
    _ = _ := by
      rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
        Fintype.card_fin]; ring


/-! ## Blocks -/


/-- The blocks of a tape: block `(j, i)` holds the bits `(j S + i) b + k`, `k < b`. -/
def blk {T : ℕ} (r S b : ℕ) (ω : Fin T → Bool) : Fin r → Fin S → Fin b → Bool :=
  fun j i k => tapeBit ω ((j.val * S + i.val) * b + k.val)

lemma idx_lt {r S b : ℕ} (j : Fin r) (i : Fin S) (k : Fin b) :
    (j.val * S + i.val) * b + k.val < r * S * b := by
  have hj := j.isLt; have hi := i.isLt; have hk := k.isLt
  have h1 : j.val * S + i.val + 1 ≤ r * S := by nlinarith
  have := Nat.mul_le_mul_right b h1
  nlinarith

lemma idx_div {S b j i k : ℕ} (hi : i < S) (hk : k < b) :
    ((j * S + i) * b + k) / (S * b) = j ∧ ((j * S + i) * b + k) / b % S = i ∧
      ((j * S + i) * b + k) % b = k := by
  have hb : 0 < b := by omega
  have h1 : ((j * S + i) * b + k) / b = j * S + i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hk, zero_add]
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.mul_comm S b, ← Nat.div_div_eq_div_mul, h1, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
      Nat.div_eq_of_lt hi, zero_add]
  · rw [h1, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]

/-- Counting through blocks: the fair-bit probability of an event that depends only on the blocks
equals its probability under uniform blocks. -/
lemma card_blk {T r S b : ℕ} (hT : r * S * b ≤ T) (P : (Fin r → Fin S → Fin b → Bool) → Prop)
    [DecidablePred P] :
    ((Finset.univ.filter (fun ω : Fin T → Bool => P (blk r S b ω))).card : ℝ) / 2 ^ T =
      ((Finset.univ.filter P).card : ℝ) / 2 ^ (r * S * b) := by
  classical
  set TB := r * S * b
  let Φ : (Fin r → Fin S → Fin b → Bool) × (Fin (T - TB) → Bool) → (Fin T → Bool) :=
    fun p t => if h : t.val < TB then
        p.1 ⟨t.val / (S * b), by
            rw [Nat.div_lt_iff_lt_mul (by
              rcases Nat.eq_zero_or_pos (S * b) with h0 | h0
              · simp [TB, Nat.mul_assoc, h0] at h
              · exact h0)]
            simpa [TB, Nat.mul_assoc] using h⟩
          ⟨t.val / b % S, Nat.mod_lt _ (by
              rcases Nat.eq_zero_or_pos S with h0 | h0
              · simp [TB, h0] at h
              · exact h0)⟩
          ⟨t.val % b, Nat.mod_lt _ (by
              rcases Nat.eq_zero_or_pos b with h0 | h0
              · simp [TB, h0] at h
              · exact h0)⟩
      else p.2 ⟨t.val - TB, by omega⟩
  have hblk : ∀ p, blk r S b (Φ p) = p.1 := by
    intro p
    funext j i k
    have hlt := idx_lt j i k
    obtain ⟨h1, h2, h3⟩ := idx_div (j := j.val) i.isLt k.isLt
    simp only [blk, tapeBit, Φ]
    rw [dif_pos (by omega), dif_pos hlt]
    simp only [h1, h2, h3, Fin.eta]
  have hrest : ∀ p (l : Fin (T - TB)), Φ p ⟨TB + l.val, by omega⟩ = p.2 l := by
    intro p l
    simp only [Φ]
    rw [dif_neg (by omega)]
    exact congrArg p.2 (Fin.ext (by simp))
  have hinj : Function.Injective Φ := by
    intro p q hpq
    have h1 : p.1 = q.1 := by rw [← hblk p, ← hblk q, hpq]
    have h2 : p.2 = q.2 := by
      funext l; rw [← hrest p l, ← hrest q l, hpq]
    exact Prod.ext h1 h2
  have hcard : Fintype.card ((Fin r → Fin S → Fin b → Bool) × (Fin (T - TB) → Bool)) =
      Fintype.card (Fin T → Bool) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    simp only [TB] at hT ⊢
    have : b * (S * r) = r * S * b := by ring
    omega
  have hbij : Function.Bijective Φ :=
    (Fintype.bijective_iff_injective_and_card Φ).mpr ⟨hinj, hcard⟩
  let e := Equiv.ofBijective Φ hbij
  have hc1 : (Finset.univ.filter (fun ω : Fin T → Bool => P (blk r S b ω))).card =
      (Finset.univ.filter (fun p : (Fin r → Fin S → Fin b → Bool) × (Fin (T - TB) → Bool) =>
        P p.1)).card := by
    rw [Finset.card_filter, Finset.card_filter]
    rw [← Equiv.sum_comp e]
    apply Finset.sum_congr rfl
    intro p _
    simp [e, hblk]
  have hc2 : (Finset.univ.filter (fun p : (Fin r → Fin S → Fin b → Bool) × (Fin (T - TB) → Bool) =>
        P p.1)).card = (Finset.univ.filter P).card * 2 ^ (T - TB) := by
    rw [← Finset.univ_product_univ, Finset.filter_product_left]
    rw [Finset.card_product]
    simp
  rw [hc1, hc2]
  have hpow : (2 : ℝ) ^ T = 2 ^ TB * 2 ^ (T - TB) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow]
  push_cast
  field_simp


/-! ## Shift invariance of one sample -/

lemma draw_shift (x : RawInstance) (ω : ℕ → Bool) (o a i : ℕ) :
    draw x ω (o + a) i = draw x (fun t => ω (o + t)) a i := by
  unfold draw bitsValue
  simp only [Nat.add_assoc]

lemma round_shift (x : RawInstance) (w : VertexPair x.n) (ω : ℕ → Bool) (o a s : ℕ)
    (st : MarkedState x.n × ℚ) :
    round x w ω (o + a) s st = round x w (fun t => ω (o + t)) a s st := by
  unfold round
  simp only [draw_shift]

lemma runChain_shift (x : RawInstance) (w : VertexPair x.n) (ω : ℕ → Bool) (o a : ℕ) :
    runChain x w ω (o + a) = runChain x w (fun t => ω (o + t)) a := by
  unfold runChain
  simp only [round_shift]

lemma sampleValue_shift (x : RawInstance) (ω : ℕ → Bool) (o : ℕ) :
    sampleValue x ω o = sampleValue x (fun t => ω (o + t)) 0 := by
  unfold sampleValue pairValue
  simp only [runChain_shift, zero_add]

lemma sample_block (x : RawInstance) {T : ℕ} (ω : Fin T → Bool) (o : ℕ) :
    sampleValue x (tapeBit ω) o =
      sampleValue x (tapeBit (fun k : Fin (sampleBits x) => tapeBit ω (o + k.val))) 0 := by
  rw [sampleValue_shift]
  apply Discrete.sample_local
  intro i hi
  simp [tapeBit, hi]

/-! ## The output as a function of the blocks -/

/-- The average of one batch, as a function of its `S` sample blocks. -/
def bq (x : RawInstance) (z : Fin (S x) → Fin (sampleBits x) → Bool) : ℚ :=
  (∑ i, sampleValue x (tapeBit (z i)) 0) / S x

/-- The median of the batch averages, as a function of all blocks. -/
def medQ (x : RawInstance) (β : Fin (r x) → Fin (S x) → Fin (sampleBits x) → Bool) : ℚ :=
  (((List.range (r x)).map (fun j => if h : j < r x then bq x (β ⟨j, h⟩) else 0)).insertionSort
    (· ≤ ·)).getD (r x / 2) 0

lemma output_eq (x : RawInstance) {T : ℕ} (ω : Fin T → Bool) :
    output x (tapeBit ω) = min 1 (medQ x (blk (r x) (S x) (sampleBits x) ω)) := by
  have hl : (List.range (r x)).map (batchAverage x (tapeBit ω)) =
      (List.range (r x)).map (fun j => if h : j < r x then
        bq x (blk (r x) (S x) (sampleBits x) ω ⟨j, h⟩) else 0) := by
    apply List.map_congr_left
    intro j hj
    have hj := List.mem_range.mp hj
    rw [dif_pos hj]
    unfold batchAverage bq
    rw [Finset.sum_range]
    have hterm : ∀ i : Fin (S x), sampleValue x (tapeBit ω) ((j * S x + i.val) * sampleBits x) =
        sampleValue x (tapeBit (blk (r x) (S x) (sampleBits x) ω ⟨j, hj⟩ i)) 0 := by
      intro i; rw [sample_block]; rfl
    simp only [hterm]
  unfold output median medQ
  rw [hl]

/-! ## Generic counting facts -/

lemma countP_range (n : ℕ) (q : ℕ → Bool) :
    (List.range n).countP q = (Finset.univ.filter (fun j : Fin n => q j = true)).card := by
  rw [Finset.card_filter]
  rw [Fin.sum_univ_eq_sum_range (fun j => if q j = true then 1 else 0) n]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.countP_append, ih, Finset.sum_range_succ]
    simp [List.countP_cons]

lemma target_le_one (x : RawInstance) (hx : x.Valid) : x.target ≤ 1 := by
  classical
  have hp : ∀ e, 0 ≤ x.failProb e ∧ x.failProb e ≤ 1 := by
    intro e
    have hmem := List.get_mem x.edges e
    have hd := hx.fail_den _ hmem
    have hle := hx.fail_le _ hmem
    unfold RawInstance.failProb Frac.val
    constructor
    · positivity
    · rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
        div_le_one (by exact_mod_cast hd)]
      exact_mod_cast hle
  have hfm : ∀ D, 0 ≤ LabeledHypergraph.failureMass x.failProb D := by
    intro D
    unfold LabeledHypergraph.failureMass
    apply mul_nonneg
    · exact Finset.prod_nonneg (fun e _ => (hp e).1)
    · exact Finset.prod_nonneg (fun e _ => by linarith [(hp e).2])
  have htot : ∑ D : Finset (Fin x.edges.length),
      LabeledHypergraph.failureMass x.failProb D = 1 := by
    have := Finset.prod_add x.failProb (fun e => 1 - x.failProb e)
      (Finset.univ : Finset (Fin x.edges.length))
    simp only [add_sub_cancel, Finset.prod_const_one, Finset.powerset_univ] at this
    rw [this]
    apply Finset.sum_congr rfl
    intro D _
    unfold LabeledHypergraph.failureMass
    congr 1
    apply Finset.prod_congr _ (fun _ _ => rfl)
    ext e; simp
  unfold RawInstance.target LabeledHypergraph.unreliability LabeledHypergraph.prodProb
  rw [← htot]
  apply Finset.sum_le_sum
  intro D _
  split_ifs
  · exact le_rfl
  · exact hfm D

lemma final_ineq (ε μ u m : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (hμ : 0 ≤ μ)
    (hlo : Real.exp (-(ε / 8)) * u ≤ μ) (hhi : μ ≤ u) (hu1 : u ≤ 1)
    (hm1 : μ - ε / 4 * μ ≤ m) (hm2 : m ≤ μ + ε / 4 * μ) :
    |min 1 m - u| ≤ ε * u := by
  have hu0 : 0 ≤ u := hμ.trans hhi
  have hexp : 1 - ε / 8 ≤ Real.exp (-(ε / 8)) := by
    have := Real.add_one_le_exp (-(ε / 8)); linarith
  have hlow : (1 - ε) * u ≤ m := by
    have h1 : (1 - ε / 8) * u ≤ μ := le_trans (mul_le_mul_of_nonneg_right hexp hu0) hlo
    nlinarith
  have hup : m ≤ (1 + ε) * u := by nlinarith
  rw [abs_sub_le_iff]
  rcases le_total m 1 with h | h
  · rw [min_eq_right h]; constructor <;> nlinarith
  · rw [min_eq_left h]; constructor <;> nlinarith

/-! ## The per-batch Chebyshev bound -/

lemma bad_batch_bound (x : RawInstance) (hx : x.Valid) :
    ((Finset.univ.filter (fun z : Fin (S x) → Fin (sampleBits x) → Bool =>
        ¬ |((bq x z : ℚ) : ℝ) - compTarget x| ≤ ((x.ε.val : ℚ) : ℝ) / 4 * compTarget x)).card : ℝ)
      * 16 ≤ (Fintype.card (Fin (S x) → Fin (sampleBits x) → Bool) : ℝ) := by
  classical
  set μ := compTarget x with hμdef
  set ε : ℝ := ((x.ε.val : ℚ) : ℝ) with hεdef
  set f : (Fin (sampleBits x) → Bool) → ℝ := fun y => ((sampleValue x (tapeBit y) 0 : ℚ) : ℝ)
    with hfdef
  have hcardY : (Fintype.card (Fin (sampleBits x) → Bool) : ℝ) = 2 ^ sampleBits x := by
    simp [Fintype.card_fun]
  have hsum : ∑ y, f y = 2 ^ sampleBits x * μ := by
    have h := Discrete.sample_unbiased x
    unfold fairExpect at h
    rw [hμdef, ← h]
    field_simp
    rfl
  have hf0 : ∀ y, 0 ≤ f y := fun y => by
    have := (Discrete.sample_bound x hx (tapeBit y) 0).1
    simp only [hfdef]; exact_mod_cast this
  have hfM : ∀ y, f y ≤ 2 * (N x : ℝ) * μ := fun y => (Discrete.sample_bound x hx (tapeBit y) 0).2
  have hS : (0 : ℝ) < S x := by unfold S; positivity
  have hbqR : ∀ z : Fin (S x) → Fin (sampleBits x) → Bool,
      ((bq x z : ℚ) : ℝ) = (∑ i, f (z i)) / S x := by
    intro z; unfold bq; push_cast; rfl
  have hμ0 : 0 ≤ μ := by
    have : 0 ≤ ∑ y, f y := Finset.sum_nonneg (fun y _ => hf0 y)
    rw [hsum] at this
    by_contra hneg; push Not at hneg
    have : (2 : ℝ) ^ sampleBits x * μ < 0 := mul_neg_of_pos_of_neg (by positivity) hneg
    linarith
  rcases hμ0.eq_or_lt with hμ | hμ
  · -- `μ = 0`: every sample vanishes
    have hz : ∀ y, f y = 0 := fun y => le_antisymm (by have := hfM y; rw [← hμ] at this; simpa using this) (hf0 y)
    have hempty : (Finset.univ.filter (fun z : Fin (S x) → Fin (sampleBits x) → Bool =>
        ¬ |((bq x z : ℚ) : ℝ) - μ| ≤ ε / 4 * μ)) = ∅ := by
      apply Finset.filter_false_of_mem
      intro z _
      rw [hbqR z]
      simp [hz, ← hμ]
    rw [hempty]; simp
  · -- `μ > 0`: Chebyshev
    set g : (Fin (sampleBits x) → Bool) → ℝ := fun y => f y - μ with hgdef
    have hg : ∑ y, g y = 0 := by
      simp only [hgdef, Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, hcardY]
      ring
    have hg2 : ∑ y, g y ^ 2 ≤ 2 * (N x : ℝ) * μ * (2 ^ sampleBits x * μ) := by
      have h1 : ∑ y, g y ^ 2 = ∑ y, f y ^ 2 - 2 ^ sampleBits x * μ ^ 2 := by
        simp only [hgdef, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          hcardY]
        rw [hsum]
        ring
      have h2 : ∑ y, f y ^ 2 ≤ ∑ y, 2 * (N x : ℝ) * μ * f y := by
        apply Finset.sum_le_sum; intro y _
        rw [sq]; exact mul_le_mul_of_nonneg_right (hfM y) (hf0 y)
      rw [← Finset.mul_sum, hsum] at h2
      have : 0 ≤ 2 ^ sampleBits x * μ ^ 2 := by positivity
      linarith
    set a : ℝ := (S x : ℝ) * (ε / 4 * μ) with hadef
    have hsub : (Finset.univ.filter (fun z : Fin (S x) → Fin (sampleBits x) → Bool =>
        ¬ |((bq x z : ℚ) : ℝ) - μ| ≤ ε / 4 * μ)) ⊆
        Finset.univ.filter (fun z : Fin (S x) → Fin (sampleBits x) → Bool =>
          a < |∑ i, g (z i)|) := by
      intro z hz
      rw [Finset.mem_filter] at hz ⊢
      refine ⟨hz.1, ?_⟩
      have hz2 := not_le.mp hz.2
      rw [hbqR z] at hz2
      have : ∑ i, g (z i) = (S x : ℝ) * ((∑ i, f (z i)) / S x - μ) := by
        simp only [hgdef, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        field_simp
      rw [this, abs_mul, abs_of_pos hS]
      exact mul_lt_mul_of_pos_left hz2 hS
    have hε0 : 0 < ε := by
      rw [hεdef]; unfold Frac.val
      have := hx.ε_pos; have := hx.ε_den
      push_cast; positivity
    have ha0 : 0 ≤ a := by positivity
    have hcheb := cheb_count (fun z : Fin (S x) → Fin (sampleBits x) → Bool =>
      ∑ i, g (z i)) a ha0
    rw [second_moment (S x) g hg] at hcheb
    set cB : ℝ := ((Finset.univ.filter (fun z : Fin (S x) → Fin (sampleBits x) → Bool =>
        ¬ |((bq x z : ℚ) : ℝ) - μ| ≤ ε / 4 * μ)).card : ℝ) with hcBdef
    have hcB : cB ≤ ((Finset.univ.filter (fun z : Fin (S x) → Fin (sampleBits x) → Bool =>
          a < |∑ i, g (z i)|)).card : ℝ) := by
      have := Finset.card_le_card hsub
      rw [hcBdef]; exact_mod_cast this
    have hcB0 : 0 ≤ cB := by positivity
    have hcZ : (Fintype.card (Fin (S x) → Fin (sampleBits x) → Bool) : ℝ) =
        (2 ^ sampleBits x) ^ S x := by
      simp [Fintype.card_fun]
    rw [hcZ]
    -- the key inequality `cB a² ≤ S (2^b)^(S-1) Σ g²`
    have hY : (Fintype.card (Fin (sampleBits x) → Bool) : ℝ) ^ (S x - 1) * 2 ^ sampleBits x =
        (2 ^ sampleBits x) ^ S x := by
      have : 1 ≤ S x := by unfold S; omega
      rw [hcardY, ← pow_succ, Nat.sub_add_cancel this]
    have hkey : cB * a ^ 2 ≤ (S x : ℝ) * (2 * (N x : ℝ) * μ ^ 2) * (2 ^ sampleBits x) ^ S x := by
      have h1 : cB * a ^ 2 ≤ (S x : ℝ) * (Fintype.card (Fin (sampleBits x) → Bool) : ℝ) ^ (S x - 1) *
          ∑ y, g y ^ 2 :=
        le_trans (mul_le_mul_of_nonneg_right hcB (sq_nonneg a)) hcheb
      have h2 := mul_le_mul_of_nonneg_left hg2
        (by positivity : (0 : ℝ) ≤ (S x : ℝ) * (Fintype.card (Fin (sampleBits x) → Bool) : ℝ) ^ (S x - 1))
      calc cB * a ^ 2 ≤ _ := h1
        _ ≤ _ := h2
        _ = (S x : ℝ) * (2 * (N x : ℝ) * μ ^ 2) *
            ((Fintype.card (Fin (sampleBits x) → Bool) : ℝ) ^ (S x - 1) * 2 ^ sampleBits x) := by ring
        _ = _ := by rw [hY]
    -- `S ε² ≥ 512 N`
    have hcε : 1 ≤ (cε x : ℝ) * ε := by
      rw [hεdef]; unfold Frac.val cε
      have hnum := hx.ε_pos
      have hdm := Nat.div_add_mod (x.ε.den + x.ε.num - 1) x.ε.num
      have hml := Nat.mod_lt (x.ε.den + x.ε.num - 1) hnum
      have hle : x.ε.den ≤ (x.ε.den + x.ε.num - 1) / x.ε.num * x.ε.num := by
        rw [Nat.mul_comm]; omega
      have hden : (0 : ℝ) < x.ε.den := by exact_mod_cast hx.ε_den
      push_cast
      rw [mul_div_assoc', le_div_iff₀ hden, one_mul]
      exact_mod_cast hle
    have hSε : 512 * (N x : ℝ) + ε ^ 2 ≤ (S x : ℝ) * ε ^ 2 := by
      unfold S; push_cast
      have h1 : (1 : ℝ) ≤ ((cε x : ℝ) * ε) ^ 2 := by nlinarith
      have hN : (0 : ℝ) ≤ N x := Nat.cast_nonneg _
      nlinarith
    -- conclude
    have hpos : 0 < (S x : ℝ) * μ ^ 2 := by positivity
    have hmain : cB * ((S x : ℝ) * ε ^ 2) ≤ 32 * (N x : ℝ) * (2 ^ sampleBits x) ^ S x := by
      have : cB * a ^ 2 = ((S x : ℝ) * μ ^ 2) * (cB * ((S x : ℝ) * ε ^ 2) / 16) := by
        rw [hadef]; ring
      rw [this] at hkey
      have h3 : (S x : ℝ) * (2 * (N x : ℝ) * μ ^ 2) * (2 ^ sampleBits x) ^ S x =
          ((S x : ℝ) * μ ^ 2) * (2 * (N x : ℝ) * (2 ^ sampleBits x) ^ S x) := by ring
      rw [h3] at hkey
      have := le_of_mul_le_mul_left hkey hpos
      linarith
    have hZ0 : (0 : ℝ) ≤ (2 ^ sampleBits x) ^ S x := by positivity
    have h4 : cB * (512 * (N x : ℝ) + ε ^ 2) ≤ 32 * (N x : ℝ) * (2 ^ sampleBits x) ^ S x :=
      le_trans (mul_le_mul_of_nonneg_left hSε hcB0) hmain
    rcases (Nat.cast_nonneg (N x) : (0 : ℝ) ≤ N x).eq_or_lt with hN | hN
    · rw [← hN] at h4
      have : cB * ε ^ 2 ≤ 0 := by linarith
      have : cB ≤ 0 := by
        by_contra hc; push Not at hc; have := mul_pos hc (pow_pos hε0 2); linarith
      linarith
    · have : cB * 512 * (N x : ℝ) ≤ 32 * (N x : ℝ) * (2 ^ sampleBits x) ^ S x := by
        nlinarith [mul_nonneg hcB0 (sq_nonneg ε)]
      nlinarith

lemma delta_ge (x : RawInstance) (hx : x.Valid) :
    1 / (2 : ℝ) ^ Nat.size x.δ.den ≤ ((x.δ.val : ℚ) : ℝ) := by
  unfold Frac.val
  have hd : (0 : ℝ) < x.δ.den := by exact_mod_cast hx.δ_den
  have hn : (1 : ℝ) ≤ x.δ.num := by exact_mod_cast hx.δ_pos
  have hlt : (x.δ.den : ℝ) ≤ 2 ^ Nat.size x.δ.den := by
    exact_mod_cast (Nat.lt_size_self x.δ.den).le
  push_cast
  rw [div_le_div_iff₀ (by positivity) hd]
  nlinarith

end HypergraphUnreliability.FPRAS.Discrete.GuarAux

open HypergraphUnreliability.FPRAS HypergraphUnreliability.FPRAS.Discrete
  HypergraphUnreliability.FPRAS.Discrete.GuarAux in
theorem solution (x : RawInstance) (hx : x.Valid) (T : ℕ)
    (hT : Discrete.totalBits x ≤ T) :
    (∀ ω : ℕ → Bool, 0 ≤ Discrete.output x ω ∧ Discrete.output x ω ≤ 1) ∧
    1 - ((x.δ.val : ℚ) : ℝ) ≤ fairProb T (fun ω =>
      |((Discrete.output x (tapeBit ω) : ℚ) : ℝ) - x.target| ≤ ((x.ε.val : ℚ) : ℝ) * x.target) := by
  classical
  refine ⟨fun ω => ⟨Discrete.output_nonneg x ω, min_le_left _ _⟩, ?_⟩
  set μ := compTarget x with hμdef
  set u := x.target with hudef
  set ε : ℝ := ((x.ε.val : ℚ) : ℝ) with hεdef
  obtain ⟨hlo, hhi⟩ := Discrete.comp_stability x hx
  have hu1 := target_le_one x hx
  have hε0 : 0 < ε := by
    rw [hεdef]; unfold Frac.val
    have := hx.ε_pos; have := hx.ε_den
    push_cast; positivity
  have hε1 : ε < 1 := by
    rw [hεdef]; unfold Frac.val
    have hd : (0 : ℝ) < x.ε.den := by exact_mod_cast hx.ε_den
    have : (x.ε.num : ℝ) < x.ε.den := by exact_mod_cast hx.ε_lt
    push_cast; rw [div_lt_one hd]; exact this
  have hμ0 : 0 ≤ μ := by
    have h := Discrete.sample_unbiased x
    unfold fairExpect at h
    rw [hμdef, ← h]
    apply div_nonneg _ (by positivity)
    apply Finset.sum_nonneg; intro y _
    exact_mod_cast (Discrete.sample_bound x hx (tapeBit y) 0).1
  set Bad := (Finset.univ.filter (fun z : Fin (S x) → Fin (sampleBits x) → Bool =>
        ¬ |((bq x z : ℚ) : ℝ) - μ| ≤ ε / 4 * μ)) with hBad
  have hbad : (Bad.card : ℝ) * 16 ≤ (Fintype.card (Fin (S x) → Fin (sampleBits x) → Bool) : ℝ) :=
    bad_batch_bound x hx
  set k := Nat.size x.δ.den with hk
  have hr : r x = 2 * k + 1 := rfl
  have hr2 : r x / 2 = k := by omega
  let Succ : (Fin (r x) → Fin (S x) → Fin (sampleBits x) → Bool) → Prop := fun β =>
    |(((min 1 (medQ x β) : ℚ)) : ℝ) - u| ≤ ε * u
  have hTB : r x * S x * sampleBits x ≤ T := by unfold totalBits at hT; exact hT
  have hprob : fairProb T (fun ω =>
      |((Discrete.output x (tapeBit ω) : ℚ) : ℝ) - u| ≤ ε * u) =
      ((Finset.univ.filter Succ).card : ℝ) / 2 ^ (r x * S x * sampleBits x) := by
    unfold fairProb
    rw [← card_blk hTB Succ]
    congr 3
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Succ]
    rw [output_eq]
  rw [hprob]
  -- a failing block configuration has at least `k + 1` bad batches
  have hfail : ∀ β, ¬ Succ β → k + 1 ≤ (Finset.univ.filter (fun j => β j ∈ Bad)).card := by
    intro β hβ
    by_contra hlt
    push Not at hlt
    apply hβ
    have hgood : k + 1 ≤ (Finset.univ.filter (fun j : Fin (r x) => ¬ (β j ∈ Bad))).card := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (r x))))
        (fun j => β j ∈ Bad)
      rw [Finset.card_univ, Fintype.card_fin] at this
      omega
    set F : ℕ → ℚ := fun j => if h : j < r x then bq x (β ⟨j, h⟩) else 0 with hF
    set L := (List.range (r x)).map F with hL
    have hcount : k + 1 ≤ L.countP (fun v : ℚ =>
        decide (μ - ε / 4 * μ ≤ (v : ℝ) ∧ (v : ℝ) ≤ μ + ε / 4 * μ)) := by
      rw [hL, List.countP_map, countP_range]
      refine le_trans hgood (le_of_eq ?_)
      congr 1
      apply Finset.filter_congr
      intro j _
      have hFj : F j.val = bq x (β j) := by simp [hF, j.isLt]
      simp only [Function.comp, hFj, decide_eq_true_eq, hBad, Finset.mem_filter,
        Finset.mem_univ, true_and, not_not]
      rw [abs_sub_le_iff]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    have hmed := median_mem L k (by simp [hL, hr]) _ _ hcount
    have hmq : medQ x β = (L.insertionSort (· ≤ ·)).getD k 0 := by
      simp only [medQ, hr2, hL, hF]
    show |(((min 1 (medQ x β) : ℚ)) : ℝ) - u| ≤ ε * u
    rw [Rat.cast_min, Rat.cast_one, hmq]
    exact final_ineq ε μ u _ hε0 hε1 hμ0 hlo hhi hu1 hmed.1 hmed.2
  -- counting
  set cZ := Fintype.card (Fin (S x) → Fin (sampleBits x) → Bool) with hcZ
  have hcZpos : (0 : ℝ) < cZ := by
    have : 0 < cZ := Fintype.card_pos
    exact_mod_cast this
  have hpow : (2 : ℝ) ^ (r x * S x * sampleBits x) = (cZ : ℝ) ^ r x := by
    rw [hcZ]; simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast
    rw [← pow_mul, ← pow_mul]; congr 1; ring
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (r x) → Fin (S x) → Fin (sampleBits x) → Bool))) Succ
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hsplit
  have hnot : ((Finset.univ.filter (fun β => ¬ Succ β)).card : ℝ) ≤
      ((r x).choose (k + 1) : ℝ) * (Bad.card : ℝ) ^ (k + 1) * (cZ : ℝ) ^ k := by
    have h1 : (Finset.univ.filter (fun β => ¬ Succ β)).card ≤
        (Finset.univ.filter (fun β : Fin (r x) → Fin (S x) → Fin (sampleBits x) → Bool =>
          k + 1 ≤ (Finset.univ.filter (fun j => β j ∈ Bad)).card)).card := by
      apply Finset.card_le_card
      intro β hβ
      rw [Finset.mem_filter] at hβ ⊢
      exact ⟨hβ.1, hfail β hβ.2⟩
    have h2 := many_bad_count (r x) (k + 1) Bad
    have h3 : r x - (k + 1) = k := by omega
    rw [h3] at h2
    have := h1.trans h2
    exact_mod_cast this
  have hδ := delta_ge x hx
  rw [← hk] at hδ
  -- final arithmetic
  have hB0 : (0 : ℝ) ≤ Bad.card := Nat.cast_nonneg _
  have hBle : (Bad.card : ℝ) ≤ cZ / 16 := by linarith
  have hch : ((r x).choose (k + 1) : ℝ) ≤ 2 ^ (2 * k + 1) := by
    rw [← hr]; exact_mod_cast Nat.choose_le_two_pow _ _
  have hbpow : (Bad.card : ℝ) ^ (k + 1) ≤ (cZ / 16) ^ (k + 1) := pow_le_pow_left₀ hB0 hBle _
  have hfrac : (2 : ℝ) ^ (2 * k + 1) / 16 ^ (k + 1) ≤ 1 / 2 ^ k := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have : (2 : ℝ) ^ (2 * k + 1) * 2 ^ k ≤ 16 ^ (k + 1) := by
      rw [← pow_add, show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hfailR : ((Finset.univ.filter (fun β => ¬ Succ β)).card : ℝ) ≤
      ((x.δ.val : ℚ) : ℝ) * (cZ : ℝ) ^ r x := by
    calc _ ≤ ((r x).choose (k + 1) : ℝ) * (Bad.card : ℝ) ^ (k + 1) * (cZ : ℝ) ^ k := hnot
      _ ≤ 2 ^ (2 * k + 1) * (cZ / 16) ^ (k + 1) * (cZ : ℝ) ^ k := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul hch hbpow (by positivity) (by positivity)
      _ = (2 ^ (2 * k + 1) / 16 ^ (k + 1)) * (cZ : ℝ) ^ r x := by
          rw [hr, div_pow]; ring
      _ ≤ (1 / 2 ^ k) * (cZ : ℝ) ^ r x :=
          mul_le_mul_of_nonneg_right hfrac (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right hδ (by positivity)
  rw [hpow]
  have hsplitR : ((Finset.univ.filter Succ).card : ℝ) +
      ((Finset.univ.filter (fun β => ¬ Succ β)).card : ℝ) = (cZ : ℝ) ^ r x := by
    exact_mod_cast hsplit
  rw [le_div_iff₀ (by positivity)]
  nlinarith
